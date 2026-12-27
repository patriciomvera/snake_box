import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s36949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 7969876227838769135638) (lf 90117)) (node (lf 15235113123) (lf 954848889352650780) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 125351037239368) (lf 46734143692867) (lf 46734143692867)) (node (lf 109412288176132714901618730) (lf 8191102041038283653128) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 7305703374689027883040) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 128649974775848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1103464381473275916) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 15704580202) (lf 882806693175001126) (lf 14295474325)) (node (lf 105564995961004) (lf 125356808634426) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 134702523777060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 8560145011103226118156) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 126452897726550) (lf 1044943977549987910) (lf 18143888187405)) (node (lf 12953559197) (lf 8486457137089800208438) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867797004452) (lf 5903624711100845686792) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162431) (lf 909828289731313684) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335429) (lf 3424627) (lf 7305631313796454940698) (lf 1335429)) (node (lf 25841275035683) (lf 94564442800168) (lf 25841275035683) (lf 25841275035683)) (node (lf 47834058006599) (lf 1117009263874277460) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 8781442887394336833544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887580933094851559428) (lf 9328918568) (lf 7969885240535582031904) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 136350985551916) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933528) (lf 7231817308207136849932) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10134659209) (lf 1035927978913873974) (lf 8560181054193896308774) (lf 10134659209)) (node (lf 65424633159703) (lf 786504) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 1103512761730449446) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 7453160227091591118868) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 1053967666459263076) (lf 7453376426261984362564) (lf 8117288054694580748428)) (node (lf 106115691372703) (lf 864793389479493690) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608643271) (lf 6493929528659879837704) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 8560262109091584475156) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 1035927981061849222) (lf 864791188308672552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 1053967664244621408) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 7453367386077380771848) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 954857688331354156) (lf 7010555471708161441828) (lf 1433739)) (node (lf 7449485359) (lf 94564443029548) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1103478675795738646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577847487) (lf 6272631652368769122316) (lf 16577847487) (lf 16577847487))) (node (node (lf 14563942537) (lf 105562176667712) (lf 8560172049193664806954) (lf 14563942537)) (node (lf 9076626847213796245654) (lf 15704342614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555800609) (lf 972881981371777086) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 828750302298767380) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 1053928081825529884) (lf 8560289168072744091736) (lf 10805829787)) (node (lf 175926222913568) (lf 105559559307328) (lf 175926222913568) (lf 175926222913568)) (node (lf 8781695141208057757862) (lf 7969687068957837836296) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 8560009908611962896406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 6272631663363885400096) (lf 13221666949)) (node (lf 58827831877675) (lf 6443040808) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698504387) (lf 1103475376321282056) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 589835) (lf 8560181053094384680996) (lf 10403094675)) (node (lf 16040583343) (lf 105565330604086) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 1103486372645683226) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 136348770959432) (lf 8781532981377116962864) (lf 120407060603027)) (node (lf 105016045559963) (lf 136355146301546) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 8781397857995132813332) (lf 3457325) (lf 3457325))) (node (node (lf 12953329823) (lf 819740898920677404) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 981901273039798344) (lf 5033730115) (lf 5033730115)) (node (lf 15638257893) (lf 6272631650169745866760) (lf 15638257893) (lf 15638257893)) (node (lf 3408225) (lf 7305676347593705472022) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3457387) (lf 7969885235038023893014) (lf 155655)) (node (lf 55528357437477) (lf 1116978477548617756) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 1035953265466703944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 129207851638955) (lf 828755799051681800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 100059182333963) (lf 891813892027105312) (lf 1138699)) (node (lf 1417261) (lf 1117021358502264872) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 828744804203675660) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 16644137080) (lf 999900283486847014) (lf 1237015)) (node (lf 3959840787) (lf 12885491776) (lf 3959840787) (lf 3959840787)) (node (lf 999920078253867210) (lf 1103492970386636836) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 119856096346202) (lf 1044946176573243466) (lf 88521223397525)) (node (lf 35738356244535) (lf 1026920777310191670) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3252619) (lf 6272631660065350516762) (lf 1335431)) (node (lf 30239724199971) (lf 12214255656) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 125351037239382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958123) (lf 909828288926007304) (lf 1958123) (lf 1958123))) (node (node (lf 11610988677) (lf 126453166161960) (lf 6494001601647080685604) (lf 11610988677)) (node (lf 97318390243469) (lf 819749695953223724) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1103486372243030036) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 6051252709085342334988) (lf 1007723) (lf 1007723))) (node (node (lf 12416458903) (lf 864793392365174842) (lf 8560262118987189125158) (lf 12416458903)) (node (lf 101717107957911) (lf 16643981384) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 1103509463463952426) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6125012668180596998164) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615890572) (lf 1117019160485757030) (lf 8560199085085080240196) (lf 8117414157133615890572)) (node (lf 105015911309487) (lf 102261024423994) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 7453160220494521352200) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 6051225692985136201750) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 7305703371390492999706) (lf 4630618117)) (node (lf 22542605918217) (lf 864793387331960872) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1103458883646619656) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 7453376393276635529224) (lf 1007715) (lf 1007715))) (node (node (lf 95668115947654) (lf 1053936879865249836) (lf 8560081973902582349860) (lf 95668115947654)) (node (lf 4228243495) (lf 1116987273641525292) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 1103490770423824406) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 7305649320498383061004) (lf 16510730430) (lf 16510730430))) (node (node (lf 972865490509791368) (lf 1116998269764829248) (lf 882806693846089776) (lf 972865490509791368)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315872) (lf 1103500669115629636) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 7453205263087864905748) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 100066027552796) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 8043735284817523802176) (lf 106115691389089) (lf 106115691389089)) (node (lf 1908841) (lf 6272613635771236352008) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7231862349700968775702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 7305649331493499338784) (lf 188423)) (node (lf 90068884478223274941366282) (lf 136347495497768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 891787500862357512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1106006) (lf 828755801064947750) (lf 12013723795)) (node (lf 35737416622121) (lf 119858981978166) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885013) (lf 1103472079396962336) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 8560054939110678544396) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 981901276328181844) (lf 8560262124484747264048) (lf 120409073901723)) (node (lf 105015911276699) (lf 7822284278442500816950) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 7231889370199221420052) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 7822284264148849655836) (lf 2617548835) (lf 2617548835)) (node (lf 6644392003) (lf 1053958868151468104) (lf 6644392003) (lf 6644392003)) (node (lf 136355080093924) (lf 7305649318299359805448) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 7969786155846221561878) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3211631) (lf 8560262110191096102934) (lf 548875)) (node (lf 125905692565667) (lf 9150566931048665137180) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674949) (lf 1117019159478976584) (lf 15369674949) (lf 15369674949)) (node (lf 129207784521898) (lf 7969759126551875895304) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 9328721960) (lf 8560145022098342395936) (lf 614411)) (node (lf 59926403964965) (lf 11543314476) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107619411) (lf 1103490769752735756) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8559964867118130970636) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 954863185621057590) (lf 8560145025396877279270) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 12885688384) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 1103512761596231716) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8560262104693537964044) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 1117012563415990362) (lf 1071978769453793374) (lf 103914386186389)) (node (lf 34638576148511) (lf 8412697182392592056374) (lf 34638576148511) (lf 34638576148511)) (node (lf 65428391780423) (lf 8191020976244990836744) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473729) (lf 8781532965983954173972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7305649328194964455450) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1035947767908532314) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943847) (lf 1071957875511640072) (lf 16040943847) (lf 16040943847))) (node (node (lf 385041) (lf 136348770959400) (lf 8560036937906308562980) (lf 385041)) (node (lf 792728653582860428) (lf 837764093523214380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 1103503964429336596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007709) (lf 828750301761896460) (lf 1007709) (lf 1007709))) (node (node (lf 14564139159) (lf 102263910219834) (lf 7305703380186586021930) (lf 14564139159)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 134703329247300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 7010456383720266088468) (lf 3473693) (lf 3473693))) (node (node (lf 4228128799) (lf 819740897712603164) (lf 8781695121958818873412) (lf 4228128799)) (node (lf 12819325087) (lf 1026922976333447226) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 8781325793804024987656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490121) (lf 7305604289999667413014) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 9060024331) (lf 1071957876719599642) (lf 9463472261)) (node (lf 57727112241161) (lf 1026922976333217832) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 1103466580228128776) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 12214919222) (lf 1044936279626416164) (lf 2214731785)) (node (lf 11879702695) (lf 1026915279752052780) (lf 11879702695) (lf 11879702695)) (node (lf 103367511405016791359471638) (lf 1103509462121775126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 6494001588452941152268) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320413320) (lf 119856096297032) (lf 1044936280431722544) (lf 972878685320413320)) (node (lf 1531963) (lf 15435874400) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1103509465343000646) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 7231862348601457147924) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1026926274868330560) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 7231844327605877866504) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 6494001593950499291158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 85771235885084) (lf 828753601639006240) (lf 1237127)) (node (lf 129204361732267) (lf 6443155496) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 1103500665089097736) (lf 13624713357) (lf 13624713357)) (node (lf 958549) (lf 7010429357724455305228) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 1106016) (lf 8781415882289246978086) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 128655075131446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 1103486373048336416) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7305703363693911605260) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 1053958870366240852) (lf 1044939579503476798) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 9150449851752004452406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678058756990325784612) (lf 7305541231908302716936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424567) (lf 7231916391796985692180) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 981870486714122268) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 125351037157448) (lf 15235326147) (lf 15235326147)) (node (lf 59930565173323) (lf 6272640657369000624136) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457381) (lf 909828289865531414) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 6272613645666841002010) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1117009263874195540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 7305703361494888349704) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 119855827861544) (lf 8191237162221244547104) (lf 1663115)) (node (lf 11068532859376786292748) (lf 11543511084) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 1103512759985618956) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282224791) (lf 981884783653765174) (lf 7969876236634862157862) (lf 12282224791)) (node (lf 34638307680295) (lf 136352327729216) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 1103489671985922086) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 6272568606372032331796) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 136347495694347) (lf 8560172060188781084734) (lf 103914654638221)) (node (lf 106115691405495) (lf 1116992771199860790) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214755541699262988326) (lf 5903633718300100444168) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 8781541973183208931348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7231871359099246788634) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 15301640232) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457193447558) (lf 8634112174264247173210) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927409) (lf 7969849198544423469064) (lf 16040927409) (lf 16040927409))) (node (node (lf 647199) (lf 819749699509993516) (lf 7305676355290286866468) (lf 647199)) (node (lf 1433647) (lf 864785692227010604) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1103469879702585366) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 7453205258689818394636) (lf 2007229) (lf 2007229))) (node (node (lf 12416360585) (lf 1035930178205564986) (lf 909828291207708714) (lf 12416360585)) (node (lf 105015642742935) (lf 14630469718) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 134705074077790) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 6051252713483388846100) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 85767678656540) (lf 8781623065464292442182) (lf 6375596059)) (node (lf 1581121) (lf 9150639005135377612858) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 828747002958528520) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260747) (lf 7010483406417541988374) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 85771235426332) (lf 7969885237237047148570) (lf 10000375941)) (node (lf 57727649128457) (lf 1053947873035026472) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979639883) (lf 1103472077786349576) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 8191327221019652587528) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 12483387450) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1103473178505953306) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 125353654517832) (lf 7305793455477668479024) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 128658162139236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789635) (lf 1103509466550960216) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 7231871355800711905300) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194036617376) (lf 1053947873035288640) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738601) (lf 8191075019440519381000) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211615) (lf 7969741119849947774998) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40134925950981) (lf 1035913685531148316) (lf 8560036935707285307424) (lf 40134925950981)) (node (lf 102816082649251) (lf 1053962166686400552) (lf 102816082649251) (lf 102816082649251)) (node (lf 1810573) (lf 1103512759717183496) (lf 1810573) (lf 1810573)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 15301959780) (lf 7305703377987562766374) (lf 1243039678052057092)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357895706) (lf 1103509462792863776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 891813890684928012) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 119856096297046) (lf 1071964475802632260) (lf 18143888236565)) (node (lf 12953559227) (lf 100062001168438) (lf 12953559227) (lf 12953559227)) (node (lf 128108474425509) (lf 8559919828922833928200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 8560081965106489327636) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 1053928081825792028) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1026940568519524424) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7231871349203642138632) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 7231979443291280621590) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 8560172038198548529174) (lf 155653)) (node (lf 8338730055520019054755) (lf 9150539909450900865052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 126450683084872) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962059) (lf 8560036922513145774088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9740205152082650513412) (lf 327691) (lf 7969786161343779700768) (lf 9740205152082650513412)) (node (lf 8633913991695816810634) (lf 136347495694376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 1103466580496564236) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 5903633720499123699724) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 15704612970) (lf 891813892429758502) (lf 14295408773)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1103486373316771876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 7305793435686459179020) (lf 3244303) (lf 3244303))) (node (node (lf 10478164982626875818004) (lf 128652189450326) (lf 1071965575314260038) (lf 10478164982626875818004)) (node (lf 12684992669) (lf 8634031089679745056822) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 6124985639985762959368) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211583) (lf 972878684514615316) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597573) (lf 3473779) (lf 7969714100451206758426) (lf 1597573)) (node (lf 30239321546787) (lf 1026915279751708712) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630151028807) (lf 8634103163766457532500) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493627121710) (lf 855785093397463048) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 9887652990688889487364) (lf 125353386082344) (lf 8560181050895361425440) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 981901281160872082) (lf 1103473178103300116) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521933496) (lf 7305604284502109274124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376981) (lf 1053942377691824182) (lf 8560199068592405823526) (lf 12416376981)) (node (lf 11437512784544503578662) (lf 15301640264) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810651) (lf 1103489672254357546) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 8559964871516177481748) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 1117018061242564708) (lf 7969885260326791331908) (lf 8117414157133615939732)) (node (lf 12953575607) (lf 8412580091001303466042) (lf 12953575607) (lf 12953575607)) (node (lf 128108608643239) (lf 828744803935240200) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 8781623037976501747732) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 7305676349792728727578) (lf 4630585349)) (node (lf 1035927981531652230) (lf 100060390408232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 1117019159478976608) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 7969876220142187741192) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 981879286095626284) (lf 7231916400593078714404) (lf 1302663)) (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 134702523662358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577716415) (lf 6493992581253686394892) (lf 16577716415) (lf 16577716415))) (node (node (lf 14564139169) (lf 1026926277485690944) (lf 7969885246033140170794) (lf 14564139169)) (node (lf 9076653869361651826838) (lf 16643981398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 1103509464806129726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 7010483405318030360596) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 94568469331996) (lf 8781695132953935151192) (lf 10805829783)) (node (lf 106115691421881) (lf 1026926274868215872) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076843046387410583718) (lf 8559982879317617229832) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 6125057705276382412822) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 6493992592248802672672) (lf 13221798021)) (node (lf 58827026554915) (lf 125351037042728) (lf 58827026554915) (lf 58827026554915)) (node (lf 15772246211) (lf 134702523547656) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1138760) (lf 8560262117887677497380) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 12214403126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 1103489671180615706) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 7305676342096147333132) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 116557292945492) (lf 7969885249331675054128) (lf 120409073885339)) (node (lf 103916399648939) (lf 837769591081353270) (lf 103916399648939) (lf 103916399648939)) (node (lf 15772442819) (lf 5903588682303826657288) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 6494019607249497178132) (lf 3522861) (lf 3522861))) (node (node (lf 12953329821) (lf 8412535038512355262492) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 116554675683400) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 6493992579054663139336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 828759098526138390) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3506539) (lf 8191246163922941165590) (lf 548871)) (node (lf 10773096719422698307588) (lf 981870487116922908) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14295802051) (lf 1053967664244621384) (lf 14295802051) (lf 14295802051)) (node (lf 130857656139978) (lf 7010528434717234380808) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 106507) (lf 100064886702120) (lf 1044936279357980704) (lf 106507)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1103486371706159116) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7231799293808627335180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 837769595577647158) (lf 1044936279760633894) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 116561118134336) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253867162) (lf 1103500666968145956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 7969885229540465754124) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 1026940570868416602) (lf 1044953873154637912) (lf 88521223397517)) (node (lf 35738356244527) (lf 1035927976699150390) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 7453367392674450538516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3375481) (lf 6493992588950267789338) (lf 1597575)) (node (lf 56628540137507) (lf 12482723880) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 126450683084886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 972878683709308936) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 128651921014824) (lf 828753601907441700) (lf 11611119757)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 1103489670777962516) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 6125039685380314759180) (lf 1007707) (lf 1007707))) (node (node (lf 14563942551) (lf 102263641669690) (lf 8781623047872106397734) (lf 14563942551)) (node (lf 105015777091751) (lf 14227783764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 1103489672657010736) (lf 1810589) (lf 1810589)) (node (lf 3326235) (lf 6272586620770541846548) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 8560262135479863541828) (lf 1302559)) (node (lf 105015911309471) (lf 1026922976333332538) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288199) (lf 7969669054559328321544) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 6272586621870053474326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 891813891624452122) (lf 2483200005)) (node (lf 57727112241189) (lf 102259413696552) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1103463281693196296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 7969885227341442498568) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 1053936880133685292) (lf 882806693040783396) (lf 1140957193)) (node (lf 7449468967) (lf 8043735273822407524396) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 1103492969447112726) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510599358) (lf 7969732107153134878732) (lf 16510599358) (lf 16510599358))) (node (node (lf 972878685320429716) (lf 1116998270033264704) (lf 891813893100847152) (lf 972878685320429716)) (node (lf 16711622839) (lf 128657491050586) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401323098144) (lf 1103509465208782916) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 102265050841116) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 954868680561950784) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 6493974564656153624584) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 7305649325995941199894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 85770967367708) (lf 8560027928508030550048) (lf 319495)) (node (lf 90068884532267569981440010) (lf 116554004594728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663173) (lf 1103490769484300296) (lf 1663173) (lf 1663173)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 704523) (lf 7010528451209908797478) (lf 14161207443)) (node (lf 35737416605737) (lf 12214599734) (lf 35737416605737) (lf 35737416605737)) (node (lf 16644776148) (lf 1103473178908606496) (lf 16644776148) (lf 16644776148)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 116557293027412) (lf 8781623053369664536624) (lf 120409073868947)) (node (lf 105015911211163) (lf 864791189785149494) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 6493884492663606050824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 7969759133148945661972) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 864776896805077020) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1117009263874179144) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227)) (node (lf 3375461) (lf 8560081966206000955414) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 8781623039076013375510) (lf 286739)) (node (lf 125905692565637) (lf 1116978477548699676) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 1117021358502264904) (lf 14295801989) (lf 14295801989)) (node (lf 1071985919098699946) (lf 828759097586614280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155211) (lf 116557292929064) (lf 7305793446681575456800) (lf 1155211)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 891789700288266252) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 8781325796003048243212) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 954863185889493046) (lf 8781505954281794551846) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 125357211287616) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 101166210785318) (lf 6510321755) (lf 6510321755)) (node (lf 3293461) (lf 8560289126291302236172) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186381) (lf 125353654517856) (lf 1071984267011932264) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 9150566945342316298294) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 8559955857719852957704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7453376399873705295892) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3473785) (lf 8560027925209495666714) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 704552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356253318) (lf 1053962166686449754) (lf 13356253318) (lf 13356253318)) (node (lf 16040943791) (lf 7231979435594699227144) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 11543830572) (lf 6494019616045590200356) (lf 647185)) (node (lf 846773498580123788) (lf 8412553061706957799468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530437) (lf 1103509461987557396) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 7010483400919983849484) (lf 893021) (lf 893021))) (node (node (lf 10805747849) (lf 981886982677020730) (lf 7969786166841337839658) (lf 10805747849)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034719) (lf 134703463465030) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 837755296490520604) (lf 7969903275824812474438) (lf 6375612447)) (node (lf 12819292335) (lf 8634058113476532584506) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 6051252714582900473878) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 9060401163) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 26940786647049) (lf 1053944574500093992) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123534344) (lf 720650715021967368) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 679987) (lf 7969903241739952013320) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 12214255627) (lf 1071957877390688292) (lf 3288473609)) (node (lf 12819243183) (lf 981879283209945132) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 1103512760656707606) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 9060483144) (lf 1071957878195994672) (lf 1269787)) (node (lf 34638576050203) (lf 15704342624) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1103512763877933126) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 6272640663966070390804) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 10469687324) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118384) (lf 8486484164185122619456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500754985) (lf 7305631303900850290696) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440987) (lf 828753600967917590) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 1026906486007955484) (lf 7231871362397781671968) (lf 1368199)) (node (lf 102815948431523) (lf 125351037157416) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832722061) (lf 972852294557827080) (lf 14832722061) (lf 14832722061)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 1138784) (lf 828759099599880230) (lf 1220629)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 1103489671583268896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7969786150348663422988) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 1117009264881107028) (lf 891820490707484740) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 954863182198407222) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076771388835266596) (lf 7453115184498247565320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 7305703368091958116372) (lf 3473719) (lf 3473719))) (node (node (lf 11476967587) (lf 85768350007324) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 126450683002952) (lf 13624729795) (lf 13624729795)) (node (lf 59930565173291) (lf 6494001586253917896712) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506533) (lf 972878684648833046) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 828750302701420570) (lf 1106053)) (node (lf 125355399856260) (lf 837764092583575592) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 981901273442500692) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 119856096297000) (lf 8560172043696106668064) (lf 1155085)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1103464382010146836) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 6493947545257412608012) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100615985488019) (lf 100064618610742) (lf 8560172046994641551398) (lf 100615985488019)) (node (lf 34638307680279) (lf 14227767368) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321693) (lf 1103490771497566246) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 828744804740546580) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 136348770959456) (lf 7969885257028256448574) (lf 103914386137229)) (node (lf 106115691405487) (lf 8486529194683838267446) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118569510) (lf 6051207670890045292552) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195205) (lf 7969903248337021779988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7305658335394219212826) (lf 1089541)) (node (lf 127005875298467) (lf 15435874344) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 9150621008329054142554) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958065) (lf 8560145008904202862600) (lf 1958065) (lf 1958065))) (node (node (lf 647215) (lf 837764098019508268) (lf 7969759141945038684196) (lf 647215)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1103472078725873686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 7969714092754625363980) (lf 1810621) (lf 1810621))) (node (node (lf 14563844233) (lf 1053944576715079738) (lf 972878685991010346) (lf 14563844233)) (node (lf 135801968320663) (lf 786518) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070879) (lf 134705745166440) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 6125039689778361270292) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 85768349745180) (lf 8560289158177139441734) (lf 4228112407)) (node (lf 35738356162593) (lf 954868679756546112) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 7231817306008113594376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 7231844335302459260950) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 8560181047596826542106) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 116553870278696) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175256455500754599946) (lf 747672312786239496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 8560262102494514708488) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 12885426187) (lf 7969876235535350530084) (lf 1812111379)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 765696606900404250) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 8560036924712169029644) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 126452897726536) (lf 7453367408067613327408) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 136354743648356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 1103512766159634536) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 126454307012636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869298094524989600) (lf 8486529200181396406336) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139051561) (lf 8560009900915381501960) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 8560036930209727168534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 1053928084040663068) (lf 7305676353091263610912) (lf 40134926016521)) (node (lf 129205167055019) (lf 1117012562409111592) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832672909) (lf 666609718516678668) (lf 14832672909) (lf 14832672909)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 15436144742) (lf 7969786164642314584102) (lf 14295408787)) (node (lf 11879702701) (lf 12482953274) (lf 11879702701) (lf 11879702701)) (node (lf 104576584816600607743361050) (lf 1103473179177041956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 972878683977744396) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 9060483158) (lf 909835988728627270) (lf 18143888236557)) (node (lf 12685107373) (lf 1026920777310076982) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 8781280757807751200776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 8781442893991406600212) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 1116978477548503068) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1035947767908483144) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 7305658325498614562824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 7305766419586253045782) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 8781532967083465801750) (lf 286725)) (node (lf 1351717) (lf 981870486714236956) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 128649974775880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411962027) (lf 8781397851398063046664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9740205152083120300038) (lf 1138728) (lf 8560081971703559094304) (lf 9740205152083120300038)) (node (lf 8633913990596238000266) (lf 1035953265466703912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 1103469879031496716) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 6051207673089068548108) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 16644104312) (lf 909828290939273254) (lf 117108525670533)) (node (lf 3959873587) (lf 128655343566906) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7969876222341210996748) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875817996) (lf 136348502523990) (lf 972888582535184458) (lf 10478164982626875817996)) (node (lf 864795044787617948) (lf 9150539923744552026166) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099004218327990436) (lf 6493920521460625080328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244351) (lf 1044936278552674324) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 3506547) (lf 8560009910810986151962) (lf 1138823)) (node (lf 30239724216359) (lf 1053936877918584872) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 1026940568519524438) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493358686254) (lf 882806691161735176) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 95118293049477) (lf 125353654517800) (lf 8560262115688654241824) (lf 95118293049477)) (node (lf 103915460059277) (lf 819749695013699628) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 1103475377126588436) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7453178237092054122508) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563860629) (lf 1116992772206690358) (lf 8781559997477323096102) (lf 14563860629)) (node (lf 11437512784544503578646) (lf 15435874376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 1103490771766001706) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 8781325800401094754324) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 1053968765702455398) (lf 8191246189211708604484) (lf 8117414157133615939724)) (node (lf 12953575599) (lf 954865381221662778) (lf 12953575599) (lf 12953575599)) (node (lf 135805726957799) (lf 7231799291609604079624) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 8781695095570539806740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 7453250302382673575962) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 100062001020968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9150639028225121796196) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 8191237149027105013768) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 94567328907308) (lf 7305703376888051138596) (lf 1433735)) (node (lf 4228243499) (lf 1035922479140896812) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 1103486372377247766) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040845503) (lf 828752500785184780) (lf 16040845503) (lf 16040845503))) (node (node (lf 14564139145) (lf 1035933476472012864) (lf 8560181056392919564330) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 14630518874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517664) (lf 1103490773510832196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 7231844334202947633172) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 6715389547731715719196) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 1035933474257174592) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 6051252706886319079432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 6272631657866327261206) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 837755301926486044) (lf 828752502127362080) (lf 1105927)) (node (lf 58827831861283) (lf 126450682888232) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772377291) (lf 855758704245981192) (lf 15772377291) (lf 15772377291)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 14228185172) (lf 8781695104366632828964) (lf 14161191059)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 1103500666297057306) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 116554004594699) (lf 8560181059691454447664) (lf 102815008776339)) (node (lf 103916399583387) (lf 8043618185729653817398) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772442787) (lf 6051162634893771505672) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 828755799856988180) (lf 3178801) (lf 3178801))) (node (node (lf 105563922088092) (lf 8412553052910864777244) (lf 105563922088092) (lf 105563922088092)) (node (lf 5570617411) (lf 1026937269984591944) (lf 5570617411) (lf 5570617411)) (node (lf 16712016103) (lf 828752500516749320) (lf 16712016103) (lf 16712016103)) (node (lf 3490145) (lf 7231916392896497319958) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 8560181045397803286550) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8486484144393913319452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 1117018059967332424) (lf 15369543875) (lf 15369543875)) (node (lf 130857656139946) (lf 7305676339897124077576) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 221195) (lf 102263909990440) (lf 7231979448788838760480) (lf 221195)) (node (lf 26941055131661) (lf 102266124582956) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1103489670241091596) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 7305586270103599759372) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 100064618414134) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 12885606464) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 1103503965503078436) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 8560181039900245147660) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638235) (lf 1026940571136852058) (lf 1071975470918910040) (lf 103914654638235)) (node (lf 35738356211759) (lf 1053942375477067830) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616103) (lf 7453151213295266594824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 7969876226739257507860) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3408249) (lf 828752501724708890) (lf 1204363)) (node (lf 56628540203047) (lf 12885426216) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 136347495694422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 999900281473581064) (lf 1958119) (lf 1958119))) (node (node (lf 774704907278172292) (lf 128652189450280) (lf 7305658340891777351716) (lf 774704907278172292)) (node (lf 103915460010125) (lf 8633895976193365557292) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 1103492969312894996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 6272613637970259607564) (lf 1007675) (lf 1007675))) (node (node (lf 12416376969) (lf 954865384912748602) (lf 828759099868315690) (lf 12416376969)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1103490772168654896) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 6493947549655459119124) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 8781623064364780814404) (lf 2214846491)) (node (lf 12819325111) (lf 1035930175722291258) (lf 12819325111) (lf 12819325111)) (node (lf 135805324288167) (lf 8191029983444245594120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408201) (lf 7010456384819777716246) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 85771235328007) (lf 909828290133966874) (lf 4630683653)) (node (lf 26940786663433) (lf 102260353220648) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1103464381204840456) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 8191246156226359771144) (lf 1007667) (lf 1007667))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 891813892295540772) (lf 2214731789)) (node (lf 7449600047) (lf 954857685445673004) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 1103500666028621846) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973728446) (lf 8560027917512914272268) (lf 15973728446) (lf 15973728446))) (node (node (lf 972878684649324680) (lf 116557292929096) (lf 909828291610361904) (lf 972878684649324680)) (node (lf 16711688377) (lf 136354072559706) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 8560009907512451268628) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 105563585773596) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 981890277923536960) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498697) (lf 828750301493461000) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 7969732112650693017622) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 981870489734168604) (lf 6272640670563140157472) (lf 581639)) (node (lf 96218878664867) (lf 116554675683368) (lf 96218878664867) (lf 96218878664867)) (node (lf 1810635) (lf 1103492968507588616) (lf 1810635) (lf 1810635)) (node (lf 991349) (lf 6493920523659648335884) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 14630469643) (lf 7305676356389798494246) (lf 12013756563)) (node (lf 26941055115281) (lf 125356540198966) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 1103475377931894816) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 116557561462868) (lf 891817192172601406) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8412580088802280210486) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280644) (lf 828739306377019400) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 8560054943508725055508) (lf 3359031) (lf 3359031))) (node (node (lf 3422855203) (lf 8412580074508629049372) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 119852807929928) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 7969732104954111623176) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391845) (lf 882806692101259286) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 6051252716781923729434) (lf 548883)) (node (lf 94569074278532) (lf 8486529180390187106332) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543813) (lf 116554675699796) (lf 15369543813) (lf 15369543813)) (node (lf 7315742821) (lf 7010555456314998652936) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 116557561364520) (lf 7453367399271520305184) (lf 1269899)) (node (lf 59926672416781) (lf 11543429164) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586627) (lf 1103500665357533196) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 6051225687487578062860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546515) (lf 100064618528822) (lf 7305793449980110340134) (lf 10671546515)) (node (lf 837769598262853778) (lf 126456722931776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869909) (lf 134702523793446) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 5682272796012252938260) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 126452897726560) (lf 7305793463174249873470) (lf 121506572230797)) (node (lf 11732417495893935505438) (lf 1026920777310273590) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 108203214782563847118798918) (lf 8781316786604770230280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 7969885233938512265236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3506553) (lf 6272640667264605274138) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126457193447558) (lf 1117012562409160794) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 7305766411889671651336) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 11543085067) (lf 828755800930730020) (lf 253963)) (node (lf 846771849111306380) (lf 8633913990591875072044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530389) (lf 1103512760522489876) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711434936395595868) (lf 7231844329804901122060) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12416458901) (lf 102263910301754) (lf 8560081977201117233194) (lf 12416458901)) (node (lf 135802102669463) (lf 128657088397396) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938767) (lf 134703731900490) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 85766739132444) (lf 8560199086184591867974) (lf 2080595991)) (node (lf 12819292319) (lf 1026922976333529146) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 6125012661583527231496) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 6125039690877872898070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 9060483083) (lf 8560172040397571784730) (lf 11074084997)) (node (lf 57727649128485) (lf 105557948629032) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123517960) (lf 1103469878763061256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 111830139851395718072385586) (lf 8560199052099731406856) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 12214951990) (lf 7305766427282834440228) (lf 3288604689)) (node (lf 16040468655) (lf 8634058105779951190060) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 1103469879971020826) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 9328918600) (lf 7305766433879904206896) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 16643981408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 1103509465611436106) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 6494001592850987663380) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 119857237147676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118368) (lf 8634058116775067467840) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273269289) (lf 7453205256490795139080) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490139) (lf 7231871356900223533078) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 1026906486276390940) (lf 7305658338692754096160) (lf 1630343)) (node (lf 129204227498147) (lf 136347495612456) (lf 129204227498147) (lf 129204227498147)) (node (lf 1810629) (lf 1103503963624030216) (lf 1810629) (lf 1810629)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269))) (node (node (lf 1243008891726479364) (lf 15301927012) (lf 7010555472807673069606) (lf 1243008891726479364)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961290) (lf 1103490771094913056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 8191147079233580695564) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1117009265149542484) (lf 972885284000301124) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 100061330079798) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304034852) (lf 7969624018563054534664) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 7453277320681902964756) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 1026906483658915868) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 128649974693960) (lf 14161600707) (lf 14161600707)) (node (lf 59930564976683) (lf 828753600028393480) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 1044936278686892054) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 7010483408616565243930) (lf 1138821)) (node (lf 1026915284114751620) (lf 94562832187432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 8634058127770183745620) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833839) (lf 7969786148149640167432) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 24740957921293) (lf 9060483112) (lf 8781532972581023940640) (lf 24740957921293)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 1103466581033435156) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 828747003226963980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819742003734659206) (lf 1026920777309929483) (lf 8781532975879558823974) (lf 819742003734659206)) (node (lf 30239992635415) (lf 704584) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 1103500667102363686) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 7231799298206673846292) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 1035953267681312868) (lf 8560181067388035842110) (lf 121506572181645)) (node (lf 106115691405471) (lf 8634103147273783115830) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563297027211302) (lf 6124994647185017716744) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 8560199058696801173524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3375485) (lf 6494019610548032061466) (lf 872488965)) (node (lf 819750800901554310) (lf 15704342568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 9150639022727563657306) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908913) (lf 8781505937789120135176) (lf 1908913) (lf 1908913))) (node (node (lf 81605370723245044590002182) (lf 94562832187399) (lf 8560054952304818077732) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 94563771940908) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1103473178237517846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376365244) (lf 8560009903114404757516) (lf 16376365244) (lf 16376365244))) (node (node (lf 14564139157) (lf 1116994971498381370) (lf 999900283755282474) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 15301640278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967062686) (lf 1103489673596534846) (lf 14967062686) (lf 14967062686)) (node (lf 3277089) (lf 6272613642368306118676) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1026906483658653724) (lf 8781695123058330501190) (lf 6375596055)) (node (lf 175926223028272) (lf 105558888218688) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 7305604282303086018568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 7305631311597431685142) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 8560262112390119358490) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 5771952168) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175328513094792527882) (lf 1103473177297993736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 8781623031379431981064) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 12886040640) (lf 8560172045895129923620) (lf 1812127763)) (node (lf 12819226791) (lf 9150638997438796218412) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1103475377529241626) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 8781397853597086302220) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 126453166161992) (lf 7969876242132420296752) (lf 102815008792731)) (node (lf 105016045559987) (lf 128658296356966) (lf 105016045559987) (lf 105016045559987)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 7453232284685629177876) (lf 3326251) (lf 3326251))) (node (node (lf 10625756950164884652048) (lf 128653330300956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 8634103152771341254720) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 8781370829800298774536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342687) (lf 828755799991205910) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740061023700435124228) (lf 1116978478555529244) (lf 8560054950105794822176) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 125351037239336) (lf 129205167022243) (lf 129205167022243)) (node (lf 120959836651660) (lf 1103463281961631756) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 15435874315) (lf 8560081975002093977638) (lf 117108525670547)) (node (lf 12953460911) (lf 119859250413626) (lf 12953460911) (lf 12953460911)) (node (lf 122610379350171) (lf 1103475378200330276) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 1044936278015803404) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521691) (lf 9328918614) (lf 972886383511928902) (lf 51129505521691)) (node (lf 12685107357) (lf 1035927976699035702) (lf 12685107357) (lf 12685107357)) (node (lf 128108474179749) (lf 5534689829625983565832) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 882806691967041556) (lf 3473723) (lf 3473723))) (node (node (lf 15235080355) (lf 954848888681562140) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1053962166686400584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609002) (lf 7453232278088559411208) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539303) (lf 7305793441184017317910) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 7453376400973216923670) (lf 548869)) (node (lf 55528088969251) (lf 1026906483659030556) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940559313576148996) (lf 136347495694408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411765419) (lf 6494019600652427411464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9195012228) (lf 100064618266664) (lf 882806692772347936) (lf 9195012228)) (node (lf 8633913991695749628042) (lf 1053967664244621352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 1103472078054785036) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 6124994649384040972300) (lf 2040055) (lf 2040055))) (node (node (lf 954848892909928580) (lf 16643981323) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 1103490771363348516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8560172032700990390284) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875768844) (lf 136348770959446) (lf 999910180299456586) (lf 10478164982626875768844)) (node (lf 1564735) (lf 100062001283126) (lf 1564735) (lf 1564735)) (node (lf 1099005867796758692) (lf 828743704423596040) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309887) (lf 1071957876316946452) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3539315) (lf 6125057707475405668378) (lf 1204359)) (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 1053962166686400598) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 891813890416492552) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537246853) (lf 126452897726504) (lf 6272640672762163413028) (lf 10537246853)) (node (lf 103915728511141) (lf 7822239236948668891180) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995625029) (lf 134702523645972) (lf 51132995625029) (lf 51132995625029)) (node (lf 9187586568371679461560) (lf 7969687071156861091852) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764233) (lf 1116992772475125814) (lf 8191327237512327004198) (lf 10805764233)) (node (lf 101717107957927) (lf 15704342600) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 1103500667370799146) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 6051225691885624573972) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 1053968765970890854) (lf 8560181070686570725444) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 981886979388538938) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 7305586267904576503816) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 5903651740395191353366) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7231916395095520575514) (lf 2483134469)) (node (lf 26940786663461) (lf 1026920777309929512) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 134704670924888) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 7969786163542802956324) (lf 1433759)) (node (lf 7449468971) (lf 1053936877918814252) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1103489670912180246) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510730462) (lf 7010501415318493364236) (lf 16510730462) (lf 16510730462))) (node (node (lf 828750302433935496) (lf 1035933476740448320) (lf 8560262121186212380714) (lf 828750302433935496)) (node (lf 12953526455) (lf 125358956118106) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348640) (lf 1103492972534120516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 774704902646890524) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 954868679890862144) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 6125039683181291503624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 6493992586751244533782) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 85771235688476) (lf 7010501426313609642016) (lf 73735)) (node (lf 90067113590792198824411146) (lf 128649974579240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1103489669972656136) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 14227767307) (lf 6494019617145101828134) (lf 10403111059)) (node (lf 35737416622125) (lf 12214517814) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1103509462390210586) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 7969759128750899150860) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 116557561380948) (lf 7969903263730184568880) (lf 120407194820755)) (node (lf 105015911276715) (lf 864791188845625398) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 6124949611188743929864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 7010528441314304147476) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 864776895194464284) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 1035944469373550664) (lf 6644359235) (lf 6644359235)) (node (lf 16712016101) (lf 7231862342004387381256) (lf 16712016101) (lf 16712016101)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 8781541974282720559126) (lf 286731)) (node (lf 10773348923200854310916) (lf 8634058096983858167836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1053968763756265544) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857655943338) (lf 7453250292487068925960) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 352267) (lf 9060286504) (lf 7305766425083811184672) (lf 352267)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 891789699885613068) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7969669056758351577100) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044238822162438) (lf 100064886849590) (lf 7305766428382346068006) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 1103509463061299236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 8191327223218675843084) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 1053962168901124186) (lf 1044957171689521246) (lf 86322065875085)) (node (lf 34638576148527) (lf 1116992771199778870) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 7969660047360073564168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 8560172037099036901396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7010501423015074758682) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 589864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1026940568519573594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958063) (lf 1044936277747367944) (lf 1958063) (lf 1958063))) (node (node (lf 253969) (lf 136348502523944) (lf 7969741127546529169444) (lf 253969)) (node (lf 846773498580123812) (lf 9150404810258172526636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 1103500665894404116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 6493974566855176880140) (lf 1007725) (lf 1007725))) (node (node (lf 14563860617) (lf 102263641784378) (lf 7010555475006696325162) (lf 14563860617)) (node (lf 135802505339063) (lf 14227865684) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034775) (lf 134702926594110) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 828747003763834900) (lf 3391773) (lf 3391773))) (node (node (lf 2214846487) (lf 10469310492) (lf 8560289157077627813956) (lf 2214846487)) (node (lf 12819325103) (lf 8412670162993851039802) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 8559964864919107715080) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457353) (lf 7231817313704694988822) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 85770966892555) (lf 1044936278955327514) (lf 4630814725)) (node (lf 57727649128487) (lf 102261024309288) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098123534404) (lf 675614719150833672) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811091) (lf 8560181037701221892104) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 972878685588357156) (lf 3288473613)) (node (lf 11879702699) (lf 8634031084182186917932) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1103503964563554326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135255903944894) (lf 6272640659568023879692) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 972878685320429704) (lf 9060401224) (lf 972878686393663536) (lf 972878685320429704)) (node (lf 136352328261814) (lf 15301640288) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1103500669249847366) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 8781370836397368541204) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 10469572636) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 105559559422016) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498665) (lf 7010483398720960593928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359067) (lf 8560027923010472411158) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 6494001599448057430048) (lf 1122439)) (node (lf 102816082665643) (lf 1117009263874179112) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663117) (lf 972852294155173896) (lf 1663117) (lf 1663117)) (node (lf 958565) (lf 828743704692031500) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 14630871130) (lf 8560054953404329705510) (lf 14161240211)) (node (lf 35737416605713) (lf 126456051843126) (lf 35737416605713) (lf 35737416605713)) (node (lf 51133398212635) (lf 134702523744288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 7231916387398939181068) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 909831590682116158) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 8486367065097252634678) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280612) (lf 7231754255613330292744) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 828759098391920660) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 954848888547246108) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 6443155528) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084331) (lf 8560027915313891016712) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 891813891356016662) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 6125039693076896153626) (lf 548899)) (node (lf 125355869642914) (lf 8634103132980131954716) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182341) (lf 1026937269984608340) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742765) (lf 7231916385199915925512) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 9060401192) (lf 7969876233336327274528) (lf 1400971)) (node (lf 11068532859376786292772) (lf 119858310889516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 1103509461450686476) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 6125012663782550487052) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159251) (lf 100064886964278) (lf 7453367402570055188518) (lf 12282159251)) (node (lf 1499191) (lf 128655746220096) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 101166210834470) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 6124994653782087483412) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638229) (lf 136348502524000) (lf 7969876249829001691198) (lf 103914654638229)) (node (lf 11732412989545260630046) (lf 1035927976699232310) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 5682272789415183171592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3539321) (lf 828753601236353050) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 786472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15436669062) (lf 8634103167064992415834) (lf 15436669062) (lf 15436669062)) (node (lf 1958121) (lf 7453340364479616499720) (lf 1958121) (lf 1958121))) (node (node (lf 385055) (lf 11543863340) (lf 7010528450110397169700) (lf 385055)) (node (lf 846773498580074636) (lf 864785691287486508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 1103466581167652886) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 7305631306099873546252) (lf 2007261) (lf 2007261))) (node (node (lf 14563942549) (lf 1026922978950807610) (lf 882806693443436586) (lf 14563942549)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 134704671424600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 954848888546983964) (lf 8560262136579375169606) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 8634103149472806371386) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726941351) (lf 6272586614173472079880) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 6493974572352735019030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 57727112224777) (lf 105558888153128) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 720650715424620552) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 8781559980984648679432) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 12482723851) (lf 8560145024297365651492) (lf 1204243)) (node (lf 11745452199) (lf 1026915279752134700) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 1103472078994309146) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 7305658327697637818380) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 125353386082376) (lf 8560145030894435418160) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 126459138850916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772459235) (lf 1103503968992739416) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 10469769244) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 1026926274868412480) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500738633) (lf 7969714090555602108424) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178845) (lf 7305658333195195957270) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122313) (lf 1035913685262712860) (lf 7969741125347505913888) (lf 1122313)) (node (lf 129205167038635) (lf 1035947767908483112) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613965) (lf 1103509461182251016) (lf 1613965) (lf 1613965)) (node (lf 2007253) (lf 7453151215494289850380) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 15301640203) (lf 7231916401692590342182) (lf 10182981046450943836164)) (node (lf 11215908654132681310224) (lf 12482838586) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961242) (lf 1103500666699710496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 8560081960708442816524) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 119855827861590) (lf 1044942878038360132) (lf 1286173)) (node (lf 855786745484361882) (lf 981884780365283382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474425541) (lf 8190984947447971807240) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 7969786154746709934100) (lf 3359035) (lf 3359035))) (node (node (lf 15235063971) (lf 1035913683047874588) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 119853210615880) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 7010510420318724866056) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359079) (lf 1071957876451164182) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 7231844337501482516506) (lf 1204357)) (node (lf 125355869642884) (lf 954857684640038952) (lf 125355869642884) (lf 125355869642884)) (node (lf 56629748359235) (lf 1026937269984690260) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648378493627318318) (lf 8560081958509419560968) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 80999653353768227677749252) (lf 6442778635) (lf 7453376406470775062560) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 128654404042796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1103469879568367636) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 7010456379322219577356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 1026920779927552054) (lf 7969885243834116915238) (lf 10805764245)) (node (lf 34638307581975) (lf 14630469704) (lf 34638307581975) (lf 34638307581975)) (node (lf 12839366271999406669852) (lf 1103509463195516966) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326231) (lf 7305586274501646270484) (lf 3326231) (lf 3326231))) (node (node (lf 6936696433977169445004) (lf 1035953267949748324) (lf 8560262132181328658494) (lf 6936696433977169445004)) (node (lf 12953575611) (lf 864793387868880954) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 6272568599774962565128) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260741) (lf 8781559987581718446100) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 828755800259641370) (lf 1409359877)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1035953265466703968) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973810352) (lf 7305793433487435923464) (lf 15973810352) (lf 15973810352))) (node (node (lf 1302667) (lf 94567328710700) (lf 828759099465662500) (lf 1302667)) (node (lf 4228259887) (lf 981879282807144492) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1103475377260806166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577847519) (lf 6125057699778824273932) (lf 16577847519) (lf 16577847519))) (node (node (lf 12416458889) (lf 105562176553024) (lf 1044936280029069354) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 15435874390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 1103500668712976446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 6493974571253223391252) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 1035913683047612444) (lf 8560262138778398425162) (lf 6375858207)) (node (lf 175926223028256) (lf 981890277923422272) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394278) (lf 7453178234893030866952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7969714098252183502870) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 6125057710773940551712) (lf 11074183301)) (node (lf 1400875) (lf 119852807815208) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 747672313188892680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 8560289124092278980616) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1105992) (lf 7969885242734605287460) (lf 10134659219)) (node (lf 16040452263) (lf 102266795671606) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 134702523695130) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 128651921014856) (lf 8560172052492199690288) (lf 120407194837147)) (node (lf 105016045559979) (lf 136354877866086) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 8560036929110215540756) (lf 3391789) (lf 3391789))) (node (node (lf 10805829789) (lf 136349911810076) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 116554004594760) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 6125057697579801018376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375457) (lf 7231889371298733047830) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481320) (lf 7231916398394055458848) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 126450683084840) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 666609718919331852) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 15436177510) (lf 855785095410728998) (lf 10537312389)) (node (lf 12953460909) (lf 12483035194) (lf 12953460909) (lf 12953460909)) (node (lf 121510733373595) (lf 1103478676735262756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 7305766414088694906892) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 125353654517846) (lf 999907981276201030) (lf 15944730714125)) (node (lf 12953559213) (lf 8412670160794827784246) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867797004484) (lf 5682263782215928414216) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522875) (lf 891813891221798932) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 8043735265026314502172) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1117012562409111624) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 7969741112153366380552) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309929) (lf 7453367393773962166294) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p36949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c38188290e324c2c085532b85120bca994c3bb03b54c9e04792b6a64b0c7c36f53238f421ba2990c0730b5e10da987c3e3261d4a3e94780bca4df0b0c93747b590761ed2948c097059e03223d2c0bd2522043237fc0bd0dfe1c0c41c88290dd21e9403f800708514c7e03982d1019149f618f927ca63b00f4051531b8b261892383c0bd0e0e4c663ed88170c494c5e95d8756a613034c23f9308a62b02f438192bb01011c2638480bca627019c08653118bc2086a987c5f908bd4c361c481daa6170c5c11e530984b2111436dc0670db54c1e37f80bca60b0d4c2fc84f1176549c69388230903f210440f8654a5a74b4c3a6530380ce0924020807ca6030bfc1eb52ffa5761da297ec0d1049a0af493e52fb80ce010c225807ea5f30eec17b527d80ce4a743ed874d045e004c002927ca53b019c378871d25394a3e9478234a5ef0a2418052f581ba06d40478353063e055c96f92f3a5261c9236bc019017a1b5c36a475b8fb61d6a3cec8290f394bc610b821b25df07cc15947ab8f121eaa976c7db0e514a2e94580bca5d7016c15192e983e60852973c70101794af695e81daa5cb0bfc159528583e24a12971c0670196027c03f92e1a5761be296fc0dd0215099e1a98266a5bb144c248852f09ed499e0399266a5b702ac15a52d9811e099a96bc2eb07811de64208778886701d41f58432a5ab1d6c969c7db0df94b461548300a55f024c15492aea59f20bc3c752cd85a208f2965c69725931ad44168841107d1b8e37187c6a4cf0b44933524ba42a15123e8c8410fa11dde9258776905f20c441752c78e0e02f23e0c8410f811b9e1de86e70eed4b162e591dc8e1b1c3441d86eaa58709a405e86d70ea91d4e41c8752a583074c06452bf83de164c11b474990521d2295ec73b257720a437652b982f2076a959c06b049a4aca95bc069017a4a44089529990961dda37bd2990ded4ad63aa9299a5320bca959c03f00f94ac641d86f6a4db49b417951e38caa1ad48f1881ca4eb195493a87eaa55f016c05652ad8e8e4aae41d8754a51f4a3c3a452a180d64a82954c1ad02f602f4050928b8dfe20e437a4745819e0a4c17946e18126014405646d38e8a1d3436986e10dd21ea494552a78e0602f236dc0bd0dfe1c0c36986db0dd21e94945d28b01014a9641487a4a5471d343ed87a8a54307bc118529f87c61334218529d80fa000c085529b80aa47ca94cc83b0ecd4a5e04c80c8a52b4a4405e46df8dbe02f2949c8290e314a4638c928f90521c0a36fc6df0e094a3605e870705ea1dae370876aa517001c215471590721c52940c06925014a26034804101a24a1e03e926b817a49ac374528585ba1c9e039832b04791c6e40a87268dbf1b7c38d810aa4f349e43a25283836a042a3dcc8390e891c8e41d87228f4320e43d046d790761c02005c1590e461c9c36b86df0e021ee405e800b08b505c604a8170a503037405e86ff0e021c0c36986d70db61cdc391871903ba0564297810ca4ff1c6c40a874aa4fb042c03e927b8e2a49e641c86e8a4ef20ec38652759096207210fc097043d11a604c8468a4e71b843a6480590822012938c74d017a1b84383421f85b20a0a10bc2170042087a0bac09502e949be0f7822e82eb039c0ba526d817a1d94935c8390dfd49a62e4863ea4cf07c411e5265804600dc10a526380ae47ca41ec83d0d69498604a81748eeb18b436446e58dca1dd292fc1fb03fa19aa92ec68724b713a4339834d0d491b8e3718834a4b30e0433b86bca4af19ec2e88694a4ab05540c15233a4661dda929c681084a133a928c67306961a92927c68b0ce60d24352524d8fca1b8c3c983bea46319cc918478b83ee00e2373c6e70f15492e373878b077d49261df83250f161db6425876ca48f14a435e51e586fa4792922c37d0ce64792921c5250d7949062a187c110821f8291fc1d9077d2b4626e8ad08d3319b434c523d8a461af291dc4db084a46e291cc2270645208641086548f8720c43e147cf8f9e212c39652378d0e1b2291ac84b0f9d48ce425882aa4631794350522f89ee19543e98831104148b6267922b8f7e1f2642587c8a4530dc41b983110501489e911866aa44b0bf40645223806600d42b3522184020b6c140521f87021af290ec2d904fd486e16b8280892f123c24b840500321e6441c86d0a4331a5490bc543242b20bc41887e28aff19d42bf52138ce2135c24684ac9e0b3c14149915ca42307cc150827ea41f0e7c1b8520d81320fcc234520b85e61d1441c8764a4130dec1ba478190721e02903c37f0d7948163d385ab902a1c6a21ac4350b4316842d5866aa4071ad43f78831108507de0fa81f70cd5480603a8432a3ff039425151fd838e14f2353c6890d4d47ee06181e4a3f319cc34386a4a3ef031c0f251f580ea0fac21a51f380de021a8f8c06f086947be35a83bd107e21043c651ed8cb647ae29591e987061af28f3c65b0702479629586bca3c7212c41e51e185b60a0a8efc1f904fd477633686970ade476e41687ed90821fb28ecc5b92399475e28984f6a3ab03bc0b751d38cda19fc34c51d18936127401c51cf8d5a0c141c48354a39b07e416b824489eb144c355852f092213d28e5d1cb09ba137c5e051cb977a139c5e751c9a3922dd42738b86a393137426f8b78a38f089c12d46958cda1a528e2c425089d) (ReplayFast.packedGroup 6 0x4eee02180d304b2112c04053b98aba182a9dbc0cf009249c29dac043087e10ac9d9d32300fd4ec69d79163089245629d7c43f088645729d6d3ad1baa032c75c53ad81a203346b953ab8392039c0b653a98a0647529d3c3bb03624af29d2c1bb063e042a98bc0d3049a0b0c0f7931698db31b435e52b38aca4aca2dac4ed0a7916c62d885b50cd54e8e31d86c6a743159c335539f849249ba9cec68f0d8d0fde1fb83f50cd54e6e18f870124fe08ba998c31f01b249bc93f810aa2df4cc48b753998e361bec05053978a5e07729cac1e9260649e4117539380e2073c0645391879a1af29c7c6290c1d4e362898822a7171bd4050538989da056a9c3c75b0dfa206a9c2c1d3076d4e0e1a981b702ad4e0615586bc873b0e74064537f85a64b029bec1d326694dee1ef8428a6f30df41b9537787060ad29bac0df02394dce0e7807126694dc60ee80a126df4ac439c536da60e10629b5c5570c214da638786f8a6cf49dc07b53658df20282987d2bb0e1e4a4c987807ea6c700f403e5361862e0eda9afc70b01e94d7615686bca6b74a6441e5359862e0d3a9abc6730d79482e15e858d241608c29aac10d0e2a1c2a9a9c4cd022519563bf8654a6a312ac07b534f83a614f29a3d347076d4d360148214a62f0a3401e9316a6971dac17b53498a4e1af29a3c2e10d8d4d1602d82ad033202b29a1c57d08314d063e6881ca67f11e435e533d81ba06b437c86f50df64a4c390873d0216055c0ed831706a20ee41db533b813e4cbe37c92bb00f94c761f58418a62f09a498b807ca6270e0c159530f81ee135c086530b8d6a4c263ca83bea60f0fc41f7866aa5fb01f497cd27b25054ad615d828b03d64ad413452e3907e1f942a152bf8dd64ac40504783a5561e0a951c52b253f066435e528fa4de1d2c2d59282a5174a8c215470380e61c0a944c4890c4902f60de80bca50306e4940400b8122002a938c08b2515475e0359270892f01ac9474495892a125a21ac0750869212e04893088da701b43694849835e4a22133c08f04cd211e15f92f8908b0244987484380da4afa420c481253d20ee04592e2907306bc997483180de4c2a043c075010d20a603a80c8904f06bc9894821835e4bf240dc08b2639206602f82148103019c040407d80ce01f2041c067010501fe033807e810b019c04246018d5218022ffc6a90bfd17f635485fc8bf71aa42fd44f98d5613e22b8c66f0ae115ce337857282af02340ab422f80d608ba051c08b014509a6047826882b302340ac415b811a056a216c06d085910ae036842a813f022c04f445d81221172214c06d085110c60368430885f01b4217423380d608ca11bc06b046d08c60358230846b01ac11a411380d2044a086c0690219043e034810e822301a4088410b80d2042a22dc09108b5028604580a0896319c425844af8ce212ba135c08f04d5117e048845e8d2f19b434b43558d5a0d5227dc6ab09f513de35584f6902f1aac8eb435b8d5a0d6a1acc6ad06b10d5e35683568d3719b434d44ad8ce212b22bac66f0ae915b6337856c8adf19bc2b74815906220823fcc8310ff11f2e41887ca8ee320c43b847ef90621fba407c841104d1d7e420875e8e5f210439746d990521b62387c8290e1d1f9e41c93068da320e436847b39072203a3cbc8390f651e563cb87948eff1e5c3bf47638f2e1d8a3a8c7970ea11cd63cb87348fcb1f9c3f247d58fce1f523e6c7e70f991f1e3f387c68f631f9c3d847338fce1cca404c81b10111fee40d87fa8f5f206c3d747f190361fc236ec84b0db9200e42588028fef212c3fb47898f122062400c78910011f763c487dc8fb71f6c40b47ff8fb61ffa3a1c7db0e851cf640a873c8dab20ec36a479b90761e6a3a0c83b0e811ad642486b4907f211c35a4827907e1ad2412c8450d69208e42186b48cab209c32a481d904a19523ebc8230ca91b7640e86548a3f1f5c28f40198dba006236cc6d900311b5636a80188da31b4400c52bd81a2019c95e533986a606dc1628392a4df01ac937528381ba01a494152df835a4b7a966c07325994b7635592dca443025c910521b812e486a90ec09724391a9e33986a6a423025c90845818cea16028ecc07323b108f6039823c848b01cc122424180e6090211fc073047d090e0398242850f025c143427f812e09fa140c09705010a0e04b8282a3bf025c8ef4285812e0a12350c6730d4112f633b84bc823b01c408e40ad812602b22c3c6750b0d160e33a85828b0b19d42c244c38cee130a25fc677097d12ee33b84ba898319dc26046a38ce61a8a352c6730d49475604a91d482df02540b7416d812a05b20b9c09502e510de03a8436a4631a24918533787e648028e6c07323994cd617080c8a57b4af403e53338512085296fc08d01b605e40ab52b38ac600e23b0c81b0ec11bb637688290ed24be23aac0d3256506861bf82ae833f068435d819e8e330afc06a83bb05e11c060db806b063e4b7a17ac3bb05e902f63ab8755105220ec38c8701017a043221cc075087114d69498784817b14d405e52ed8c521b323c3c7db0f0d1d36976874ca663441418f8ff08f7b1e243de472190721c82997c0d902154cb604a81cd0191478604b91e089df13cc27791e2a617014404347058e0a02f2954c0cd25514bd603592f4a5174a2c0514711902a1c42381c067017a)) (q (ReplayFast.packedGroup 6 0x3a5c45285cb11513a5e2e985d9133d3a06780828f21ad320e144802f003a0864060823d01260254641888b123e176410490329907320c1478fa9205d320e7408e97063e3a7a43dc92310f6320c74d8ec78a4e530274dc093012a3c5479848f984c22354a6c80c1005e08f41448099003a025c47c8ec71d3640ac10c881926d6248c456887b26b6089c4d385e10c5a18fa763d4d904c252d4641c523216d23e61448093003a00bc1e488f906a63f1410a8ec691f30a2400e802f21812356a6b801d005e320c1e883c9027e23547b38e9b20564ef447c4f67818200bc11e8097012a3eac81a903d208236dc18f8f66a1d709241238e069ecf09344454ee18126025c7b3912f21d63b84705817f049a21627e2c28f05163bb247cc3cf0d7923561e783c907a20304017823d05120264049801d012e085446a8fc506a6531c9b588f91d8d3f16144801d005e085404b8fc511f2537633a86bc990753646414ec19f8a3b0443154c784c2240a860ce9b042a40aa641cc830126025c04a83cd29c64304a6e8e9b81260254147828b1d3543061e1886102aa531c8608eaca9c70f0c1e688610512007401782152056055476094c721830d4c7984ec79d8e0a3486054c7a982537c47748f9910a082447c54bf8aa215ba795c2611d5b025c7958ead02f605fc79e4ead9e56024c04b8e6b02f23ab2760c093012e3b040bd90609907026404a86bd0cb652fc287886111de024c04a8155190632740c08cd4a16f531c43d4fc5a16e3f1418f90a6a9c314ac0d354df8132025429094daa9b314aca6c54dd9d320a4c81e502b8126025c04a8e9520520a3481554db8932143aa6cc381012602540f181a4a5cb00740178214a04f4b94a6a4fa9a04e0c7c7d44f15a6b60c7c78a8fa703023a02a6bc0bf005a04722cfc59f0cd54d6e0498095202e3ca40c08e9699b71ab404b809506b6336c9ad54d586fe024c00e8097005e481ca69d3bd0569534630b826106b617f4a67c8090ef9406641287f10ad93cae0498097012a3a6480c81811e55533640485fca79311fc9e454cb856a532600e802f04354ffe9ff85fca5cb1aec049809725c9531e0aa898ea98b1ab440754c3916e185c48154b58132025c9c754a78d5a529a798c093012a3ace7598f30864b19fc1924f438126025c1a98ee702fe3daa759d4b51e8605fc759476f8ef21dba798cf3120390c9619286990dcb1b9441b54c1805a007408354bb8132025c30b86192976248aa5fc02d003a19dc08354bd807a01fc970881aa9774dac48f54b983c60f52a1bd437095952de3368695105a1fb440786490add40b6762817b20593cc679881811d3d52d60bc817b1ce13aee0bf8ebaa9670b5c0fc823ea963112c12b856b14c552be97d94ada4f6042aa55c2d1294152a6321864f099d529e30b8261107a4a641aa54a583fe080433554a3811e0aec96354a183e208faa4fc06b03d21b42a4ec3d10601526e24183e30b2610c2a4cc593085d525e06e87a4a92b024424087e6a927033c06a8d62a923072c1b5816ca91f17ac140548d838a0322a45c2cf053652260f9827ea90f17448e191290b2646daa42d1db0d2d15ce2a88572a90751bc064809506e9520696491d2a7674ecc2144fa39ed617e47d1547fa01a403c2c68fd6a8fb0af41608f60a8f713c422d52d5851a027c96a92d8a8f317e422e5477836a03740ab547585a60c02a39c7e5107d51c6065803d03ca05dc0505351809a4d42311c5f90c4551be04b946d85b20322a35c60d241951a62358e768e1b1124255870d00fd519e06c80dd1cc51c3638680f6a8cb1b5437547a580d21e92a31c0d902fe4bce0da815725e60432a30c28d03de4b62a2fc0630afa086aa2ec0630071516e0f5828f25b151662af86910cd5515e15d81eb051609a2a2ac4870b1610aaa29c1c901ce047294ac1af252a0442a28c1cb06d60b641db544f86d64872a26c5190a861f843f187c1105e12c4257843d0c8a1a52a25c39906160dbaa24c52b015606a2a23c54f0add511624684d5095d510e34585e70d455106070816ca87f126425d543d87e610e2a1dc7ef100d50e633991e8a86f1f1c41f54358bce15faa19c5130a8950c6290849909794fb630a93eca85f1264260542d89321044260542b89ce1a62a14c825101217faa13c4110b09509613b9208a84714b428554218aae182aa0fc65d0d79507629184650a11506e3f08542a833156c01c5417906a1a62a0ac1050981504e2ad855900714f9e28d93e6a823138c25780f30352503e0eb854aa81b0bec064540b86f61af29eec51527b9502631780c8a80f4b3c1df5405820212f2a01c3610d79500626c93eaa7ff202441253fd870e0efa9fdc2770c194fe635a86410d314fde2ab8580a7eb4b2434a53f3873e4fc631486c8a7df07cc14053ed8122023c9ef53eba5921a629f4c1d707ad4f9e046808b27cb07640c253e3a5ba4f863e9882f0d314f7e2a885fea7bb123c27d53db80d61ea4952927327b34a9c9ebc00f04614f5604884830fcd4f4e04980c8a7a3007c10a53cf835a0374278800aa79b148c28747d78b2e1fec3eb536f83b64dbc04f439786a60e5a9e5c05f04354f261f18445278f10ac9918080a78b071c06453c3808a01a406693c110721c5437a4feb9fd611147f353c18302027a9dfc2bf07760e4a9dec6750435) (q (ReplayFast.packedGroup 6 0x228c212840322e5255e03a806f1c4e09348a5492b80e601c44a7894d12a6256c4ab86810ce2123428c82270a9e24341d6834112560c0c356881f2835536634386a300ea01cc037802b0036440c6fa863d0bce43cc20c910129a610fc8558253111d534e00d802904354d06340934124a5531e28c94c3891a494c2a187c90fbd53062f3821aa9771ae4a6953bf83624efaa5bc2bd27b5512e15e91d68da71b4c1185249836a06dc92452d58cca19a41015259850e0a04185922f86f60dc28f1c3df087610a28bcc1e922730b2c11844bf804600ac018803723a212fa897c55d0c2543be2d794a0a1d742141269078a1cf036c0bf8158a1831a3c36450b78582033c95350b38a064982853d25f0479414622e86210fb61eea81ec353051a41440ab8003002640f2828c7290e361d6c37d8267000a027a820d1e5015940fe278815aa07b0aec96a5033836a0374089502f87f619aa815c2c3046d40a6075811c9f8b06ec08942ed80da164c04885f903de0bb4118889b91361d3a176c2ed04d21d7444dc7890c410bb6176889b0c413eae20b805f0b093ea6a03869a9ecf0644a204f43904a20242fd4f4186f2512a797c8f50412220278ac82d0fda15b2770c5170d560c140aa922e8f9f1f3c0c24ec786f21af2760c62d0d1a1b1a74fc67b0d293a6e2018e978aa215b26dbc68f07461b2a49cc1c528dd24de232847c9267155c138860c925b0e0c05582b2921745e4718843f230523e66fa9101087e440a46ad0e9220a17e488648c3a04e027604e88c3127a19b448588bb11aa24d447c8917105a203c35494b51275245e28c8513125a537c49945478a5a151a461c09d1176242c43d801d005e245c34386a30bca24e42f389370432223410482272155027604e88c31211336e341855323c526861c387758d1a1dd24c1c2931dbd25fe104857492f314ac1c0935692e31a2435148c38d0e230a4b4c3e30dad230e43d88c30d4602fc29e89198c6e1b1a48bc0c1122700bc11e48c390f6537c34386a31183148c04c8093006200742f3841908f922de18a866a903b51cc2a2409d813a23ca323c81d071f1f1c256409d813a0e3a2f8c52924b10e3ea6c8860813b17c433686ad0a36191c04e94bb122620f4a6f92351232055496e8916813b191c28d85f10cda1ab443d94d7013a1864407882d071e474c26e8966871f535c43d85f10c8e19b428d86ad013a1864407882d0d6a1dfc18294df071e0d5c0aa91d309ba25e2445c53d25d90e3e1c394df29ae21ec2f88647071e02fc04c80970a7a1b2c32f8610871f19b428d86ad013a186441e9235060a19fc0bb838f29be222c4c790b725ba260a445c6ad0c3220f44018305017e09842a894a70bfa0e1c30d83918a7a1b321c7c6ad0c3220f404c809512e209842a88cdb0dba055424593cd12d1027633f851b0cda1ab404c80930112025c04a888b107e203c3f2882d0d32137404e898326d625fa04ec3050a360984a53903f1fba3b7c89c8391071e02740bd94970902151a445c0990126025c30b88b726d625c4293841108f9191e28d85f10cda1ab443d84e30c8e222c33f8699105a203c30b8619116f52d44d0488b89c6146c33694bb101e20b434c867d122d216e313863e8c8f026404b936b09c6146c33686ad10b6191c4458099012e4dac4918261227e177448746478132025c9b5866d0d5a172445b94bb124620f44078261100620b434a86430cf2191c2fe94a71173186c1c386c8916f026404b936b0cda1ab4445d1d3105a530c407485b8a36138c33686ad10b6203c41691d31115216e04c809726d6185c45645f190f622e445b88c11b6e216c28e83050cfe1ab42f888c48be73d04797817b1cdd17c63368099012e138c34c882d101e230c40f854d0c22232c2f885f32271230e04c80950916123c9e688c29b6f19fc1c088c51b6e123c74b8525118536de27185190126025434c882d0f8212bc07994e0916f21ec0608093005e0254a6f88c3047a21fc29388b71172026404b809502aa40fc8269037044e231c31690510bf2183c46548b790b60e046db487b90f6409c45b4e9781320254245848f0a1e230a740c093003a025c0178c8384360ad2498c093012e0aca43dc34d121221ec4858931070224d447c8e0b105a320c4964e0b812602542948db78202069a641c7c107022354336851909c6203c04980950d56192c49984af0a4a03cc0d3493191aa223433f866d0132025c43289350a3623e4416880f0d561aa4499893b29be4dac496893709c6176410494b691f3474c26e893091ab026404b86170c3224ec9b589369143120c383489b8fb64b1a44acf3902f6399a43dc34d1212535ca6c88d510f623e442c88951d8e3ab244ac859018200bc11e83d1079204fc7b3815511361484a6088951142050c77084e31e8523e60178289003a085464180c1005e08f4144801d012e429c6db88f9216536de04a809720520304017823d078e52747604c83818200bc11e8289012e320c6db8e0b1be2095c12990ef0c7a439a705c0c10126025c12490eb1b3e35a41e3949d1c16372418f817b10c536de09f81391d5a2182641c01d012e025481a824923e636da47cc24d23e6378243dc8d529ae0d3448494d9018200bc11e82890132024c00e809704c223e41e3949d10f64dac30782190c72189c64183531d02) (ReplayFast.packedGroup 6 0x1af47638e7306fa0dec04591fb0ece0a4c10a8f509e3301cc7ac85930596121c0388f1d018a030c0328027005202441f190510bd617e47b4828105120dec93686bd247a06d4295816f1e653c5e0398f591f22164c1658487018a00a478b8f8b07c641442f585f9050e3da278bc0731eb218f47b8824d01a63e4416580c5005211b423786bd1ce6022c78b827f1ed20a3495092d31035232631e846b08ee11d435e8f2111923c947cd8e771f3e022c2438f1702863c62792cf21018a00a4048847f1e2e09fc78c81431eee39e47d193171ed53c5e0618065004e0a241c1837f02da07943b38f3f1cda3dec796803d05964aa23b3c07100ca034c12682bd24da0bcc3b392b1103639940d78e609193030c039807100ca009c7aa8f171eba39a4069947d08fe00f4464828907060dfc938816d03ca06d40d79016919301cc7b08f5d018a00a413f860f1ea60a342fc88c89e43030c039807100ca0df41bd837903ca3c6479d8f551e2e3d7473480d1035e51f4048847f007a49c4954828d1e520d947a94f1980e2019478c8f251ef63d3c7cf8e7f01a6093415e81af012211fc01e92869e3301c40378065090e3c649d68f491e423dd473b81af049a022c01e8f7c9e33164c1658487018a01c4032802901220f8c82885eb0bf20a0478c8e6b1ec63cf401e80cb049a06bc7bec07d257642da7b2c0c500ea01cc014913b1efe329c7ab843f088a3df47c2846b08ea18dc7c086bd1f0e11fc1f182cb0b2641442f585f91eca0a1c1bd8280a2774f5c09b80c5018601d403980292a7a550469b910722fa10fc31b9175231a11ac23a86bd090e0b2c2c99185032e0f8c0f2905106f217ac2fc8287227555061a1951caa7b54f42268443230154f68be844523154f5e038806f029e0d0c03a84eb09724f5c8bbd177089610fc8c05177a2e611148bb53d780e618f49eb9535087e54f29ebc06f00ea18dc485863d00e601c4032953f22e644047f69087090e164c16580d1035e189440987890e924f5c384553f80ea01cc0388065087e010c8818fef2112452c16580d1035e01f437486eb0de24f54958876b22f60bdc23781d901423be2a9ed101049a45229a1c02b00364d0a486c88f121954ee457944d112554e6a5b8011086154de0cd80acaa6b01d4039910304a2255c31e9180aa67009c00d8191020d54c625c84eaaa5f03dca96c4a509d554ae2be94d2aa53022c01e80a10df21bd495d92930fce01f4112810aaa1b0604a865021aa5240840bf8eb6aa5306040bc8ea2aa4f1af40bb819901423c2aa92c5232a29548e232860aaa430aac180551f863e0b2494a551d89ce136c4c2551b868613aaa72c68d29c9546625984eaaa2f0f8c22d5497836a525aa8ac0c3004e05bc8f29260aa27123c25687bf246a4a6427b817925be076c1c58354aa23543c6c08d5d02f635faa87d50f1ac605fc6d9550f830205e46b0550d81424da69b480f6aa1701bc0388da3036a06bc6dc8dcd031a47eaa84c2cb057a38c431c8e12922312344889252aa0f005c00293c6aa0b01d403785d5084a393a4bfc61912fd54062469252a9ff0dfc17f83da922b179448a54fd8d160d2435154f78d0e1a8aa79c48d09594ed61a691f892a70f7c9da491980ea01cc0378dfb06bb42b412990f886870d0ca79891929ee0d2c495894f06ba030c29e849912c6253426d896a86bb00a434386a10bce19cc06280c3005614f49188637247a48dc1db835d06c219ac9e684650acd253e4a7895309ae25ea4a7c4d509c2253a495d4f306960d0c49554c1848e092470e492b8d0e1a84039806f003600a42f3821b125637fc857863d0c6e010479790fb2256094c06982c129fe01f2495c01b00521a1c35085e7043648c449594fd04925302a7ec06f1bda0934a7e492b80ea221c453822d0c6e540c31e892b2a02458aa81c07500de39742c98e4aaa03006c014821b00ea034c49590df1e5e4c0ca7fd2ff05e55306039806f1bfe006c014863d298153f600d80290c7a179c10d90c6a983387412394c11bd953ee1c0923ca9f31e6c20254f7869a53caa7ac6370d412466343834312321a82a79c34323f124564c08915044e225aa78c23724fe044aa77c5110d7953b61238e1ea9d70e0c05582b6a8930e0ca2454e9870e48daa73cdc7049e372aa71c25104b241baa63c39f06f20f5a915cf791b0a09447aa4921a48212b2488d22b09592436039806f1bea43cc12990aa911f093412490be86871a1c26984e9111e1a8c1a18918911f13a434384d300ea01cc34f834b111e2434a71807300de24444ad899512de26044908519091a1a142a187e10fc61f043e584ad099e10f421f8e02922323a4a638953129a14644888542a98f01d403985d5123710948904911891a1f8c3e5925311bd243644794e511f6089c486891b122a531c48854e580ea01cca71c62d0b89538603a807329b1223e03a8073113a225c44788930a3212342a187e10fc61f043e5921324a6100c45388a329b315542e1492b912e10944474343a9b21a1c35185e50bce5384a69802b0036106403794e30686256c4b7899d0806389412490ca868700ac00d8419044e24ac1a154e380ea01bc7138249219924ae2c994e2868701cc038892b06862432a71c07500e601c4037890b084a1b141a18914a9c300ac00d841900ea225c4478893114e)))) (q (q (ReplayFast.packedGroup 6 0x48c41908984a34f11042238e3e9efb115403a807300e201bc6c58d871afa360c6c784cd0882364c7a4c97b09ce26141a58914903301d403788191e92362c6c784410c7a364a7a4c8191e921114221863d1f413d2603a8f95089a18f47cb481988aa3df403a91a724da01d403980710052206409a863d0c7617047a48445088644a480891c3099a164c4c04f4980ea01cc03891a308d646f422690df2142402488f91b91e9246ca8dec07500e601c48de90e12242403485191b51e93122416582491e91469e03a807100de469c09a863d0c764f5c725944d9b4e374c263853f12f54f5e03980750b8201c403793cb1b5637fca8184cd13014f2e03784c5088225ec29f8ddaa34f01d40378e271c56110431e8e2ea3474f2c8d1844d234d4f2e224844b236d3df603a86bd1eea3df431e91ab275b353c2248d44a35710fc222844323554c5e266897aa4db18f4a9e51ad8b2645e28c2c1ef23ad45ae161945aa2cf3dd46a4515d85864a8240cc2a7103144ee124939492e7137c26b8972a15b3e8c069807500e642b476b8041202f0a4c997881a9f470b9412689189f3f06ec93e4f9b86f605b2723ce4f0876391a7c8c43b1c313e1e15e81e905263e1a7c5c01b2a6d3e1e93880a308461be43a482309f030edc71a4f7d80ea01bc6388c6b0876319a7bdc24728953dde34386a09eeb00ac00d8f718cee19d420c4f6b82c60c2c1b84f69a95216527b2ce2f087a389222ac45511e13d8e41687c109613d86126889c87cf0df435e43e5811602446ae84711b190c862c982cb254e4a94218801507ce0f9495b8321063a364634a899d8dba20aa371c68d0b8d1716371869488ab030c03a807300e201bc03285c50686550422a8d8b1b0e35f46c88d8f028636040d784eb0a7a149c2768499098211ac23b84111b1a3574048847f07c6267422d80cd0c7a18dc3de8d8528fa1c227acc07100de35f40d780731b0601d46c580650c7a18dc6c28d9528fa03542438593195610c400880150f4932ae3d392a50b564a9c006810c933b01bc0398d8300ea362c6c994e510bb163c4ce89a888ab55042e2807500de1154713813d1c9511561a1951d0686171422a807300de3d646fa8de510ba38bc31b8e310b2632ac2f094d29eb317141a1807300de04f46ff8f590b9210f42c78e4329ca26a4a26899d082225ba7acc4550b8a01bc6f680731bfe0d0c00d80291cb618dc10d95030bc232aa43ec5510c2a15ba42ec06f0b8a38ac1a1843d2a62389222ac5c506861154a8e806f10ba38ac09b8dcc90bb04f409a8dd688ab17141a1807300de115443e863b10ba38bc7018e1f048e22bc273813d1cb5217610284411eb2092c42e88af0bae228c7aec5550b013d66039806f1bfe04f46fa487d80ea01cc03785c10c7e21f46fa8e2f10bb163c42e487d868604f443e499d8ba2175c4ce487d80de21f479086bd18ee11046384f21804e006c293852b020d21f61e680c506023c841c1887c9e4b53b47014f2180e601d42e0806f09ce521c72d8dff10bb092c45344558b8a18dc31e8455027a2146039807100de37d46d18e311c2607a40d784870b26091c06a8851289511562e2863d0686115442e84e709c225ca42ec07300de37fc70e82472a751156038806f03ae053c2e483430202149c42e8f2107fe21f4273869b08aa1ec63d8883490fb21f40ec89489e43030c03784bb093214f472c843b1c89217629386770d7a040431b80c50056006c0148ec706fe0f0c056827f10ba12ec23e866509321834234485d868610443ba85e88bef023495445c58b8a17dc09e8f648bef17dc2e485c51e42110c792944d0d3620d43f285430a362394080885c9ea31ed43a34f4f8a9e15b27a6c07300e243ec8ae916b1fd2431c23584870596459c7a4c09110913cfe164927c9e7b15f49e54f2f8c6e46b2796cf2d0492094c31e90fa9e5b42bc126863d218d3c961a189049e430d0ca8e85f7068601d4039911f0c6e18f48dc916305960934457807500e6447c31e9163049a034c03890091a9e172406280c30d3620cc41a87af0fca113c2a48543008606bc41085110a3649f418b86bd257a466c1dc83b706fa21722fbd4e50b8a3d9403a85f71e421134792813d026a4282792c13d01a2112c226807500e6447c8d1825108ee3c2c01e807d0dd64ac4050881b02ee009c00d8107051201d400d80290822087479790de9e430d0ca8e8075027a46da2fbc5c51eca10fc22284430bee04f48d545f7888611142e28f65027a17dc09a90a48bef110c1a18f650b8a04f422284771e22032c23591bf08fe02440399129238201c42fb8065195610942c9951f23861b148cf4cab9352513434d896f106a04043f288770a36150a2fbc13d202117167b2834300e632ac2e2843f088a110c7af8f8f08d611dc7ce8e7d012211fc1f1803d019653947908fa50596164c82889a90bda17dca26869b12de20b420887ed0ada2672790cfa100e23c8c0398f5f0c763de412682bd1e2e050c7a64f1780ca06bc94345c599560d0c03a80731eb63e5c12885c529ca229a2e2c5d1115d17062e2865f0b8132ae6558f169e3311bc73a4f1780e601d47ad863d1ee609344404cab9eca10fc2218767119300ac00d86770cea106465547678c7a18dc039801b005223247ac8f911ee2121c069824d1e2e3c647c5846d08de) (ReplayFast.packedGroup 6 0x3616269943112c53606022817f01ed35f6387872498e7030c013818d06c205b24d4c18126e1227600d802926ba08523b3c04508ab0334a8642ed80de01d40388da71c4e0bb472584550b921a7c22987af10661a6c482445580de01d471380711b4e0bb47258e4f08aa13ac3b3889c932315fc451c6650981227645785d70ba2228c453841111391d9e03a806f1c9e01cc6fd85dd2a0a093c4d48e190c76170222ac07500de393c0388da705da392c0398dfb06861a742968881049e4e8c70c42ed898e08b626d84df0686265a0cbc07500de11540cb822d0ece0bb44c8806f18e604f46c44c7398e601bc21e813d1b2531ce038806f028604f46be8d81099a3d62176c767045a115403a807300e201bc0328c631b0e389c6fa8da31c4a12147b281bd099a0f7c31b863d2a12242c709859308621eac6398d6d08f211bc35e8e291f160bb41528e0898e7022c15e80cf0e11264609e8d8a90ab0af41618e0690a30c5c0884767832e01d4039876710a2440c09e8f5a90a31d9c0cb885110aa01d40a1813d1e8d245629584c090ab1d9c0cb80751efe04dc8444851922a010c2258767045a065c22a807500ca075c06881b310a245dca9a86370c7a01f48c1953f0dd2122416588550fcd21460d980d100ea019409e8f9710a218dc31e8f991ee61224126807d0dd252543f38f9301163c624c5c31f1041260614980a2922b01d4116876722e6065c09e8f8891930df41db489d8aaa15fa44cc8330d35210615e92a88ecf10fc22a8485045a065c03a807300de019442081bd099a1d9c8bb91010c6e18f448591490b26034c126953918dd1d9e0cb822d087e1114269813d11921d9c7c7484180e23fb409e8f1c864318f48a4422d8642065c09e822c87cb01c403781b3037a3662116c06f045a0c847ba83ff032e134c22a807107ca13346be84450ece3c8a1f2c455045a0c847ba83ff032e134c1f284450ece210244bc0c527224e0418048878afa0862420c3e5090a01cc03880651ebe3c8c2358477037a3e7473e809107c62104a4d8fa50c7631bc7bc4841819602440398f5f018a019401487a3254a1ed495892a708ba206c16185eb05120a047b643e580de1214061807300e201940138d7d1b060f9423a846b08ee06f46c68d5d07c6221c6c9858f10821e8c3da845b09da13c46bf844f02de050c0d4488780de01cc6c180650c6e18f46ca8d8529364a9485b485180e601d47ad82bd05963dcc31c8f988f6309848e7444f8186009c930837d02dd08b60cb84550a5a0c8403a813d08d63e4c240822d1eea11d4259850909d210441ff84d310a2262c4c885d70d361ec4227485180ea13c4a8a8f34845b01bc03a813d1b1611dc73a80cb007a022c015801b083213ac34f869d29c201bc03a8d8b00e63d6c34f8f9704a201c478f814306963d1c4538887045a3c5a190cf7508aa01d423a832108d621447bf889d00de01d4713953522f614b4825850d09e22262428c32108ea01bc0cb8455112e361c037846b1c523dd448a8e2f268604dc31b863d1bca21446e6491587c601bc0388da300e637d424280650b1e21043d187b508b613c46dc889daa661af244bc455090a11dc235807300e20194222889723123fd48858efd012206f426680cb113a31bc8a8489d80e6442c0388ff508d64624032863b23260b2c655949a912f1114015801b064210641ff819709a64d0c2f3863d121a224c457889d0d3614647b1432180de065c22a807500e601c425c8d871efe3c6c7ab84451f0a18f444b8f6e832f065c190891508ea01d4037897392e6389c224917292e7110c21d8e24922b0c840cb807500de38ac8be8475087e45d2429c425223d206633e86988643065c038806f08ea149c295881910a60c840a4834d23f5214e03a806f1b1e3e5421f8f8c90333c840cb4321929e25cc4b14197903211540cb8321018a030c03a807300e224544c0863710a63e548b18d4f2012447c8dc80d3049a0af435e81bd091204d4850882124fa0c5c8cd83c3076e0dec1af83611f16450c82c8f0b011e05ec9404853930218dc48a843f22ce1d9c09a8c731bae1214039807100523f6488c912b20ee133479e82c110a63cb442490ae9baf034c21f807100ca00a412688971f7e40040d98f3d08ee3f3474780411f0d31ce21f807500e600a49d890831e7a3cb47a64c6f81a6093415e87e70f4a1ba4001807c930324540398071130211148b49129112e40424c0c91500ea01cc038806522c6402488f91a301a606f412682bd08d611dc8d98f0b292a00f44abc6e900f9245603a844d0886255c4bd89150a7e3e5c09a90a292af110c03a807300e2131c26d8fe71ec23f5a48ac07500e625ec7a4853f1eb604d483a4321832e01d440c845500e601c4190917d1fe6441c8a78897899a093444b432180ea1154039807108863fbc8818957098e225a0cbc45500ea01cc0378f7d0642389c6fa8e2b18c613142208e2f00e201bc4bd86bd029e139c0cb898523f6493c48a43219efa206422a807300de0c8409a8981098a4f2c4bd8f490a7e371a4c0c07500e201bca26432180ea01cc038806f00ca38747258dab1bfe12140de84cd0642396c21e858f049e390c23584771ca635d442080cf296d0c86429806f18de01cc6ff8c7300e236ac03a8e4b00ca172431b81351cba540c6eb898101aa)) (q (ReplayFast.packedGroup 6 0x934226807d201a1bac95884771d1a028c1448293110e3f2a729c143072538fe149809e999301d40388fcb21aa03649d2492f87260bb40cb83e7125e0f2403a807300e2050c9d880d319ea11247fe91151992465267ac0d300ea01cc0389009223e466c664c24d057a3e7a497c3e7007e01d403981432762034c9d6892f223e1d5437592b100ea47ec2009526925f034c01f807500e6112488a87550dd64ac48fd840102ee1af405081991e050f9e497863d07cd26961538d8e925f0f4420080c30d7a07941c180c5293921ce0dd8f3e8803030c29581e487cf01d47ba8d51089635121c9c2ed032e01d41f39089080242041c9807519ea11e444b439380ea00fc75b80cb07264d9403a8eb7019601cc83a803f257601f4128863d21450e4e03a8eb7019601c47de80d900e641d406280c3004e05dc810816d06a224bc84781bb05920c7c9d2927d0e3a09243c3906907260ee41808289053621cc83d492f804e030c0b68351018a01d41e3949120f64bdc439c07300ea41d40f782c301964e1c96c4401832e01d403883e71f7a0364039907505da030c0138755057a1ba43a98715274a423c200817710e63adc810949102da41ec1a8946090e7065c17683e700ea10040bb807320ea1d54378876b057a0934069801b265602b2200c07500e23ef406c807320ea1d5437486eb24ee4ac4069803f00ca03dc4399093080202846c28eb720f64bac834949f012211bc84f487380ea11dc0508eb690db11ec35e486980ea009c15e82c905864554a4891308f9b19f426787cd282d215e06280c306c20eda427c19701e601c403781468927030c013801b03263e6c05643e785da065c06280c300ea01cc038802700520f9c0d781ad036206cc7eb8fb11ff6402c427844f06c214140b690070d8a0e0c0c9900f04fe183c7f084930bf25394a3f89a4909f0f9c0d7807100ea06b47d8807100ea33241f4d5250d790f9e176819701a200fc0618075004e0f9c1f4886d10e61af4293852b0a4611d40b79021109e21a4497844b080238fc37c894f1e1a18f4778824d10ad38fe068803f00ea01c403292bb00fa1d54649900d0c7a3f9a649d29301b220e411186d8925f0314061807500e23c0c7fe9053129e036499e86f9232a4a4c9d24881929e4b843aa487381e601d403886750d6e3dd46648d45192206a406c81812a1a100c439486d80ea11dc23c86bd0cee19cc6a2844909d6353a1f4c2ed00ea065c0398d1b07d24cfc76b43e980e201d40398fd701b2346c068803f0302253ca8686f90df61294949930f0e7a209c88f81dd09d60d0c29786bd247a14ac43643e785da065c068803f018a030c03a807300e2019400d802907ce24bc1f4863d09263f5c76b90f90302253c85681db0df20ee41dd9293042a443c41c837b26c1124e31e807500e22204a9a824d049224647788fe70926534c144837f0bce4d649e1488181a200fc06280c300ea01c4032807d0dd21bac37887150e424ac43b5894f1d1a3bc441c8847057a0bdc18b8eff07720edc1b0835119250fa61f382ed032e034401f807500e60fa42258f0d2242253c440932e87d30f9c1768197007e01d4039807107d23f5c76b80d91b2b06044a78c8f8df21c3c07a43e987ce0bb40cb80d1007e01d4440807d0dd21bac39092b1129e323c781846b07d1323e03a8c8f06a20d94649d2df1d45323e06280c300ea009c014827f070605b48108856910301d4a9a824d049209442499165054e4382249c6bb0d7201d46c78d8d21890fa6068803f00ea01c4032807d0dd21bac38a87b92562253c7468c93191e3c347848ee301b2209c41c844d05863614950831d292a124c1f4934087cf0bb40cb80d1007e11dc23783e71b2a1bbc39e81db077238fc44086bb0d72227448c4e3f818a548248ccfa300ea24646ebc2492189365635d86b9018a01f4a9a889d1b2a4e44a904d959f4601d46ca492f85da065c068803f0e764aec03e8739256201d435c86bb125e4f0414495351b1a363c7d18d9592324c0c8624d8f80364d326c6c0c527220c02497c07500e63b5c3aa82511de218f478643e782ee006c056817901a200fc061807500e601c40328027054a0ab41bd816d20ae40c4821905320763ec41f0930301b2361437542ed80de01d40388da7032e389c176892f1ba606bc06c810d0e3a1dac38b806f00ea374c1f38d8d008a01346b884771c7d3636958806f00ea01c46d380d900e637ec032894f1ae211dc71f846f1b1a392470683e11b09363600d80ad051201cc03a806f1bf6363414f8de91c32091c15e80d505e5253e0c0894e9b1b006c6c4c2a301590f9e958806f00ea01c46d38dd301b201cc6fd8c6b01e60314032802902ee512429589771ae211dc2378e3f1c9201341f08d851c1a0f9c13f4d85811e07bc36a4977808a253e06680a0925f01d4037892f0286392a497c94f00de01d403884d301e6030c0138d851b1235c44978dbd02de062c0a4492f80de01d40798d851b1235c4635801b1b1a02b4435847912ee0554a05892e9b1b01bc03a80711b1235c426980f3029201bc03a8c6b25453626037807500e2369c06c8d891b7a06d49aa8d809b130114037807500e2369c06c80731bf60314061802702de49840bb80f70e161c3c38a86f9274a043471a80af035e0dac04f8dd31c1a0a24146949d1c31) (q (ReplayFast.packedGroup 6 0x209c1128223083a108436b43e9a4ee54ba1e7c181007e0364375927701e90f2e04581e907964c0c20e9464879707a4124808b01964c0c37487150f72527c086841f016e08c21e4c8e9084a23ea1c9c4a30cd50c860c081791d4d0536176814d099a23a20a6c2ed06420e4c0a68443032e028c079807100de0d0c0a481d70a921fa43ca83cb0686110c21f91670d7a01cc200847507920d1c88c9197063e24921e5c1d701860f3c4a481e50706233496b88ae8727265c98b8342864323c4176814d0886065c22280d900e6019434d88350fca0c848d5912908d611dc8df8f1108fe0f8c065810f0a92152c0de851b2a510c860cb814d05da10fc22180730c7a0c849d791191e5e1d5415e84870b261ba43d9862486430bb40a68443088a1a6c41a87e5032e03cc061807300ca11dc1c994310a7a0c8420e84cd0842449c787810f0a910e4e039807100de4d0c79688930a32503c0a44321832e05341768445007e110c06c80f300e201bc4bd869b029220d40eb87e50a92152c43485190a364d9c38b414d829a0bb426488e8845311bc6b7414d832e03cc038806f029a0522110c3c310ad053603780731bfe028c0a683c91c720c7c1a388d0829b01bc17680c3032e0794200814d1aea022c022817703ae31c40398dff01b203140328029044239648fe84ed0d7a06341c1837d1b8209fc0da90e71c221c9438d81ef2526006420e810c8443065c02280d905da1334434897b12821c5c9589277014203dc06785190782152c3f28792829b01bc638929e816b19843348344814702d40a680a30e3a1f6c176806f1eca01cc6fa80750c6e54244858199890e4c6a051c2ed00de01d40a680b51eca213c31b890b090e18f470980731bea54240388da3032e03649d28e231c4a013463180c300ca06646b6808b0146033c23686bd078a542c0f287e702ee4e2a0ccc4790d7a06641e291fa81470bb403780b51c5211fc0488197029a389402683df1eca01c46d180d900e637d463180650136028c23e86bb2a1218f41f48e131b72033c0da92e6829b065c0378071016a368c06c80731bea318c176806508ee35b4022846b08ea38a423f83e3021e37340518717274a053471181b51b7231cc35e40a3811601cc0378df5018a019401487b525621b546c2845d03d238242f58de505020a2414d80a3019e384a0a6c0b500de01940cb80731bea01c46d18c6308ee35b4176846b1c5211fc1f1810f1b9a03649d2810d1c4613242668e2b1c5a24ac8fe84eb09324f34639923c821f011404580d9035e253c06686f90dea4a4c36c87e70452042a05ac2ed00ea111405a80cb021e45dc23b8efc821f02d406980cb05da10fc31e914908ee3baa05ac197016a0bb421f807500e6043c8bb91010eaa0c82087c197007e02d403e810f0c7a54ac486410f9eea0bb4222810f08d64622087c2ed088a02d40cb807322161d548a8930321a201c47fa80d9007e01f4032809108fe0f8c0878717274a45c40a6908b107206bc6498225254d053606280c30796079420091e90601043e0388ff500e6442c06280650daa36141118221227e1b7c14d81af03760c0484583cb22e102d61768445032e00fc062807500e601c403280290dd21bac3cb92b1016a45dc8858ff501b211ac23b91891dfa11fc1f1845d014636142f58289050244fa05ac393109e1bac95886e90f66065c01f82ed018a01cc038802908ee02d47e98e890c6e11ac31e8ff701463fc47f184870b260b0431085f9051217ac1408fdc816b3dd437592770dd21c540cb803f05da01cc03880d9029a18dc23584750c7a1af4443810d021e02d405c81b511564134639916e91571ba43cb87a10dd601cc03283e308b610c436a84ed0456545481b4887832e0364176803f088603140618027003600a4266892b09d61294259841101ee05dc8fd837906fe05b413f821d279a183c48691fd115646448c385f922790536037819701e601c40a64869837a0f9e266810c87270bb421f807322021bc43b586e90f661ee4062807500de00a431b863d1216452424385930582093417992a10c420a24a47913685db065c061807500e60bb401f839307ce34cc881886922ee18dca9a863d2306452c16080d30eaa1bac37892b10ed60bdc1dc81e5080205dc35e80a103323be2434c2ed032e01d41f38073220634cc1c9803f0186009c434918104a211d423b8ef9019601f437592b1014205dc0bf91fb20963b1c0b64869832e0f9c1768393007e01d406184770c6e3be4a9a863d2306032c03e914b05821bac37892b10ed60bdc1dc947087cf0e4c176819700ea0f9c4978e53110e458c226916500ea11dc77880cb00e643e443486eb260654ac8624869819601d40388fe700e643e401f802725620284051952b02ee05fc48c90c520920a3c4349131272a524418f9154910f394c4978393032e0bb423b888701b2030c03a80731192332467a844d22421d5437486eb0e2a4ac49d2919d079251c267ac0c300ea01cc88f8cf50eaa0f2437592b128e13326786844d1e15232644383e7119254ac48c48c988ea03640698f75007e01d406280c300fa1ba43758715256254ac85682bd274a332477f8ec907924e540f2831711921af2664c07500520284051817f13020a241468cc92062513c85c488781a600fc03a807300e2006c0148fd72012) (ReplayFast.packedGroup 6 0x4ac44a78d671ad635dc15e8485104d08ae114806f1ba2013421e806f18aa376c1e583c30c6e11bc6ee8487083e113c42b8505065d08a606c806f00ca08a41ef843d045602ec05c80b3090e1084155810d0e3a1e1c443889710d6376c31b8ddc912f01bc70f86371c4121ae039806f10d6380c449c6371c09221e0378e3b0c6e38f2435c0c300de009c1dd831f277e076c1a88177030205e40b6846f1ac108a606c807300de01946fc8dd11c2e38cc15e81af01aa0eec15581db030208a2200c2ed029a06641e482210146050c0cb80d900e601bc032840110d611fc1f1822b1bf2374470b8e33057a06bc06a932484570364039806f00ca01341158dc71b96373c15e81bb274a0c7c36f871729261b546c281e91b924bac6e2422b809a0364039806f00ca06bc1158e151be64e9418f82c90e2e1b7c36a8d85019a07a47038d6b25d6378a115c1af087a013406c80f3018601cc037806501aa08ac7018df70d3e0eec15f8827055613340ed8e01030213ac29e8d6708f250ba115c0d5035e036403282bd254e1b7c64986d904561dd4453486b80e601bc0328dd51bfa390470d8e37035e10f406a82bd063e395436f84870c6e395a200c2ed029a06641e482210146050c0cb80d9018a01cc0378065005210046ea8dfd1c82386c0d783df009a035415e82630e464ac436a8d8503d2383c6f5886b289e09fc6df835102f251da435c28905464f046b9484f86be4842200c0a305da05340cc83c90442050c0cb80d9018a030c037806508fe0f8c20086b90d760f0c427849310d6013444383b7062e2274449871710724a0c6d9489380e601bc03287b50daa11742f58893112e07bc0f58dde912f01cc0378df103d23782449c0c500520a9414048878d72006c1bd904090d711fc06c80c300e601bc6fc8dd11c2e36ec0d780d5057a05e400593cf09da14f4722484f8d7611f2413c1af01aa1e92385c2150b09100617680a3029a06640a1819700de100423e86b70a56148c29395152a1e1c2c1a184cd10d51c2e275814c883f01bca87807300ca371c6e58ddb1b66524c15e869f036a0c1a200c4790d7a0fa633b83cf8ce613aa1e4c3cf07920244037847908de31b21e7c3c90122022c0378c491ae60f2e23686bc87930234045808f018a030c037802700520f246b08d6906ca09fc1c1816c87930234048806f092611bc6df432f865e1b1a131c71704c64b9a183c0d90fce1c2ca9742ab8e761cdc94987e704c71084086422184420bb2112c181019a4dba111d2050861088631e863b00e601d42e083c883330534051814305da065c21f84450442066423b909b044618f483f422380e611dc8398cf300ca034c3aa82bd0dd218dc23c846f0d7a427484a849327aa06d480f419984420bb4222843f032e00fc0a680a3028601cc0cc907920e63aaca9580cb20be18f48378253202d066611082ed088a10fc0cb803f029a028c0a180d90332088c31e909a844711140a180651eea11d431e8ebd01960f2c83586bd054e36320ccc221029a028c0a182ed032e066411180cb01a63aba111c46b0286088c222803f01b201947579085079654ac8314223888a00fc06c8755049a0af437486f10ed60bcc1118ebd1d7254ac04883e3293e3aa2111c28901b21d543748715274a1bac9588445007e0194013802907960284146817702fe088ca9590252122513c83e4223a0ce4184a48901483330884176843f032e0534051814301b241fc3aa82bd0dd21c543d98869274a426484686c503324272110c2ed088a10fc0cb803f01b2019406881af044211d423c846d07d208941838eef22b6060423f9528844303441768445087e065c01f814d01460314032802904c60894110847708de088c31e863b1a9646a48d886bd08fe0f8c2c982cb20a20aac2f585f905024502111c46f08ee06bc0cb80d905da01948af8d2b22b618dc35e809108fe458424982cb208e1f9c0bc935e8443019411280d1088a10fc01f80d904420c1c77782230796430a183c1af01a2036431e863b1e0e46c40c084872a510886032822501a2111401f8f7504421c5c2d592b10dde253c98183070c7a1af46c682a71d990c1e77b952b1d8508862358f7500ca089422280d9018621a441c8827274a0d0c18b841d084213ac08784b3060e14f428786bd079e088477643cf8c7a4e4442b8f00860f3c4c31e8ef484c70bb4222843f032e053405181af01a200fc26980d900e601941e783e908d615242008edb224606044a7950d08fe0f8c37c86f50df64a4c36c87210f2e1f9c39e886910720c1c22e845b03ba098c2899512880311ac7ba81af01a200fc06c80730d3e18dc31e86bd109e1004768952d2a191006039854901a200fc20f8400909f121c23f91248a93022c0488ed8883f0314039802b003600a415f82c10576444c76e90f12a1a0d7c252828728421062200c0d1007e01cc03292e7254e4ac495d894f2a5601f41298ebe87d301cc032911b1daa18dc31e808b129e447487b86f5090e0b043f343cf835e034401f80d900e6019423b846f2236346488b869f0c6e225c35e809108fe447487b8493058240e4973817907d108960d780d101b21d5412682bd0dd24aec38a87b9104e109421093d88447060404580d1007e019400d8029079e01f4111871725624ccc04f4223835e034401f80d91072))))) (q (q (q (ReplayFast.packedGroup 6 0x324e127920a919b199c46648778cfa21da42bc09310ad31ce06d8d8098db46ac8d14c57837240fa4d4c6151d3524de2918936934b121ca4c499785a652324cac0dd25e5260602293c084cf0b14133484781aa211a422c47f1089210e1638842907700f441d492f8a4224ba464c1fb119108a60e68228929f01144a745738c2a15ca4bdc519288925de0e381e4907301a441c481b8196206a4b7c379241d21760e6885c909f0b64427496b839a4ea2302c6052441258e16b91de9293164c369494585b603224a0c66306dd24be0b18810925707c411e492586160cf248cd3e109e924361d190c09217173c1048619288d23a6168824291a300cc00f821a8dff1bfc0008011276523361b8837706f64882464c327048122be1e881e4915707c412048a18cce170a44ec03f274d225e1ef842c91274dd40a8471985161c62369d5070da5221e0f7902a9103017c083487789b21234268432186423aec811486b8d2215542de43e5807a0f9242ec0ef2165215e0379334908307a4164822e904f07cc10c48118932142a37bc1cd28811b5e28b9254892719ac98384558ac200e2227c37906e9107e2d38438880307e490d43e581964cea1aec35d049a375a1e4d39d076d0f0e4d789c304122762183c1f104890bb6168823e845b023406e81b50dad066633d854f1e2a1a5a0cbc14d12d613744b1414d89c613644bd40a38b2644e2032c07300e2065c17680a3029a01940cc8443007e10fc2228fd92002404423b863d1d1e3fa4065824d0c6e404c2c9952b1f9a26049699178833301c403780731b5636742208daf1e921314116406580e201bc0a680a305da0664032830702863662183c43f079201c40a184751f7501960cc814d05da065c183803f087e11141e183e50d7a0f0c038807300ca148ca8a847508da3f548018e8b1f5e3ffc31e808b08fe21047f243e588f20f2621f83c30d790c1e0cb814d00e201bc1838d5f0302011404580731b3a31340cc82ed018a0194014894f0dea1c843cb83c908ea148c2368da52a2a36a41ef843d1b2e11fc22e8daf01b606b495481570bd618f442a8351050d0f260378071189a1af2197c52b03510c1e0a6819900de01c4626933e8333053405182ed032e01cc038806f00ca050c0cc83ff087e013421e8d9d1b320c1c6d7863d0c6e36846d880d5057a121c2c9832f092611bc6cb8da9035a2282197c06f00e201cc6ce863d1b420af46cc80d5060e1aec0328d5f08fa0604954832f1b2e0f9422785051b590666051814300e201bc0a682ed032e03140398065005206646ce8d99060e369423b846b1abe36a4022818108fe0f8c4a786f50e421e5c22d845d09da17ac2278d9701b606b4954815705860d441438d9e8333111401f807100e6050c1e4847708023ed47e08e830c7a54ac0658fb71f66094c14982bd033110060388477088a00fc03a807301a210047488fdb129e1be495d93030eaa3f3c4d28fea880301c423b80730c7a54ac31b8401083e09241298fd0883f034401f807300e201f437486eb0f724ac44a78e87235a3a4a200c03f00e601c47428fc311023f1a1e4c071028603140398fbb1faa400c068863d0c6e3f94802824d057a1d542c986e90de21ee43b592a122f2211c7ef8fc9109e3fe21e1c0711eea331a197c06f00e201cc6ce80650c7a368415e92e7256238fc04f8d9b0512363a183c0c500e201bc014808f011602346cf8d5f1b2e0a941b2827e8557149c26042638a2a123c256422b808a26a2110c1e91ef5066637b8980829b05340cb80a305da066411082ab02860cbc015801b083213a4183801b0056106425280d900e601bc022822b08aa371a115c0450136036403780650456375423f83e3079210046e5949304c606f40da81bb1bb236cc6e783c30d8a204498d8ddc880301d4039806f0c7a18ec6ed85c110b90f2615e82cb1b9618ec6ee432f865e050c269807500e601bc0328411079218f431d85c1080208ac62b8c531baa376c6ee847f07c6163c165896f132a414428c85ed083b51cc2a5440180e601d42e0806f1c0638142c588fa8793011406c807300de0f246ca8dc68793026c03780650456372c6ea9493057a11fc1f18263037a546a1e1c06f00ca009c9588d85014237240bb949084c7019411580450136022c06c806f004e1b7c131831f256236146e780a11b9205dca48950e8457011404580d9035e0334115894e865f050c183c0d9018601cc037806508ee35cc6b18d67012211fc1f181af060e35ac06a82bd104e098c26687b51aee16d422d430787c611fc23a806f00e611dc6b381431ac63dd40628075005218f49c88d790c761af42c78d7b0b8226541659051128a07642f585f910ee35a41be8286855711ac110422b8df24ac49498263021a02ec20e810e845314140b74221833205340518143032e0364176807300de019411083c9080208a411581af08de0aac6fc8e171ade0af406a818112ee4ac413142ab88de06bc06c806f00ca0f7c026843d055614b41a18307017602cc24382632562253c6bc86371af50c1e23781af01b201cc0378065065e359c6b58c49057a03541e586df060e0f0c18b88572a1d0cbe0d7807300de01940c080cd021e0c1c7018df30582224a155c04d07be01cc0378065055613342108d77021e3802155c1af01b201cc037810d0e2e) (ReplayFast.packedGroup 6 0x3afe18594589d7b176451e450796b6141c5b04ebb81324cd2087c46d021d25064a086ca9d7318544074eaf8c362392087ceaf06f6043c75c81cb1d753ae61bd8eb906dd3abe1bd810f1d5e3aee1ba8eb98cba502a757c14d02de00d4234414d8a46053433a940a91f7503447d8211055d320e00d802919053a9e35485510c2a358e901856e91f7503401c80a9056505361bd852326ae026470d8ec11b3e0ebc0a680c891cb1aa42a886151e8505364728d63120a23ec33d814c9d47149c23584bb093612642344a858bba17445424e9b8a8a485434a4e8d87da3a32749c52708265052748c37f26ad3a3627484ba9b5b19b43378b5a9b4b149c33b91e901321264293850b1d1636b46eb8677240e118412f84571d82367c15086cb1b8e197c3478439284e3a343368e911b4a2c4c59e8b4f16022bb44ec84dd03b23a3a748cb1716a627745828b2715e207642738e8f871236fa746cb0713be2c645948b5516be2d0c57981d9084a0e248474e8b8a4e19dca05493f80ca24fa4afc06512bd396633e8d769c6f1f44a0d427389c6396434d410f821e09cc71b402b805611a2711c2e5078109ce0878273070614ac7114c1789ba305a744c61527bd3a1e0ef80c89c47367c70d8e229d0b190c34a4e838cea47aa72ec3fb08d13966295882d106a1f043f2941084e7043c1398e369caf1aa42a9867b103e389272ac7c70fe538de72a86cd05b238da72ac2db1c6d394e23483fb07da15fa71fc6cb0d1e2bc271ec20103e6160271cc347067938de143803708d138b60e480e702dd389641686969c4711a4015946e9c43178c2aa8cdb8d1216f2405c4dd09ce2f7a239cdcb09ae2cea139c10f013211a40158cdb04e650341d8880a84e70dec1398675079509ce139810f08d2008c10d84729c370ec46cf4473821e11a40158cdb06f60adc239809904de03241bd8e1b1272367a70dce1b0762075270dc37b039e367a66dc10f08d200d4011810706d605bc0e481c119b537ae1e092cf0d2d376630a8bd68fbf48d43ef4dc58046086a6d4c6570d79202e91786630d95043e405810e8963138c25848939126053a405cda90a46202a6d4c0991b5202ac1c1815f1b8a0a1c16c82db0d99371601481f3281a0ada6d4c52302c6202e8f6850a821f148c087850b0cb619843328dc51016148c22b825f1d821af436382a10c362cd45958b330aa61a046d486010b02201c2e487f91636373e21285949b2f179c2c0480b821e365c22b85230a16122c32d86610cca37144054da38806484a405d20704be3b0435e86cb0d8e0a841c3861b101616142c083ff0bce368c2568dcf1b022cea6e7d21309aa2c826d1c7c50f7e202494c86010ca2154c1aa8b029017097c3388da31b4a2c4c4ec8b3d16ae076426a85530c02202c3f2854a9b2f043c6e285231b2e142a062c0c50071365e33286610cb6122c5a08b530a46481c58b86bd0d961b1c15084d50c5a2d743408d970b0a16041ff85e7095a2c9c5b087c7106a495a6cbc9010ce2097c5ac854f1b2e0ed4a374d97960a36346cb8af10ef60c1440a4dc58a46142c32d940a9b8307646dfd40723a536c620a8d9984261612478c66d0ce22cda087c10f0a46026447893ab1bb236b46e78d990cea1af41bf8dc719b71b2c3438cda9b33115c12f8da291e3043c04c88f11b6535ee03492949aaf1aa4a1448df80ca237a4a6c0651299141e3378da4883b07640c1410f9b62141c2918461013237046d6846b021e355c32b865f0d7a0dfc15085851bae10726abcddd1bb2373c6d693ab1aae37646e793ab1b8a37ac6e38cdb89d647cc0a4441d9b1a2cc44e88b3516362c2c59b866f03b21854273841c821f370423580991b5a36c4291846104be043c32b865f0d7a0dfc150858519b636046c686790ce21dd43478d7b1b3207644ee89d91b7e277a66dcd8d0ce21a2c3448d7b1b9636640ec89dd139627644e989c913b6185466d4d999b1a152c20e87e10ef236626e5c4e109aa2c726bdcd8f1af5043e6ee8dd91b9e02646d693ab021e355e33a86bd06fe0a846e385850b0e199c2f38d56821f37746ec8dcf013236b49d585071b8a371c6f58d81021e1ae4a528287018a00e40768d57868a372a087cddd0d7a48042758d49195e32546a78d1d1aae333467b806d07be12140874e1189d605226f5c6730d7a52946f5829d050e1794707c2db0c7d371617f8dc49bd752941438567018a19ac07680389bbb07e416b82869b8b0dfc6e24dd98042007c14380c702d9372e2758dca9baf1a1c3654dcf81c2041a6e5c34f0295371e0e081e49b8b0adc0f9821a9b83148c1bd836b1b3d36fe30a93ea9b63148c6d84da3969e36346d18b529b6709bc0b480c89b630a9404c8dad1b3f367c35e4dad85b252440e58dab804e03226d4cb31166a36346d1c66f1b4536963548da38c2a1544a144da1a5921a6a6cfc6570d9536666cb86151602473c5764d97960a473c5784d9596b618545b04d8f962e18545894d8d8d5a1aa4582414d8ce2240448286a9029a4faa6c2c34f1a6d360627084e3165135ee3388b1715ea2c3458a8ae10d52336e182848d19b535de26e93ea9ae7076420e4d6391ea18544804d61890641426afc2bf207934ae0e8811c8333172c0cc422b819a08aa460d4df11813466a7190ea872f0b141cb4cf583764cc2664c2c92735)) (q (ReplayFast.packedGroup 6 0x2fc249fc52702021302497c23b0b8d241633693f491cb239430d8f5a91f707646f548f58cce0dba398c4d30d35060e01586770a423b1c0c143fba3b61a520c1c3fb030600ac24c85210a16054c76e892f0132115c23084110982141c07989051632277c5af88fb0aa62a845668b550c2e1074398880911e92466347866a87f7060c01583fb0932148420884bb09a6141c49786b308ae246428d89cf13b6154c7b0491996a224642a9882d100a23d21fdc18300561aa41fd8d9501321264290850b02d23d24317893f019123ee0b4837b1b6623ea6cac02b0822141c24c8521098203cc25d84d3125e142c3368153104620fc4178733123210744e7925713b524665a8925716410fee1fd81828ae7500c36543fb8c2e00ac20885070932148425d84d307f62a7454885530cf6495c2e888331e921fec30d8595084a2a52283c5550bc215fa1fdc02b09321484285846102d23b7404c837b1b4a237c47d418380561264290850b125e24641fd815308ae2a8456689df16b62c646ca8dad0d522d54411883f0a0e07643f7873303060614079828f09820ffc2b943fb9d5e0fea7c4c55312993abe0158521125e3abc4ec89cf0aa23d867608f4913b6186c33d894d13a53abe015851b1d5e2d3a47ac8f50bf53c2626f8b3a9d5f15442908b211d823d245a88cdb8c3619ec4a68b3a9837082451b43fb923200ac4978d8f07f6276460d8ec113b5306e3548f0d1daa27221fdc9191b1e00ac290845707f62c4c3368c1a87f719b4290845707f6306c5a743fb8cda1aa441f8733104620bc24c85210a16054c76e86770132115c20e80f3097a1304269841323a60fec60dc8e511eb186c7a443fb91ea2c8c576925706160fec5ab4acd96aa146c4ef49199d1600aa1fdc691092505362908499021f018c02f84c0805700ac59a814d021e3dbc01589190ce647944e8814d165a145c598866f241a115c23483fb159a3abc66d4acd8056246433991e5029a2cb44e8851716621854337869308ae3c247ad4acb9596144c5664a019836144c28b8a009837306c28d89fe9e370c2c1bb4e1b8c2a521474b491980562cdc0a68b2d08ae2cbc7608b331232386c59849199dae20b43e884f5165500ae0a68e1b029a00ac04c8f61029a3b0476a8919021e3e2478d4f938c32203a7c2c66306ed3c6e5a58b59153e2d845ae8af10d561864786438f88060e3c74b49a9880626a41c7c38f0fe524660a689191c37043c7b74919829a043c48c867323ca1a1c363861b1b3e1a4c760867108ae3c6a6cfc51d1f09043e0a6802b01320dec0878d9f1c360ebc0644919829a24647bc867108ae3abc0a68f5b805602647ad86cc92333b0422b8b4f16b62d1c5ab84e30cf6246459e4f8da4063a5a7c5cb5d0ba628f27c4c5150a3230ca7c3c4e1080612b27c2c5150a32282a7bfc23d0b85043e288852b021d3df603184189ef7185c41f4f798a2a14645a24f7589c62e527b9c6570cb216f27b7c70b08d13d8e73a8f19899a39ea784c61b1e111ffe3ff87a8929b10942e884df1e3105360a6852311663d243178099129a0322459c1690762142c27fc6610d9505362918f490c5e186c0a6809909fe22cc76a8ec1164e2d044808af116ba135c34284251ec62d8492b85d110661fec2cd8f6d844e28f278ccf6d0d3122ce35485230ce23d2430d8eff1daa3b0422b88b31386276c4e489cf13a6185c2a98683091a109426b85fb100e1f2c3fc881509a2167618e859c916714742918ec11e9218bc30d8ed50132115c45986170d5219c44118825105e1f0c40485fb0a9a154c59f8b2515de484c78c83ff286a2d7a459ced51d8222cc54e8a8b15222a542a984251ede3d8c5504f6f8d063c642e88f6d90661fec2ca44ff8a463bfc0a684ff13ba148c7a4861b1dfe3b0422b89d91386276c6c785510bf6201c3f7890b135d13fe0a684fe9ecb153c33d92c49ec73d646eb4f498d9a1b1c33086572806142a27fced51d82026427f8b5912022bc45ae8f491ec3375c7adc3af1eb30ec40644f498a9e1a0c54f861916c2172c8ee8f3d841228f227fc51d0ce23b0422b84ff0d261a1c363861b1e37363c784c8e51e11363e30a8617153513fe27f8ed51d82115c354851d0ce23c6c58c8b111626363c58a84e3101e20b477a4f1b8a3a3cf433886a90a3a185c41187ef101e20b43c68f491e363d365948b5b0b9a2d7a78dc671101e20b478d84e327d6474c33d8aee9e9314747a48b5516b62d7c28381d9288e0a2c1e04f498d2e1a6c33d8f4389c62d4279ec6a915422a6c54e8a8b0c2a3c32797c5870b021054a0c4c17982e307a796c34b28853c8e33894369e431a2c7894f1fa44a4fa278ec66906ed3c6e5908aeb1e3313948e94f178bae26a278ac5e51e270d2c3514f0f8d0e1b1a786c6830cde172c96544ff86f213fa784c6a916ae2d6c2a988250d0e2024363861b0bf53b5e33d8ed69e0f0fe48174f0189b2138c614470b806e008c3854eff86fa058c2858c838cb61af21ccc37906160e641b8470b87f60fb4385414d86f605342888d9f1c36502c32d86570cea142c363836b1d7611bc6414ef983b24c2a77ac5cb1d3d3bc626c8b3a9ddf0e1c3664eed870e0ef2771c5550bc2160276ec4a102d6142a27fc39f1b3e1b2c27f8ed98cc625ba76bc5cb0d2d3b561d68ec38d1e1b2a66dc5e519b5) (q (ReplayFast.packedGroup 6 0x42d21f6c09907d93b9e0e983709d973b2c8998ef3051e431a765cecb05160a4c7734ecb9d960a3485d509d8a32152a84cc0c1060142561678282a1230b3c16a860ca11f155c771862729161832846c2cf04fd42261308354a10b433c77d8293229d420e031857e90b7178442d507f818e0c02142c1f30509400633381f5200141f601993d087db0fb401c507b81b2043283bc2ff056d41ce16c8286a0c7418c5504195832a1af244ec24d113920868528e5b22d240444109128a0df1334a4b4e4b887a392a0afc15f0a1541a65348a6f09c22a0a833c69120a219aa821c03f00fd35862fc8d60911f410c6f2888f2155418e583826116c1414618690629caf19b472b5043a0a2410a831c30f007141868ab8e3b049a444282fc2df047d31be0358c6ea0af441c86782491c55414612982471be941367179151049a442a825cdcb1656136c58d50498ba228ba0efc1a9034e077c93050478232052219ec66906792eee5dd84e509c62f02821d0f3111e384a820c315260d1bfe03686fea07f038c072866aa07b03ac1a2502fa05e43cc1288e12a07714ac23e50398a4a1422818c34b0679310e5418227188540be12782591be91b061138ade873b1b04335439b87360e72801c4031f193fd612f8ff49fff058c28743e585260f927fac4570bfd3fb62a885fa9fbf35dc3ba4fb1891e12345e64f059e0a436a7accff5107905761be83b102ba0dc272ccfed0d3e400a61bc3af0c5e1b22617c3af1f620dba612c5530bf9157e3368e5888ab157c22a4c1f881613020d1cf6103452b7630a90308ebf13747ff46cf8ebe1e3227bc6190c2a2b720d1c1a31f3213dc56b86cf183e310430b86a90cda40e461785151fd230a227bc1a31f322a6c3678f9903462cc41be903916b230dc27185190cda185c7ac83ad0d1e3a342b9815304be3fa49f586430c8a13dc6124f598cda146430b84e329022bb2367c1a31f3249145ad44f79ef620f43ea880309ee1b3c2fe4d778c5a3b0461ed37f0c7d2b3e3cb86f491331fc444c46cf8a5a186c36741a383462cbc567866f06fa2d4c59d86a90c2a30f474681631ef23fa261ec1a3165e2cec2468acf09b219f45a985510c2a1aa43378aeb23a652044168f791aee207a567d24516a9068e0d186190c2a2a7a0d1cacf034640e47ef8fcd20723f442718519205d068e567924506fa40e461e85190cde2a845a18b4d1b022d847bd852f0f8e1f5440e881712f6075c0a9852b034538de28c8e369aef0c0c7ac4acfa48a2cdc56790391fbe403c6bb5039a3ca19747ac4acf8c3218545674d778cde35da7acc1631eb140c634a91db297d40be33793eaa0571a242f286a292ff25fc51e50258a9e207a78ac6891e29408e28c8acaa02f040427484bca02715442fe4f8d8d523e32807c5190a262cb27ecc4e10806098a61bc6ab0d5230da56cc55315b13d6e41285512999165e11385969eb30df47ec8f5b06ea0dc401482d91eb13c1e7838468a01714a40b194da871f13841c75007a46a1faa802c3f708713a9e3378ea69cab39542ba50018afe018c10a4f7b8d523dea7ffc67d27c53ff630d852d1e1d3fee16d83909ff3186ca744ff7a4ee1e8a7fad23509ed0d0e29683429fe300cc01b84a29aef2cd45728b2b0d5235da7d9c39f1f65068e07981a29fdf14b42a14feb85be08f22c1c5550b053fa633e94009fbf0df47ef4fe78a5a3b027f2c153033d3f8e1ff85069fc3485c34c4817891e205a7efce8d02ba14f476a4fdd8c8a3c8a778c52b0046029c20a8fb697772eec5e54c1985d60ef25ddc4e717752f8e418814690172f8c6c0880b1831308610a8580982b3f1c1b74c078052080c13c80c897c72f8c7788c0697c7305461084df17c53f6604a802f1eb530b62898e36980f301c26b8c2c9833306426d8bea9faf137458e4fd589ba2ce271bd2dd0a5e38da7e8c6ab0d522d2a7e6c67f0cfa2b9a6d0c66d1b413f2e1b88373012e3f1a7e4c095012e0dca7e3c311062600e27e1c55b04053f06164913a9f670dcc1b880970cc63eca76cced91f453efe1cf83d4987b1aac3548c3c9f7720dc9fc4fb788d211f27dac2cf05013ece1cf922906e63ec616d86c8970f19f433f8b869f5f0dbc302866a9f470e7c3654f498a523d227cfc52f1c6e13d27cec66109661a827cdd2010b853e6633a91e49aef19fc6bb4f9583ee08527a4c4e91f293a3618583ad06e115ce18583ad06dd124e01c83110925133e26787cb0fa5060e02c80ac805715cc0c1802b0cee115c2938e8d1e922d2c5a98b591b5a3e64a058a9e9f33144c3558619107a48d427a8b409f2b04042614f49805615cc293867728163dba20ec51b0839257e26e84e717e915ce0c1802b09321484285895f02d20264064862f1e91060e0c1802b0ae63a36293846907f23a322b9c183005619dc24c85210a161a1c2b94eaf8d1630d6274925091cb0b4431f41838056149c33b940b11ca2d540c186a91542185c5a6851308ae3dbc6d6883d246a13d45a14a138d2215843354a11942230d428b8a129423144c28d8a1091cb19b40c186a9005619dc22b852723ca502c7b78db31b1e20f491a88e51d5d3d8633b91e4925f1994330892e9eb70dd41b882d905013abe5a38b4f1bd713d459e4db39b66275c28b8b449b67144c28d89d49b4b19dc2938ec69b2b19b49f54acd89ce) (ReplayFast.packedGroup 6 0x133427885390fb34dd43ec53e38132025c308535d9be217e470252ad82f607728b5c5c91e2539464618e07812e02544d647278e4e1dd26f0c097012a0dec1b949ad86f20dca393c5c91ca21c9ca7b89ad0132025c7048e290c5a17e471847278b9218b4060802f0e4e17026b4cd691bc20a4c7034e518d1a15749ae444f8b924fa4227868d0c5a39427c0c3531c69394604b8e0d0132392472885bd0bf215744d6444f8b921a24351834b0d1216240608097005e02542e4823d0b86199c7c0844f10f53e06060802f047a37ec00e93e3012e38341258f81255a45727c0c0971c1a07bc04a8dbd012635c406080bf051e45ac13383511f014fa69f593e90b9e173444853e98182007401793e91149268e4d185cf11614fd62e494f6a7d722a4060801d005e4fa611f8dfb04964f8e10d8de8a7c300dc01a8314a7bf14a49ecc38129b94f5e293841111454f4601a849f25d74f34975850893d32f2c28d89e8a79f0fec74b536b812e02649b54d99882e36629e5c55b0422509a9e0c51b101d4e9633a93a4a7670a7c37052e1a5c2206a9d7c50523f9330631e8cc099ff18f467f423383d2092411953ad8ce619dc40553a9a9f21baa9d3ca37169e082454c53a58552085a9cec18107854e6e33b8b2ea6474c8c8d95395a562253a9c5c1bb20f544ae3398b289f1b18547c649858cfe44aa0cbc6730cee03240cb8984a63b19d433b931ca70f139452e53758f6a116a8d6c04d23594dc6725853ca6df09841ad45978d06165a9b2c62926c94d9e2f39365a68218fa9b0d2c511d218fa893c1c703823b627dfc39f1bae48dc1bc8fbe86db0db44b58fae9f7f449c7df535f8d5a47ba923c6770706491a1fcc3f90a0211a237bd3cd0dee14229aec6310b794d662f28fdea6ab149c20884ba9dcf07347734f258a461422191c227064537be9aa8f251bdd4d569aa824d049243229aad0b104a643f29a9c06700d201b46d342f1a5ee094c1784fcfa0d642c47e78def1316435a1d0c3a107465024860534d8cee148435e53419e1e4dfc91b4f179e2e13941fd522da9e61234916509f84ee0dcc1b7866701da08a4308501b8aba427a74ed34120363a729a1c6272771251604b8944a683060474e516da2da163c87f533d859208d219ec661067925262438948a6770b6c14353338d06089c8b346e7a39e0e243735331a66243448a8824722154cc69988255049643ca998d0bf049e42aa80fd1230d953e9629384c29d6b163c2c98fa49d433a840bf81791d693a867508181203d3ca67948e749d633ac47344f4ba4023cee01191f29e6f39e479b817b1e953cd6799817b1e893ca67a3817b1e693ac6794817b1e753a7675881791d39406e0bf901aa65f08245ad474395da0824545405580aa3e5237ec7430df9244e48980c8a657093476d52f780824bda992c04100fd4c6e22190c4a62f0374086531581ba0562987d4a504fd4c2e0fc85a9047d4876a52921c85e34bfc178530388d61422980c5a30cd53eb60d88faca5ef094c03e52f3807a01fa1abc30506ad4bae0e6816c9d33023c0468e98a08300dc01a9040a5bb0aec17b52d983f20b5c11e52d3a7b610ac967c011002e475a964c46527994b1616f8242a55314bca1952a180c6087294ac23b0429207628d881ca51315742df43a183c20e841ec528186fe4c02936c3050a364f941c4872d25320d5a930c06307d93d6e3378f5aa4ab13c481b51818b2616348c0525183820254064524f87c2013c00c524980ce4c52910d25f0481486e04b8093056221fa90ac5af23e9483e01f80db02f203440ac90f700fd23264648439200a00dc1998240a41706f4263907aa3f712148f151df8e2e49dc07c51db80de4b028dec3f3241a51ac2ae8438a373025c16b80c8a36711fc1f184288507036c0d6815884030a0c13f82010c151c3601f870c878b0f1435e51b1837a4d4a8d6c3df087612ac20251ab8aae18328d1c6290c7d466e314860c90231484408519789d247e2040c0d3010146462ae93faa313462c8be858f220d461e1be8370a27b121c0f4913ca2f714a4a02517782aa4b728b9c51909c63f82191c305064545be2929356a2cf0c141c48322a2c318a4a104eed9dda43028afc2ff0c7d228e4518584a2b716e482f4397836e0e5a80bc0ab20753fb630a8fec9fff14947ff50138a52405a6cfc615202528066cf8a009d2f185474b485783a6215a4c0c0cd1301455e290943ea2ab0b34944514b80d6547a36fc0690dbd45260d69248817b01a405e5143811a4a02655c069195544f62c9928b014544e60d7907aa26f0234a4b513380aa1e2a7c9c66f1f250be617c80c8a2631a1c36382e11bad18d634686350d9130f6760862d0eea178461e512ba80e1a5a893c3d3224b0b549e25123874e0e940644fbf86f23efa2a2c1d90a36151288ec05d00c2067a88bc60d12c6171a889c093013211f2725c0950132143a721cc6d1c86392c72d510f8cc2198c078440f8ab2103c2bf4d5f819e357a062c0c1018943de39186eaa1e31a442e150eb8ab608442c04e3d9c7a0a1a873c30f24c1438e0e2819ea1b7438c72d8249225143565978263168942ee15a82b705f60a1a85bc261052d42d624c850f032213027f2c1d71fc93e7e2898f9ea167103c24d84c0a15b1044283509f8c4e1832779c095012e0dd24c1d12d1306)))) (q (q (ReplayFast.packedGroup 6 0xeac1668d429acf0bfc1448d8300ee019c224844b1ab235fc18b8dc9026204f40a18d67196633e406c8839278616ac64b829f055234a4687846f011e07ac9278d549b93360c2258d3a9b2712244244d838cb2195c32e86b905fe360c63b8d7f0c764a6c4188f4b0b7a0ad46a894b3087635640a2812f0681360e33982ff087a360c1a78d331e96318a6c1c447087a196432b865d0d72360c6358d4f0c76051494d8831025e16f41a094b30569360e01280751fbe10da6bfc673069e34ea6bcc037004652ea6b5c3e9199935a622686730cee0a246b58d691aca13ac6a44d6b8e2e4ac440d4d6987d232526b3cc4d089633426b2c05d2639188e16386229a331a24313928898d31e946558c65802a10a262fcc5f21a2442c1248e2e98bf317c128824b1bc9317e85582571be9316e47492d92035314e90481cb06dd313e6278c531ad6093c6b34c5384a209647684c4f9dee4cac6bc4c21a05e41324d5c1cd09fa05c24d3cd1929ce376a4bed001042d25b60a28916922748ac4898d93049a3d7a4aec0ed02d9244e489824f1b05245e6f7896d122e25746f7896d122e378a4b6cdef04aa095c1258df292bb093c6ef4959921628ba49ed0910c5618fa0abc0dd0df21bd437d92930e421cf4941930d02ad22a620c803725410d0ea5a862926ca0d0c78748a5803a00bc49e40258b9222944ac8025126a22a2012c0250bba256445285c9126a25724acc0250ba6174444849358aaa18b434689350b79231e04b86150c32232c80d88c6914b009445285d90bae2242452c025114a17744ac496792ce1364271897c92cf259c26e896c895f123426c84ae931b026404b809506e60ddc35d86690a1d21e60498095033e21e44d38f2b118d25a68e99233239d0c861908f3692ab144c4aa49619296264c289898c9297149c2089112928f024c04b9376927b0854771493b8a5a36da49ac4330a0d00960128031240124a6018802d0945249e1308f5a9243146488983ff1241248e16286de9227094412c8f54918b024c016801d012a041c09a81a4914308f42df48958132025c89748718cc6199c2de43978a363be2012c397004a2422435c8951e4d2166754901502fe3ce2012c0250d1645aa012d3f5004a21c44358859012602542e48f7702862244222886490d721ac438c5c9027a3dda435c093012a17240cf81431eed00969fa88710b9209447bb886b0049218605f94df0a79009606080bf076e00944898093012a04f40a1819f10c22314798935b06a62362435c5c91eee09449fa8025017e030448988710126025c04a813d0286067c4919209114221ac4a54923818200740178301042a245a438c5c929fa21c248bc25104b2095c85448ff88fe25a2462c093012e025481a8ecf02f605fc83681351ea517d606594bc872f17d42e48f21072d22fe04b80950616482243fc63b22190e5e4588397135617544b0486ba6b63ac40bc817f1d550e5e1cb85f50b9218b443545f5872e17242fa887f005e4b346fe48bb818202fc1db877490ff268c4848687012602542e486a10d4604f40a1819f2a22252a438ce51073e230a2fac9a30be921968108f288beb17d443888bb10ca024c04b8df090cb0074017821510ca231c43f85d5117d22ee06080bf11860eda438c397018200bc2e4823d1bf9219604980970f0735a43c18d65051635aa3c1c28d051e378a2fac909072e249c49e80c1005e17242fa8e01048a251c6eb8865125238142c787831bed219605f8097012a0ddc1b986690d764dc22fac397124e030401785c91afe1a1c2fa85551efd17d66eb852d0b92535c7bb84d3246e24f49b580c1003a00bc04a824511fe17d44388923117621946f088cd184122ee9b58093012e231449d89170a861f947bd93131175248e634858f18b523169b58de1034521c604b809510e24de449a45f5a6d6248c269817712ee314c48186170bea076449a8de1118917d604c80971baa17d46e449238d52313c62f8c65063e248a629c8f31ae607646294d738a3635ca700c0c11c0135fe1cb89271afd381604b80951c1a3e046de4e018aaa1a242e1892b1eb935fe06080bf004a024c04a85c90d0e3ddca7b891329b2050c09e819f12963ab4759950f06a635fa4a5c85910f2175443349278b92267c49e8927129524f604980971c0e02741bf82b2924f22c449386750b920ee4702893d07123802702c025017e03044898097012a0ddc6f0834f0cd2198c02a93309c030ee401280bf0182244c2e48e0113560d3c8b64e01804a02fc06089131bfb155434685c29be30dec1594db5818202fc04e83b69143198c4504d9d9cce15ac7394397872e268e00e91f2933f3ddc0a294f68e4f025c04a844f875a3c6a1cbc99f0e4e113c47f839713451e0e04b80951be20d4c6da43978b16163c18b80c10126007404b802f012a1724a7b823f0436377c6f88db51ace38140f5828f1b3a37dc1cb878304cd367619686c51b3a4fa4700499f8e4e113c060802f048a026404b93eb133e37f49ae8e050b164e3c4d353eba7d6267e2c7899f0b1e25742ed88a8a7d700b405f80c1005e09149f5811d1b394fae060802f048a02646fe847f0126359c04a8db5012e37c403680bf011203740da93e91c021b146fb82c506a614f4276815b0e361c14067863b1be54fa604a8db5036a02646fe83e308fe) (q (ReplayFast.packedGroup 6 0x2ac4578dc7038a33941338d3e8beb18f44508c108453354c041419799ba32fc67680d125f9006e6a986b90da2081415a81150cee0bec17f82890452006c0cb810700c217d441d4a8989121f9a41dc675191a18f4a588c96832f010435b86b90ce605dc0d2883b190a18f431d80d1192e01fc12b86e90e2a065c64581b119120d3c09e8123062e32546408d210221065e64c8c97012e196432b81cb06d620a41e485bd19224cb42c588a68037025c09b8135023e2a240e2801b02ee20ec64a8d21032d006e33b8107003624e2544c6570cba0cfc96c8cc3191234bc68a80cb063e3f02114cd530d721b4410282b500ce045432b82ff05122a2463e863b019620ec9798cb502ee1ba41148c9f12ee1b1a114c177011605ec64e9491195206c416687e727aa1224656822919612a266a986b90da2081415a867305fe0a2431e8c11069e0c5c5448cdf0232334c67c8c972786334266fc63b0c7a354c35c86d1040a0ad404b86590cae0bec41485bd1a8e196432b85bd19762c946ad8d510b26347a544c2ff0ce60d3c31d863d012e196432b86b905f6050c54488290b7a351c65d8c87a75a3562544c63b0c7a196432b865d0d7207040e2922f151237746a38d550c1530466698d3a8da3354c3688c871822337c31d86590c7a325c33a94c90cae0bec67188290b7a52ac65d4ce38cae07143644cdf851217d2643c6d10512321c0658d532979335e02c810699a719d48958b230bb228ba368ccdf05520a7c67e8c110cb20bec1728cff0c761b44450860d1a220b1c66b8d07090e334a66bc2a9053e33f404986b70cba1ae432d8cd699bf0aa414f8cfd0126304435b86590cba1ae432d82fb05ca02c40598cff0c7622843068d1108ee334c66bc075105211bc9e289970382314c68485091a1a340c9828cd699a7341431d8d111a1e341c1ef94550b164c643d44c1185f60bfc60880d1019633a49688c84994301840834c118da218f431d86590cae30442c485bd0d6e19d49009337006e008c10d8d0519420a7c23e4ca19a221ae415a8cfd058e11bc68483e11ac1304631e88a10c7619d433982fb194252ac11f8d0f1a2200dc21c8d070b163042650c6d10c7a228431d82fb05fe3284968829b1af210e465d8d4b1afe356c68f8d291aa20c5c1ef84871086164c9454cbb8cea19cc68d8c11982229942ec8c089943343c6888cfb0b1a09445324c678cea1ae4a0692910126532a368c63d11420a2423b8d4d053652f464341158cea19cc17f82e501ae2344633811501be0384368834f026a0c5c6508cbb19ae33a40da928301a216ac3778cff1142343c97994af190e11dc6824ca1806a007c33a86770832319c02082ff0ce61b441a78317022a04d407080df0cea23446508cdf19a6095c31e8d4a9943034431e8ca099bf0bfc33986d1069e0c5c08a80e101be319c66f8ce299cf0b946604cdf8cea52c466f4ce385fe19cc368834f062e045409e80e101be319c6728d53199a4be49924cdf88924c9437487150c7a33449418ce699a7338c97e8cc6994319d46748cf9296233ca368c027005a503408a80df1986038466f867511a234046338027005a00cc35b865b05f632840e989971a72142c67780d119a634c46b286d10dd207a438a8d1525060c5c9664cd3806a007c7b846d198ce009c01682fb0066045406f867511a234040708cdf1942265c67780d119860234020806701ae00d46b286e90dde1c543688cd310d20f840bd8d331a6a322421c920d053e406a6b2cd532649334e0da85ab0e361cf4086939702b1328666186570cba0cfc697823d1a2a09240f48cc8822b319c03b867511a2035c32e86730cb60bfc6b281ab022a03c40e08147069e0c5c6698ca1197633a401f810b1ad303446b3c5ab0c7a1bbc450807e99a70bec0198d650cba196c08a80f10396195c17f867318ce01dc0e08147069e0d1411f8589062e073406b80410c7a18ec4508cd30dd24c9404180d104ae33e2669c1ab0e2a1ecc0858cd3198a45546674d65804e00b4a064d538c7a228205bc317016e02bc0dd913b1a7e0cac68e4d3d8ce63612633c01f23e6319a690c6730cee348426a84dd166d34863398d3d2735346e68d858d0b1e354a68dcd210b16346a633c01f0c7a228463b867511a2316401a86770832319c2b58b229aab4cdc2de4c638ce60d3c6314d3d89b22d52544c6570cba2a1e08c834491430bfc6b388a1150e196432b865d0d7218ec2de8a891a96351422084451a92319c0a28831025e351c1a04a899142498c339867709d634f45444d4d8cea1ae433b82b51af23df26a3d4b329560ad269ec6730cee202c6a7844518e12a2663b8d5108863562543c673069e35fc6998d31088a498c63148a19ace196432b867305f60bfc31d8a87069e34c498e91f500422282543cd551e96359c33a86590ce618ec69e829f055235943068d231a0a319c6a6933704ae351c2fc8a870bae2a2269ecf4b1ace34f42198c669a7b0c5c6b38433266e32346a38d3d1aaa113417d80251052359c9c981cb1ad635a4219928319c534f66aa82fb0c76359c1448d3d0866353269ec03d0196019c01288290356120c93882cd086634f26aacf4b1ace196435c82fb05fe0a246a58c771afe4c746b2863b00ce11ac010801d0076018c64b8d5b1aaa182c41482b50196120c14381ab24e2) (ReplayFast.packedGroup 6 0x4a9c95b8749002608da007c00d001e53c265dc23724fe40ca65cc2b10516094c50e4cb787761f9c39b92c70f0e0c5c19893bf267239841a88e630dbe0a7c06b8c98867306bc0d88e61067239c265ac2bb05160bca659c4cd0d8a39ea658ce77287a39d2656d17919534a6c7334017802a005c086927f04611ea63d387a90b5649cc08680130461329694d8e67048e092c7368ca38c7a39f264fc5af0871327631c8e7c993701bc0644c9982ee05b2649c1b1057e1f9a19ac08f058a4a9a194c335065232360948e6e866b04c47374329823201c418b8e7918fa16946ae815106620cd41948e69191a39d41fbc3f72401323605980bb088611fc2438e771cfe026406482db05aa39ac73681ef049a08bc93c808499174c1ca2e4c8580e631f497b807d1cce00ec0f8804300724c1c7394c81837639bc1988e6098f30ae415d82bd058239ac734930b1cfd31d60958e7898d704747304c67804247ca631d37d1e3130ae8f18c2a98bb0cc47374c558bf2515c3ae87890c451ffe2c58e731b3a10f4a2a87ff0bbd314e041825104ae39a44958e6698a34b64626c32b1cdd312e99b8e7498934a0c7314c2ba4c639ca608c08f2309125e11a84970f7200044ab4bb3827e39ba368c247049a1b4473349a58b26121c95287490856005c05149959cf223160a28e6e915f11ac73948a180de4df4012883b8c6e39f241cc0af0b1a093c8ae874f0f1220ec2fc88391ced20ee2c682bd0c3d20e60d580750b1a093ca378e6b03de457464987b905161ba4733846b1ce64eec368d29b1ab917d60428d5c8be749f4730432f86fa0cba2e1ce6f0b7f04b40988d5d088639e22d2c12d1cdd167e2c983df090e10c22b5c5a50b3d08a63548228865b0c14a5342a99d3a17ca14fc0d103b508ce1bd8c5282bf14940af42298d561ab45d9418f86a609aa00dc01b016e08a462a85f50286063a114c0b7045204fc0a293ad19ed08a605b8cef275a050469b40b785fe02dc18b863d1142334c6bf40b787d202dc00d818fa75a31c205bc0b70cb2195c35c863d0c763d2c2de88311a8d048e8ad85b9006e10e205bc01b016e317409193ad1a39048e0a28d14816f02dc091807105fe006c631811918cd048e05b812f025a4eb469b40b7851202dc091818f0452051466193c3027605146534229828a32220c7c123016e0bfc14493ad031d082e0d784c90221063e32b865d1a7a063c09c83408247048c05b801b0cae197417f828918c631346358c49068206bc9e18c4b027a31c426481110e3e1eac31e863b1142269463c4123816e006c35b86570cba1ae4339867705fe0a24091834f068a082c6268c492786312c462813d18e201d432c86570c7a18ec9bf8c770b7e31e463a858d098e14fc615420b8cae196431e863b0b7e065e8f980230871063e64a8ccd278632ba091c01b0cae197417f82890682318c6448cc32786329c08ac05323e502de00d86570cba0bfc31e80b7022a0d044188c62822b1974154829f0126006c32b867305f60bfc1a78345022a20a40e58831189a318463b8c5104964a3a08ac83118b102de31e863b1142006c41886570cb2170c65d8c76803718f405b80d10bea0bfc339834f02460cb4195831700360a7c3688041022a0a2445093250dd21bac38a87b90e82063c11982490b1207a4937820d1a52163c2b58d2523ea348a0c7c677197a20e49418ca319b2063c66b40b78bea0bfc339834f02460cac05b831700360a7c368804119da33ac124926f0f721ba41144123816e0bfc33985f5069e0c5c3688041024604c409e819719e2327c65c81bb01b2042c2d586ef0c7a228467c82570105065e2fa812302620b941058cc1032e17d433982ff024604c41058cc5058a06c406886d103d6023c32e8657069e0d14039801b00820a244508cd1264a095c37486eb24921d4c3a08267041a319c65b856b039a331c66784710902332a105c0d10da2065c0f585f5024604f40208289107618f44508cb3264a095c3758741041520ee06886d105fe19cc2fa834f062e01046b38838832f0bfc33985f5069e048c098813d016e0c5c00d829f0da2010465f8ca519da35a441c4123816e0bfc33985f5069e0c5c00d829f0da2010403b81150cee22bc091814919ae063c41d819704ae248e31e8d289077006c03b867305fe17d405b86d1053e0d3c4578123029219dc08a8cd7031e0c5c14481eb10760344491483b99e232e441d8cd49247006c03b867305fe17d405b86d1053e0d3c4578123029219dc08a8cd7031e0c5c0208923198a338497e82570c7a350a491c6d103d6006c03b867305fe17d405b81490cee045466b818f069e0c5c1448923199a339441dc83b2505248e36881eb003601dc05b81490cee045466b818f00820a244918cb704ce1d5c95d807f19ce2282491c1b10da20bfc33985f5069e0c5c0208d211ace0442091c31702460cc464f8ca51952328c06882c5227522be05b82ff0ce617d41a7807701e60524823807118cd04d60478922816f17d433982ff0252050c09a834f062e006c14f86d1051202dc6578ca5193634840f588af02ee062c64e9283132a1c741a9927319520cac9cf8ca2915f22bc6e381ab038a32740888ca910771c5c9558266816f17d433982ff0252050c1a7831700360a7c3688289275a349c66681eb01b202dc08587172556))) (q (ReplayFast.packedGroup 6 0x46605980011cd206ac0918e71023239ec0e88f3f1cc1048e0e98e7b02331204a1e8e76822303540698e6517663572014c1ab039e072c0e98e6128ce0f9c73d401585820bda008c0830896111473991f51ce9001e0e181c118923982000c001000e357462e8014800f001c00081c31cca034403381d11cf6073c73880110356031c03e86f125761dac014823d25b207c47358e670e320cd47368489018718ec73f402998ba0002003c001018e030c05f8c7d0082010c7338e7303e208fc11e8691066e046c64540018052398400080068053231408840079cca071473881c71cf607047318011018e00a411f823d000e162418b8e7f25061c743ed9154805339940e28e710382398c00880c7018602fc63d8c7f03f607c40fc8e671cd60ddc1a98e8703c2293c4d98a490a36061c39a87330d6a1e4c1488a1b1c460ac2000cd5d002203440008e7f000e07c40fc8e671cd6010403e86e90de21c543b580291ce2048c38c8c9c805306ac0e5802928ce0432000cd5d01a200440d588490ea60464000800300821b7c73382c1058e063c7368cc71cd50466008875301a206ac08c807d001a52b208cc067002206ac068875325fa4a1c73182cd039639c2088c015176631f40a5832706660fdc5d9814b1cf2398400a83171cca39d4264820b0e3e1eac0888e7b090a30aa088ce75002a0ccc193832b0022031c0e6811103f252cc92c80070aba39fc08c85bc822307347318e711cd60ddc1a98a4c802b031c633823c8023005473085a500210056088801500210446063823d004247cc0084015802a04442d485af1cfe39d408cc487062e2ecc73282231ce216dc06a86fe822308ec73e8cc11cda09546544015818e319c11f4011818e357408c8e7d002252843814011823239f46ae8067035616242d485af1cfe39d424380111cc2073c0e481c31ce2398c73282cd011a03443834011823239f42d48e7f0b5e39d42438d5d0222004473d81d3038e0052088c1191cfa031c11e81f11cce39bc08885e5069d04466ae8e6f04a639b41e883c7002b16e473240119cea133473f858903560c5c088871f0f5610bc218807b0022005436f82cd058e314473841199aba06ac0638c7d0232095c12c8e7b1cce39bc736892b29420cc41958327062e0ccc7308e71024639940e0949d1cc6519c14d9283203639ac38b83530e46315c0ad8e7709da3c1a003c0c7047e16a48ad8e75000e225a08cc1d103a6071c73081231cc9001e73e80c7047a04647308007099a39ec0e981c71cca23140914007818e08f408c8e611cfa0c5c11f85890356044438f85ab0f561bbc4628d5d088a020c003842c912f031c11f85a91cfa456c73a823d062e16240d58e790882046473084c902221c7c2d587ab0dde10b444b80071ce6020c9318d5c9093121c2418ccf1ce910be266842e8ea70c5c063823d25b207c47358e67011e0b1c3a98cc518ce35723a9c31725b239ac163808f018e08f40f88e670042090c8f98d5d0246212473e84870b5e39d22dcc1231cfa357406385b9062e24ac381ce6704a61bfe31e8e6c8b73048c73e8d5d01a239c463e818f1cce094c7368e6f0c7239fc2db8e750b5e23222dbc1ab059a121c17884cd1cf607347319467011a1b7a178ccab1af6023c0eac0111cd610c42c494b2831f048c73e8d5d01a2031c0f890ef294239d42c485a91cfe121c4a9945f1ce5048e6ae80d11ce206ac06381d51cfe0bc409182571cce24aca558703062e162473a84450dfe39ec0e68e6328ce4a0ca57871f0b5639cc3d586ef00fe001c215847f28d1048e17881d51cfe35740688e710356031c0338c7d02460c5c9338e6700824b1411e92d900fa16242db85b903ce39ac37492bb24be39d416283350ea64f242428e771cf60fe40e685eb031e398a091c1d51cfe357406881ab1966399c02092fd00fa398c37481cd0e2a39ec08884cd024639d2659c1d51cfe35740688e710e0639d422286ff010a39ec37481cd0e2a3122178c1d51cfe35740688e710356031c73682bf07760964178831726964a72178cd5d04b239c41dd82bf01a224ac733804105e20a241458e6b03f247648e682811cea162430393c91ced07566ae80d103aa398c0e6861b0d991c0e06385b929411bfe06881ab088a133424286ff059a0afc73f81fd8c7639b20eacccd0356357404681d51cea162c24384450db61c0c12b81f11ccd07560eb810902a607540468ccd0c36357463e8cd3006e07f40f881f91cce10e412b85bb1092497c2418cb31ced334e6668d5d0e0633462418ccfa66e39da381c0dd011a06ac0638702999b031c6ae80b1058e0b341608e6b1ce239b40fc81cf039639847318cc71cce010412b92fd19970c5c11e4cc7a4ce0eaca454cbd80ce0b2c2c68957a3ae1f9c0028956907301d401280c928de0b741698e6b1cd239b404781ef197a034c41c944a998b07140e98e651b2639ea659c60d07f1318e4628d5c805300bc0148cb30b72318c73a4cb3806e10e46598e749987073c08e4c5198a239aa660c2d1047e39f401280731fbd1ffe73983df0ffd088e16e8bb31cca06bc4d1926323e6476c73980211cf60f7c11f84cd0b12088c0884cbf889610e41f58e72993b32747364cbd804a163499a8e7e846f162416b8e6b05a239b416f8e7f00d20ae498c94a2801f06ec034831f001e) (q (ReplayFast.packedGroup 6 0x1f6c1a9815b09da183423481188657003407381530b920cac16f829a8657443c43885bd0cca03c2135c2d305b239b47358111049a3042133d31f1cd108be3628e70831f00347308027005a00049bf8e71263e0c7c734412da4fe221a094c2d10066332a08cce770bf21882075c3170481039e01a920080271ca43c3875b0e4a1d240f7831f04ce08bc1759338801b00d400983e70536003473f82d51cda0b7c73480e705c239c408882551cde04b46ae85bf025202143768e6481cf093408c40138536003473f82df1cd20b6c73581ef05aa39b408882e11ce2039c73180eb01d2095463e85890b6215ac73a8e7d049e10043a68230801b0a6c07580e918fa003473682cf05a239ac734826b0e8e063c2c4915d0b4a35741288e7d0026168473a418f84d60a6c0068e6d05a239a403580e71cc610b40468255066e4b9c2d28e6f1aba03440c7426b81ce398c14d800d1cda0b4c73882cf1cd60d4c1688e6903de10b412a80d7006a4aac391826b02b617ac2fc84ed08d239da006c0eb01d200d463e800d1cd210bc73a832b087110be0068e69022216946ae8487006603a4075842f1cde039c731842d011a09540198331048216242df86da885f31f412c8e7d1cde0cc412085ad26010036368800c844304442c982211951003601a842f090e0032217c111085a01ac0738e63011a09549538035240239d42e189a4885b0a6c0738e6301d603a412a8035004e00b405780b9037206b40db8e7b1cca39c49be8bb3132e0b7473f8d5d1cda39a4126842d1cea25242218c74885b000463e8839086a39f2200c1b704aa035c01a81ef06a630448ae815b08fe1d1c2768e77255611a42f5826a87e700041288c9b1ab90f9e21c8e74878f1afc3354337890e120c658432b8b6616ec335429b804e00b4148c0010191095e917840106ed0956000802d057236aa125c6c70cbe182a111c30d125e284a105c2cb099a164c65d41fb890e120c73a8e77013220a20fcc1af01ae000ca338c992579063e0948e6481030934040408780020b5464d801d010d048e16a80c88187030c73480130da239b2061c04307be121c21d858908561eac37987a70b56030c73680d300fd030e21d804300523994168863d191a39f473092fb18a6132405788508053034403f40138836186c31e85c0802352cc7344007932a3d2c73a8bb31cca01bc00080071cfa009422080c9002239b406a802911420b7c16d8e711cd239ac1dd80130b1e45743a4876925b900a67368e7d1cea39fc931929b1cce09543ff401180de000473e8025019239d498f82d51cd23ad42e0801314c9001e7a58e7500de000494d8e67000e39b493189a31ce6032498f83df08760b547348e7f194a44f2003d26325363d2c73a806f000239cc1ef843b002239dc04c80c91cde31e45d98e6501aa0b94733812d1cc206bc2648029090e39fc16f82db1cd239ac1588247000d00a6655842880233d2c73a8e73087631e45d98e6501aa024423f8e6f025a39840d784c918d1001e1458a1c800b49cc4434001800239a40028d5d000e39f40088013849632a2008c0111cda00146ae80011cd200a40098cad0185004e0038e7d000a35740008e691e76004a08cc5a51ab900a60028d5d132a1d3c0038e7d000a35740008e6924c647cc0148023002500a60028d5d253620040038e7d1ce6367422385de802716242c791f11ce900460008e69000e39f412780051aba498c8f9929b1ce63674011858714c610f4006d2011ce9001e0028d5d176639940008e690c7a39b415e80d5000239a408c8e7b0022001c046800d1cc607240e58e611ce2004c18f8028823304640e88e608233073473181d31ce20004734831f0e0200a693f8028802312140088e74805339c40008e69000a357494d8e671082091c37f4007800a35740008e6900d606ac38285ab0b4a39840038e7b03a6073473887011cc5001e0028d5d176639940008e690026519c0e58e71000e452a009c0051aba06ac0868007898e2652002c0011cd201ac0d580051cfa001c73881c50396074c7328e631cf6034404680131cea004431e84331cda39cc15e824d00864a1a008c489090239fc0088e768027001c73881cb1cc602340e98e7b039e39840028e7d000239a40d58485099a31bc37f4007800a39f400386fe80230fcc20f4007800e39840e18e6501a20724731808d03a239ec0028e7d000239a412680011cd20b2403581ab0c6e211c73f8a890ec9001e0008e69000a39f4003824d0dfd001e0008e69000a39f40d58f3f01a61bfa002c0011cd2094400980d11cca070c0e081c51cc2398c738831f000e332438e85ab000a49cc37780110b124cf2009c013000239a412881ab023239d42c7844525a60b24738802924f6021208cd3371cee02440008e6904a2046473d8013035632f473f812325f6061e2198e7282470004734806b03561ba4a4a82bd03f902eea5282868027000473482510166046473d84811cee004c22588ae802702ec73f80b3023239ec2428e7500261ba40424119800239a40d581d103a6398479f8e70817702cc05d80011cd206ac2448e7b03a2074c2f98e7080271ee439080bb000239a408c858922ba08c411a8e6b03ce004c0918e61063e39c40e98e7b0902333a091c1ab018e07240e88e631cf6120473b83f30c0e0a1c23483512711) (ReplayFast.packedGroup 6 0x162c0cb8e7482b70b04953400781d639f47a58e7524c639cc21e88c51cf24a6c6ce80071cf613145f9858317e103ae37f8f4b18f204442e4883b1cfe16947308bb31cca001c73d8489035e39d48f984cd0042015c6558e730b3e0f7c73484310b1203ac178413580024c7a01dce6f007639b416882c5011e0ce4068831700e600041988e6102b635ec09a9467012a4cb44148f6282b70b4400081fb263e004c73f403b858a097c047833901a20c5c0398067000a0004172815b04b2094c7378e7d1cce32dc0f88187007601fc0ea8e7300c607e201dc073000a00ec0218e7303f30fb490a8e7708fe39d20c3c3bb0dd2061c3c08351277d075621f818fa64239d20c3c00500021ba437787810e7a4ce414f8c991cc5056e19c83171cda04440028001189a39c41dd818702b639bc1988333064e398464281f92959061e7388e6b012a398c78d83531119056e19c8317022200141a8830b277e1e143c392bb253a321419d8e60825b39840dd85f28023121c73c82c10222110c0088e6b011e04b473486d1129104b673c8443250a22ac73883311cc213240dd8c6880230b04088801129661b4473441298aae1612008c44312920042089c3eb083d005e012800100ee020c4148e7501a239947308017099239e4073c1431cdd005e7308025000201dc04188291cea111405980af016203240398e6907e6163c00b87a90855020e6ae81111cda0b5416882cf1cfe39a4735858d04a245743a787ab010639d407383e307be04b2041cd5d01a239946468e61022239b41688e6905a639c418f825105aa39fc2c682cf1cd645743dc86e90e9616ac057810b0006020c077c44b030d039e2229454804f000403991b91cd61ba43d9802501920b7c73f84830c45003e0d99494801b39946ae800d001e07f2006c0130002048c0064013806202640128e771cfa11fc20f8e74801f01cc0078e68801b39946ae8e6d001a0a42007c98b045d003616f82e11cd2262c738400598fa00d40738e750026398c07680ef000a121c242847f1cfe39ec73b850508d2180c1e340058536009c0ea8e6901ce39d40068e6104aa00140ad8e7f0b26003c73882d305b239b473586d122ba1d3c3d5949b0b3e04b2002c02703aa39a40948e7b01ce39d40068e6101ae02bc0888e6d031e0b5416781131cfe39ac38e85930009056e01381d51cd20034730825501ae0b8416d8e711cd606ec18f9326804f075473481291cf6039c73a8001004e044414d8e6d031e0b54167853d1cfe39ac2c988871ea2056a013c00d1cc204a473d80131cc6009c0168221035e06ec7328e71278a47f41d281611b8d08860ea8e6901ce39d411e8e7104420b4c16c82e11cda39ac73f808f03de164c368944a8443088413582371cfd08860068e6103aa39a4110823d1ce2039c73a84c91cf204a473d806904aa4a9c38492bb0f120bb436283358c4a39fa176c227084a02146314221801a398412a80d7044108f60068e6103aa39a412a80d7063e0886110823d1cfe09ac36f423d801a398412a80d70dbe08de0738e7503aa39a42c9861b025239ec0098e63006a023c04888fd1cd639dc28284690c121b8a110c1d51cd204a473d80131cc6039c73a80350442023c0488e6b1cee0b6c28284691cfe18242c986e311f9088600683371cc107560948e7b05360b5c73582df1cfe023c12a82d11cda04440068e6100d20b7473881bb0e121ef40ad80010a79056e0098e6301ce39d42768505108a39da096c8af1ced04a60968e6902520b7414d41299ce2039c73a80d7001a398409491b10e3e1eac949812d1cd206f4266806904aa056c95b833503a9056e0888e6d05a20a6a094c12d1cd204a47368111062e003473081bd0066090411b823c825b088473680e71cea056c73f85930536039c73a800d1cc2035c16782d31cd639c418f812d2361056e110815b1cd909ae0098e63006a00cc04780911cd60bb473b4221801a39840de80e71cea133412a80d7022209ac6ae8bb31cca088473f87a50066023c0488e6b1cee0f9c303933a844304440068e61037a039c73a84cd04aa164c368822087cf004c73180e71cea003473080d706a20dac738831f236214d49df426b8222003473081bd01ce39d426680131cc6095401a8033049a08842c98e7f04d6023c0488e6b1cee0b6c176c607050e05ac234426b801a398412a81bd01ce39d426680d70f4908869ed92cf0861082e242906e8027082c0098e6c8417082c73f815b804e00b408cc0010245004e14d8111041639fc08c8e69001a39840da80e71cea095406b803505c20b6c7388e6b063e0d4c00983e702b611fc2768e770c6611a2105c1191cd2003473081b5011a039c73a82550b26121c14d820b1cda044411082ed1aba0c7c1358e7084170a6c0738e75023239a40068e61036a035c00082cf05a639ac73881ef06a60c7c10588431cf61d1c39185b502b50bb607384011ce904660198119085a04441768e6c885b0464216803301d60f9a216c0e71cea009c0168001090e39fc195c2df01910466019811905ba313411e4119865639f408c81110dfd04662c48e71065639f42d185a90232039c73a8e7f0803121c1f3c00d1cc202340da833781ae095436f411981ce39d473f8487001a39840da808d00d2095406b8035062e04a4736811125b24b9c9638e6b0e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ea1f3c08f25850d0683e8880867f0cfc1a082dd030d0cee874835321fd0ce616e8244864f0c9c36543378cfe0cd633692ca86671ab4182881e86631854801403b8aae00ec094893700b63622195c5a925890ca634087c90fee3da2193c3d507a6449436442f18d0252a42cc42ed82da05cc0e68508800b120c00242d781360a344c142b585ba4e1214fc033006e3cbc20c429b80c24db2148c347297109ae314890c84cf1a343654255a68e1b2a059c7a30dd610a4059807e847b120429f85368473036c3864237890251ea11ac09111fd08c605f81e4845f208c324856c844317f4a67835483830dfc9a640e181c207040b741fd8c2211c415a407380e6175c1fd41fb8d1a1a1c2f441f988ca4e3a0eac4e31209012602480cd02f64e640ac419786d621720c7c033003e08620adc6ad1b2904d60e98774825b09dc1bd82b48233149c9ab4111968e28d454b890b169103be313919081d718ac06440e788260aaa061c64923b900360068ef71d9a0a2c7744087839a14f2042c30b21cd020e17f83d281030e041bc816c80eb44a418f901080e7175c2ba407184ee1842032c0390aca09f401dc4650c21009e29480a7082611f200bc2e129190056957852b243e4b42009c0d502b500461c083d6801b003489a828f21910036149828d2179001e0e590e2800b0f84a3c4003869e1a7c0a44001800a000c73a8075000220ec01280c905c2004a002c0031cea00540068e771cfe000c73a800100ea004ca378e6b0bf200447348005002e0af40038d5d049a226c8ae40158b1210da009c775086d00360018c4a800b000c73a800519a239fa002c00d1cf6005c0088e69057a04440038d5d049a00140968e71000639d403a801326f9003600b80111cd20af408880071aba0934002812d1ce2000c73a8075000212242408e7f1d7639da002c00500020052001c0050002003405c8003002b0ca408e400d800a0004013831718d600540038d5d002e0044734824d057a003408886d3088639e40d780e71cc9009e0088e69001a001c6ae8017049a0af411a874f0f120444075883b066900560088e69001a005c15e80071aba093408880050002000c08e8317092d00362c9858f107639fa001c017002239a415e80071aba09340888e611cde00542c480271cfe20ec22280eb090a39ec006803b045e093418f933d0e961ee42d586e91f8a000c040403b8992050c73c4027802a16240038d5d002e004473482bd049a04440008949090e01946088e6b28de1dd200ac017002239a415e80071aba09340888067002a39fc2c9848711fa255a00ac017002239a415e80071aba0934000883b0b1e11144258e77002a39ac8ae87b90dd2009a00ac95b1289004603882d71cd60b7c73f80170222001c6ae80111cfa096400a8e67256a32d42fc87691cee4aec013c46b277639ca00ac01700e20b7c73f80111cfa001c6ae825905ba39c416b8e6b057201cc088800503e2009c9308e7308964eec04186f100761dac00a884705e60ee4732828904c2292c01581a312ed020e80d943d14ca162c73a403b800e357412c846b1ce6112c533402783e2005c0038d5d04b201c416b8e6b05be39fc0608073000a39dc2fc8027277639cc031803907d60fc473a8613088a299a008c18f002251a403882d71cd60b7c73f8011090e005c01d8c551ccd00ee0f8945e8023001c6ae8e73087e020c03882d71cd6005c1728011115632e47334011800e3574739843f0086020c03882df1cfe121c16b8e6b011e0b7473882b9002e00ec732808504a6399c73781430021021608880071aba3204924408380e20b7c73f848705ae39ac04782dd1ce20ae400b8111000e35742c485a30472021473b846b1ce6010c1ef843f01064f1a042ce7f1cd6023c17280071aba115c2fc83e30c26020c533843f1ce6517c73382b105162892041c589090e04440038d5d00ce094c7338e6f28be39cc21f80c3085639e49528131254e06ec730407180e6005c08880071aba019c0008c7d252e39dc04880831cea01c423f83e304b2094c73e883b1cce39bc73f94a1250a24ac198832706660b042c485a31ce2398433581bb254e4a942158443087e39e4739869f2a31020e0398001019200c40128c9f1cf901c6039800108ae46e40648e6b004a20ec73f85f9004a20ec30788ac802f39b46518025032e005c01280010b1a163c73f8e7505aa20a200bc0071aba020c0398e6904a2229c041801700ea01cc2e485c10d8a3b0200bc0071aba01cc734825100e2005c73882c90259020e01280071aba0004041825104cd020e04380250b92001c6ae8001023204d473485c125220324735808322ba1ee43748085000e03bc6ae4135804a04d208cc0250232065e09a8e68830f497c11f4119810e39fc01280071aba00041659291019239ac041915d0f721ba408c8e75090e03aa08cc0071aba32fc00385f481d711143694087804a0462003c0eb1cfa065c0038e7f004a01bc0008087024639b2043ce6901d639f4012806f000203240758e7d049e021c73a858f000e39fc5d98e6505b60b847358e71030e45720cbc0071cfe03ac73e802500de00041954087800e39fc0438e6d01d639f40128bb31cca01bc00080c905720b7c16d82e11cd239ac738824f03de065c2c48231030f1d243b48846800f03ac73e80070b12) (ReplayFast.packedGroup 6 0x3f2491444b1835a12c2376c1ad241d1b8e28c8f868dbf178449a46db88c24f42369c37b213d1b4630b90b68b7b16f43ba45bb818e16ea324c51b27c9191e0db8d5e8c4711fca8b41918cb20642310c5e51a31184e2938c1e8c13032c97941a185fe0682141c4c523f506260bc828281c3062407045f581163a620bac1c902e917ce26a8e3680df01bc89945df8ce23fa22e2c311180d170e3388646871f14641c745c18cda3eea2dfc67d129908b6034822c8b7b53946bb45bb874a3fea2dcc525216916de1bf90768b6b0de47d945a98a7622ca2cdc30d142516562eb8a848adb0fac1fa84c08a6f19b45a640878a0a021a29ac05f0f1512c606692ac891306d498b445386fa0e0c84642f18a0a11a20c8c65f0cce401207ec10501fa1152084c2dd048502de76082b50ee901ce03985c9085a2d8448089031fbe3e2a039cb53085a2d845a084dd016e19f434a88350fca4aa45a5882d0fda042428c851b0a6a2cd44ee8383093201cc54f819105560ffc2088488821310b45b08b410cfa2d4c26e80b705e22c5c74d852d02122c147d482f1162e0e1c1c48e3e82132d4c1788b17085a2d8405b8b4109ba19f474d852d0d2a20d43f292a916963b540158af1130a0e1c36586611e4902de5938b5308a62cd40848b590a6e0bc458b81d913ba10b45b080b702122d642298b35080610b45b085d70a6e0bc458b8b5303b2277454f81a30c3236342b640b78806175c28c81d70706512405591eb01e602dc25882b70f8a1f1c10287f1106a3a142b8456d8a323f740ea445382122d6429b82f1162e2d4c0ec89dd085a2d8433b8101168219f459385d70d2a20b43f691e5248e363454f8f930a262d2c24c891507fe25fa084cb5305e22c5c0848b3503b227740808b27168214dc4808903187a2d742b6882b0f92114c208891488a72d4c245849924a614bc5a541098a6e2d042cd87c116a61464a7983ff0a0e2d742b6882b0f9220cc3d7842d16c2129425780f3091a19f40eb8b2709d6165421284d108a6042403b81488b3714dc4808903105a15b461e8b5c8adb10b45b0867b0d3110b65a985a90ada2cd4216851316961264809442d8b6a166c5ac866f0ce616a48f28d8d104a1fc42b68b351202240c9ac9247085a2d722dac56d166a16a42cd8b590c322a7c8f690128adb166c5ac85a90ce615b430c91eb153d15b62cd8b59164e100c5a985190ce616a48f28d8d0cde14dc4128f230fe2193c2b685db147916a62d48b590b37179c7908af11682166c5938b5d084a28f49b08437085116a64ee868716822d4c28d853705e22c5c593859b16ba16d429685450b5228f22dac4250d020bc458b8b5303b23c3c6eb861b070e10ac98487fc8b531f843f187c10ff2368c2ba8b35186a2bc22cdc90112064d622bac5db0d0a10942a782270b310f563418322865311d49c842f187aa2d645a98901120630f45ae832926ce24345b08af1147a19ec11385d30d2e20cc41587fb0eda1f2459384e70aea1b345a0852d084a0bc22bac387073e0c8c5824329920624041ea8b59187a2d745a086810aea186c5938437084a16a45b085d124ae20cc41587fb0652166c2968db71eda2bc22d4c90312020f545ac8c3d16ba179ca7e8a3d26c210a457843d587aa14de2ba8b4087ab0f545b08b530a6e16d47608b5d1dea20d43f2854b07aa2d842da8ec116ba3bd441687ed0a9e36dc5788b410cfa19bc0eb85a9085b10b454f45a98b524a04199839f160916d65a083d516c214dc5a98901120616dc2da8a9f0b72075c89192808b7314b45a9853707aa2d842d68b408b6f14b47e88d8d0a760de41cf922507ae075c2d645b58c320f545b08b410cfa14dc75e890487ab0f5448089030b670d347df43d587aa16c62f2834d12e10f565ae83d50d022d021eacb5d07aa2bc45938d8d0a6e16c459a84031682109449d922c8b6328f4337853702320dfc54f86192406242a1eacb41160a0c145ae854f1b1a19bc1ea89dd16a616c41bf93570b5220543e991770a462d2a2d4c48d0b5116c65ae854f153e28f411385cf12161fac3fb8599084a2c9a1eacb5307020f542968b410aea14bc5a58ec11b6e14945ae8af129ba2d642a7866f0d0614948b7934d1dfe2d8459a8d8d160a1234182899d1de90f561ea8b408b3f18b448643d587022d4c1ea897916c20e7c6c685b30b62491c2cf8b348b672d4c29b855e8b632a7c30c852b29ba2d622d7c5cb0c3224121eac38103c60f541a6857503c64a040d18d8d153e14dc5a98b610cfa36542cf8619166a4f7c5ac45ada49620622d4cb35092207045a545a585fe4bc483b45a38d123884a6c8f5d05be24aa2d0c51b1045167e33e917280e720440398b410a5a2c9c5a984dd0cfa48642cac901120617242e88fdf16b901ce24c8b530d66146c29a89dd07062a7c5938b531682137433e893f07fe10440398b588b07054c287457596a6136c593456b87024d32148c381052114de5a9851b0a6a0e044ee453596a614642898b35269a2d2a101c23b0405125e28b81551eb112264bf8b5888830e241ab81791b7d10d631d83d6885f1714131442d921628f2215c54f0b9a1652214c5d5044e4482039cf3d00e5020e1bf8082883f018c45444018a461184206847c87f714ec12543f38cde19c45f240e981d20c521f8c2b705620dec99d43ed8a4e)) (q (ReplayFast.packedGroup 6 0x202c498892d07e6019457b8af117f22ffc4f88bfd0a3a18545fb883f10461f944178ef516822fea578cb2916460fcc4e78515091e24c449d8a858c2a01ca49dc06515e224ec24b493191be409c3148931240e11b48918a850c152bc60328823092e20bc2968ef51d822df4607855115e12b2646f90272246020a2f9cb1b163e17cc1f9880b13cf2cd45a5861915922b044f38abc96972ca428a8065104620fc41787e51dea2c845928b419fce150a59acc0d18022fc44f3c515103214bc90b45f395ee24b458f880b166a2f044f38bbd02aa17ca59ac9cf02aa2c843b4c7690a5e2c72498c8df296a18a432b865927e21b1c8cd81d328d924b68f58657003653ac49681f312622c9e143933b05b21b22498c8df070647ac00d8931125a195c31493f104e24b043634b178c3218545634b05a66e445a480c90110f92bd6485820905d6240648087f494cf299c8d14af1860a19fc40a4a9f89222f7a544c5e9234517662ec85cb14c92a1632f93f094cf237c34790c126fe1b1a52fc5c90b7929368d791a909e241524aec37b12b923d646f92c9283a11941b5937d0c1d105e13b88f500e1092e20b8fab09810196354824b085a01922e0c5232815092e52680650d0e19cc12586290b81257e1be924280cb1aa4032807284fb1574318952280cb0194405806509d609f2449c77506be406a13eca4d0c52311c125827d0cbe17062e093f084fb18a4a91824a80cb092c24c94df149a1934449827d11be4b240b5806484fb092c24c852104fa307a449c24b04fa1264290841309812236290942c8fc748fc2a283870a5a4bb2358c55723350da646f86870a421264a6f8677111a119433583690a1d119e46f92b284fb119c46f824b29be193444685210932293413e850f06ca184213ec8df149a092ca6f864d111a09f21b4c36927e1119e9a6824a84fb119c380827d2335193635480728b83148c232860f06be1af22d9c1e51125092e35586a917fa2fdc2d98bbf0d6217043c787e314ce092c1c383bb0a8f151c976424b8b821e3c355895f17ee16cc5df8a4d077e07644f88f6117c2092c91b84eb1b023502125c8df0d5629343548bfd1ec22f844af8bf70d6219041d783b10c9a2ffc2718fe10a5a4a5c125464da48a29322e0c8df0b821724355895f12a229343268641105e1dc434b8bff246e4d641c383ad14be2fec91c8b7694cf1aac3548bfd12be2fdc2d98bbf149a0ef41e0838703b24fc497689f10cc6197c52791868b831aac3548bfd12be2fdc2d98bbf0d62190435791a306860b945ff8bed09ba17047f087950a5a3bbc1de495f8d561aa43148bfc8b671aac2d986a917fa299c526895f0cc6197c35f896f149f021c305495f8d5616cc3548bfd27e629322d9ca4d073e16cc3148a4f27e116ce46f8a8514ce14ec2968a4d073e381c1bc86b10d52190460285b31826257c78f8e9a8b67237c526839f1c0e16ca542c8df149a0e7c70385b311be1724533853b149a0e7c70386a9150a304c91291a2950b237c2e48a670a7614b4526839f1c0e0de491283d703ae468c35886a9180a2fd44af85ac94cf29341cf8a67149a3b640b488df149a0e7c3668e072811299e35486ab25da2ff2528d12327e1293e32f9522949b1ab457b4a49a49a152a133c68d04ce1b1c1c3861b06aa19442fe4a3d88160fb20d3c8df015653ac17d852b289249440d34a1d87be101250dd17d220e284e2c9918c93d7123419949e98d560cd24eec521285d26ce4d38181189d26961be8f6a933b1aa48f7499787fe455a057c0af00fd26464c890cc932b385c7c88e1c9323164c8694985891a36424bfc2531bfd2576a0f942492b7182c30882db261d1c0e16c870292af115c27a494d860a2baa4a4d0bf0d3e431a49bc4110a4e2642228c54f0bb6114249ac5cf238d1b96347893483e3156c0f8858086470e2419186e50f1124d60d183ad27e121aea1d8fec90b32164435492fa13641540bc8f8e920717e48a6485990b206040bc8e948c8f05ec32349018ec61b4247fc28b1d89232604580911d490dbe1bd836e918b4744260420b811a082a459c491179122be33588ad8942127c01c48a989b24e1a072c0e51101211625b91fe8f5f2204650858488a31fc43d787fb0ae21144124859884d307bc16182688acb062487b884484eb159413a860c914f229c0da81af03764072453c8a7035a06dc7dc48a79f5a3e9a450c37b04ee0aca44dc4a101e1225e06980670582121c943488d8ac6159438048879fde5072438c677269121461cf837906dd212e8c99181221521269028488908b00fc068807c908703440658eb6908309dc8d544f789ee2b6c30b8c4490770fdc2e34839a6aa1994a1348178c521b1a3bbc1d902aa1dda400c6ab0d5a2bf23ffcb0f139a055457a476f8e921dbc99947fd8cde3e323efc1cd02e11dde1c487770e911ecea5282b08f531b2c3f2852d0a891da640b87df0a8917763b48b250bba28ea3c5c5bd16491e2633d85d30d2d1e16867914f048e441a3b4c5d320911d6e23b83f08ea7024c158474f806a008c083474d84be406a3a5c0cb26c51d261c483568e8f14644eb416d92ba489c0b6472993d2147428c89ea8e332d3c4ec81d916251c36528861514a50b266ec8bd8858b0b2416290e88e0f054ca1147038cc6197433480ba8e0303ec08180388dff) (q (ReplayFast.packedGroup 6 0x56c59181c10c3209942a38b1713e22afa132c1991646070430c861502b617c4132889315620554560875f157909964fc8931138d07060cc815b04ca070458f94df0b5907061328b230cda06640ad806512a2070457b8b210a3620f494c8ae3060a2a4458f84990a421254039855104c2355c1ad84570b051256032867f121e1f842d78b248383056c0e08b1e84cb2c8c336819900ca2bdc4d0826b074636dc48687750a5a186c4da855f02aa145c41e8825092e48d494c87f10c9e194c27c835b01220994a68807284cb193c45e8ac7158a09942e58f4f092a013c2b7455f833226d4486861b04d601942af89c713e627e42898926936b243431783a31b6e409c530928093432bdc591866d00ca25440aa851715c620f494c8357070e1dd47868b2492a3273c2af8198921f18a4346855d160a4d0a449c15b0a8e06622d6cdb7068e14ec4fb83a08abf17c40ad454786fe21c20cccb29161206640ad855f0d663d843e7837b0b5a186458b89c71582151c4498ac48a8f076476b8835106e1f943ca923f070e151a2d6c1990abe1f3c1bd815b1ec21acc4fa8ac30c2e302c60081d918022fc426e89b50a5a16b23e7c87102b5157e0cc855f0cda243c3e780650b9619ec59089158a360cd2487c15b1ec2273a3e7c06516422684592455f8332056c0328c011ec21f3c4fa419982b62c8c0cc8619152218542af48919d821e2e09a853c87f713741fd455fa48e2bdc03989cf04e22c7c0aa889083332c8c0ad890f0cee06640bb838529de157a0ccc1990abd17ce1c286bc833325444e785f3020212644f88b1d122a01cc33e83ff03321e2c70d490f82b6243c5f4855f80ca2c842af8b1c934326841cb490fa48e273a3e7c51b121d174e2e98c088b5b30042d68bf089f71f3c27d495584c2367a4a8d4df12aa25425f7c68f068e0c9a5f6c7eb1006367a5f4c51b164123061d18db516f122465908b1d0ebe2c7a41dc46520151f867eb8b208be72c842898b1e8bbf0e0c96d400784aa001c365454ba7c20fda1f9c6650cd220ea0adc3f302b60e7c703854b069a2fa22a5c15b07e60e7c3ba83790bd2152c0f0928107ae177c77381cd0cc64fc42da45df873e18ec366454b873e381c4fb8b5d0c7d0c4e4b5816f06263eba28fc1d90a950fce58d8b090be60fca216c7f50ea224d21f9c5df0ce6056c8f28687186e0fcc591842d0a46502c2d485230a3e2a4444883ff22260322216c8df0fc2185421647e18ce6479428f8065101e1f845908b1d163e23044e748df8d0e18a49f88f0f076214f2462c8df118922be46f88ae915b237c456453591be14d2380c8df0e012fa646f8fbe81fb237c07e432791be0c9a14fc8df053d115646f845497cf237c9ac40eb91be03aa5f2c8df252d2f8646f8c8a8247237c091401791be005a5efc8df20cd2f6646f94128743237c1d04bc991be407a5e0c8df18792efe46f93409767237c9b3494591be25125bec8df18290be646f82f896f3237c8914b7791be49425bac8df22490e6e46f839a96c3237c8284b5d91be50225acc8df1f8d2d4e46f8fca8927237c2494b4b91be3cba49cc8df12712d0646f9290966b237ca374af191be520a564c8df28192a7e46f93d294c3237c9e24a5b91be4df2528c8df26fd27de46f92248193237c064403991be00e24d2c8df23a1177e0ad8b2314a22ca42ef86190c2a01cc548893b8c524fec13b86670cbe4e3c90480870d8d23060ec92a890330eb476a89a50a79177e03285df163917ce6e58b2087f714bc2d6415b9636056c2918b2307f617cc57b815b07e616c474888c1163a206459248c191be53f41a4890d118224ea40cc681091a28bc2a7806515222b8c485830524e917ce58d8b230be60fcc40c8b21163a2a1458484d500ca35cc4e7481984e2056a2f9cb1b07f6056c292943907e62c8c59085190be50fee58d815b13ee09c41f9880b16462ca428f806500e6185440c427191be18a4a5a846503f227c41fd8271019127de0ad83f3125a27c45918b29101627dc528c519164127de58b80651033208c4178ef510322c7433e89f7004a07524fbc0650cfa07543c5c5c90f15206640c8bee93e318a423281f92a46080432f89ef85b24fc22e3d3370b8d278646f83810a4a52d435e865714a126d631492ed0d8e0e1c3478dbf16f5243e2af8bf0912318640328f23091a2c7228fc51d0a3227ca110c261044105f6182874907120c948a483bf01ba05f40ac87210a3d1da61a694f682b7237c1f9806502b61da44bc890f11864d6457b889117c22f9452d89ef16e62f9c54f89e691232bdc0ad8769121e0fcc4488b22921f53f431b890c9123237c4619359163e25e44878891091e01944e789e71649224646f848f112229844da935914ca153c34189f11dc1243e46f897913c2243c521935916fa0d345bc8ac916ea2a948bb9007121524ee31c83a08ed32c6c49d8af7163e2c244e78b2102aa372c3b446558a9e19524f8c52f14b9279e2a783050d06089c2e78ee11ffa1f5a45dc8df11764d624accc0316fa1ddc4fb4655860a1a0c32a87489277056c33983f323d62c8c58f85150be7237c03288e315224d6430c8b2510461fbc4ac415b9636202c58f815b07e6279a148c3a30521056e2f983f3125a24c440589f117d22f845d28be517d627bc30a8517127619140ad49f18be6) (ReplayFast.packedGroup 6 0xd3c5f14ab787fe0c742838b1485932c4416486750bba19fc5698bbb0d522c2c0db86170a562adc8f48ab8956f14ac30b85190cfe1a5441587c910661fec41687c1091a53cc1ff911304e62adc5e0831d157509ce1c1827285932b4c56b85dd0cfe2eec34a882d100a1fb43368bcb179e2f5c164848d0aa23a5c43e833307fe08145d08ac703452b5e5698ad684e702ac1394ad78bba2c4c33f86a90c2a06dc5854ad3a3962b5c58885dd0cfe1a5441a87e5020210444ee8b0f161a14bc5694ad78bba19fc34a882d0fda17749238ad696c70ffc3fe4b538bba19fc5a5c6a906692ce6108858487431a6c41786a90cda0e82592c52b29b92c8e2a98b17844e16662128598960b089c58a4af18a36368256bcb1310fa26865168209151d23063368a43074121de28c8aea8b4318542d0431d891a19fc18e45a195ba15449e783ab840a0ffc563431d8aa6395c2128599063a21da1d0c9c90b422baa1a3c34707410596016816486d30eac1b44845873e23020d3c383034d16562ca8f4c864719ec19140c38c82030a14fc02f053d105e1bd841687df0fbc42246db8a461b6a464c55913411c0e04688c886cf0d9c38146138936184a569c5130a8509ce28c82728d5f1aa49ff422f8cde08ba11ac067250d07560368234836f14640ea4157836e055a2e2c02f0b89168e2f185a281871abc06142d785ca0b5a14fc021053d08f60d9823c95a30354649496d92da4cc24b0d4df12c10e3e30a838e95973f245be4ac78bbe3fd480b4997932e36ca322cf170c8a26a21f9c66107e52b168d791bb087e397a36ed19d1c7610fc8cc44a78cda154470d84a70db92afe55f8c4095872dfc28c8b9495830ec41d78af0916722cc5e34abf8a36285a4f2c9e50a362ed255ec3af0c692ad65a8851916652ac65688ad6955b2bac2718ae494fb2e5428d89e294e719f433f8b8882a3054406f814e94db07440e786ca94d719fc33d8b9a94cf05a4532850d0cd23b9a532c1690a1d05961bd8035003e2df45a9826f02ca0322531c02b0a19297e0398b0d15f62a543d88ae6886b1aec21a4a538d5a1aa45294a5d9e02305a52ac5230b5127d633d89f4949f3d0c5994a4b972e138c5c04a4394862aac30a8aac9487185c30c8b9c93f31aa430b8822892b125453e49f58cfa19fc5c549f38d26202a2eec6b50bb9279e269917a86270734189464b80e6185c54944ad8c9612b24e3c26112d12186063853c8f9b12443e6483d8822161a2e9c5d3107a2182259c6750af612ca4dac6ad0d522ad228ad0231596145456944af967612bc59749a1881a15fa454d4b3115125663478e3891771554a6c83eb1f35218645d80250ba62f0449a868f0cea21842bd8063081a2d843358951126a1a3c2e486cb12b2128c01988df2079256601289378a760322430c935004a254449a802517821a3c36585c910c2074449b48bb8ba617242c088bb022e00942e98bc10b92156c46f8667126a1a3c1a28951876a032228ec51d13a2146c5974937804a032249ac3b30c5e4302493c4110afd239681c93aa915308fc16882ae898722a426148bd917a12b23add0eb0b0e4fdc3ad48df847e417c47248bd891e123459c44b3896619aa449c667112521862c3857f0cce197c2ad8861068922ee01285c91137161c2068b4a912740042c04083a9fe00942e4915f002e020a430d05f295618fa41ec0250b92103e2078411126e15fc2ad8700904b0dfc40ec47529b92046911903e8bb318a45334219806e008c10c41a58d5a06922e9c6b50b2b16542ec85950ba6298a3f8c2010c1d1f3e24c85210ded1ece35d92ea8b4b0dfc2d2478f8786146c9d347718cee26945ef44c394d6137453644bd876603221d4c3a90756032225dc527082612f425d840b0e01104e293849b134a1c0420984c28e8f14a433280fd09791ad60128a5e8cab363c039465383b2274a28ec51d0e8d193e0e980c887f7144c1fd45af8d5a3e4a2c1c1611135157e1d18bee892b137453941a58d522eda0ccc383015614ac0d2415b8b8e4ee2032c15b03324974032436d96f24fc21b4c30b03a2073412b834480cb06640ad84950cee0db4290940b1ec213a4a18836900c9125e3379018892b06640ad836d092a3d8446f806596462c5c59089cf1612146c337806503b21ad43ca83c1145e0bac548449586da3a2c0ad436d8332056c757836c86e314bc40e436d86e2056c0cc836d0932404c24a436d96120dc41b681990abe2c5c24b8ae30cde0e2458f8a2f15222c84175851326bd157e343862927e24d3c78744978cde01945cf8ba916c6292c5588ba70c32082417585130d6a47bc3a88387126a1dd45d64495870a04621b6c37102b606645e18bab1586298c1b682eb07120ef4373878f04be09843b88c0b2666406c6044221871208821b8c15b03322c8c1b894df0d0e125c5648521248e125424c867704e21b6c0b6850f09d2455ca18847101f61c0429a87b2892f14ec6eb81cb10210dc67578370892b3b044308be686e3491c45d8af7139e2b8c58f8155092e12541b844f98a7a095224bc959178912560aa866f00ca1dbc4f3849117790dc6337806514aa290c52e8a65092219521b6ceaf16f507061cf83790d1e36dc0e0890c84cb18a49f892ed0cc6197c52783708333066459441c186da3d020ccc19903820de43e741c18332)))) (q (q (ReplayFast.packedGroup 6 0x429a2dfce4318da469c2df49719366244a482c39b20e523164329511087e3a8400088c502f63cca481c0d923be41ea462cf45087e3d1a460c035083122ce14382b29043289c2ed8ada80eb467c03a882091470fb44a589a490ef149c23e441d92e61072435cdfb087637e22c5c58b0b1a163c8c1458ba206162c886464b9cb6192c89447e1a03646ac2f447b98f7253046f6824d218d1ee687d897f215d1e3e030841885ef0af417b473f887e4482383d0ab1da60a3c87440b78e0e093405b4707a25a240c8a946138c2637fa17bc0d3049a0bdc97f807c8ca727d4482464b849a45a2309d119087e447a2f7c86b10f9171e01f803d000116fe6368e468b43134c22484432762094c86c43fd8cce0ff220ec41d22e9166610489008a831fdc3df451f8bc625c2198c66f066112be8c1910d0b1e464a20ece2b087e45f2209c4031caa368a1fdd3d71296104429390b31f6e016c46293cb01590e8618586db16c10c6633e8f8884e719f426e8904809f013c03940f385be1b22027c0f3009e09cc1d5804f06322bac28d89c881f7252c9eb942701f6040c5ec4319882204044ee83a115d109ce02791c904e603cc02786a90bba1a6c416882f11820e8418c83ab90ee2b9218cc10106310e862898aea86332bb43f68e9711662ba2139c0f3009e17748e486b307421acc7e6831915d903ce0798273009e1aa42ee8aad1b420fec1d58aea87f7185c0278a8a87572ab434d88350fca2b847418ae5139207641d543338a465372139c0f3009e2ab402786a90bba19b434d882d101e185457640f3809e47240278aeb0bba013c34d88350fca1aa42578da10c2e1a4c0798aa304e6147c4e240f38bba013c34d88350fca20b4397894b0822149c9e584130a82166419980f315cd0cce19988a281e7149c07984b51392076420e83fb15d116660278ae08a8310442938101202e42cc4ee8468895f013c35485dd095e15045ca8615170e0cd22a0c4e700c912be02786a90bba368430a8a4316da2e5434d88350fca491c28f89e289533dd45bf422f8d2e20b441787ed045d013e02780728757138c84e4367a7ae10449e583338426231218ec8311be90c6634b882d100a1fb42a88e1b075621f2164c66326760d9c364404f809e083e3f084e71e1102de7148e310bf23822051c5530b31013e19980b70a82013c33f85dd0d2e20b43e086a90a3a0cdc30b864b152a0c747f194f2809f150419980b70cea19fc16485dd0d2e20d43f2882b0eda20b43e0869305121474275834f231617841079175009e084c4559107014612bc254831916a2276c0ec909c8633395c1138319146e37044d744af9462089c59940a38d2613ac28e84af1f061d3c08380df08723fcc8be831f014636fc4bd8652841f0ffc8fa917d014653cc45e8b3f1466148c99985a081472cac58d84251665013e86785e10cea15a42c291750cca197c0c8804f244245f488381e9041e1cfc3dc86370c7a46348a782470145150619980b70cea19fc16485dd0d2e20b43bc86a90a56537436f91e50706297c18e8335092a271c253ca930a322a6218ec67f0bba1a5c41587c910661fec30b864b153a0c745484333816e19fc16485dd0d2e20d43f288330ff620b439786930822141c13983331b662aec253851b0a822cea253c9d313b62c8c4d743338822141c29386750d5219fc25383350c2e0ccc59d8a9503b23a3c2d0d40b15f50cce20885070a4e19d433f8697106a1f9441987fb105a1cbc33685410b422a645a88b450aa6124419985c68b4315140ec852f1d1e2a5ca058afc8a831044283852709322774079841d16422d445918a36883b1514383841c894f19d433f86a913a6276c2a98335139e185c2df89c30bde502c4b489ca84e71044293810129ba24fc4ee93d70c26198424e8fb7268a2ae46618d2b0d9502de05b89f3016e19fc2ee8697106a1f94139851d156e2d3c38c909d166109ce25380b70bba2d3c59e8b31091a15041398d8e8a832d3c28c8b52894f02dc33f82c90bba1aa430a83350cfe177434b882d100a20ac35485a10346125418289c7094e2a4a24acaf90a322bfa0bece8f160102de16480b702fa19fc2ee8697106e1e54354878f1562125430b92d7066e15045a7478f89a61aa433f86150aa2386c8ee833707fe4e9c28991571fa905f605b867f0592177434b882d0d5219b40be878f0caa2d3c9e089d88f1f1aa433f861515ba1e3c19b417d8bba068c0be8a9b138e2c020bec6a90c2a273419b40b78bba02dc9238996816f0b2492380b70cee1c642938e8f28162c0205bc5dd0592491c33b867f0d2e20cc3fd93cf07fe2adc2888db3222612644ee8abb01f6040c0be851b016e274a0bec4ed0a2219dc252867f0bba1a5c41b8795105a1de40be85c7a8162bfa05bc5110a3626bc2ba940b13b61bdc22a80b70c5a1a342e34abb97d2273a4cbc67f09a6137c70d8997156d137e26f8acd1851137e26f8064956f1aa430a8336939b040433f8697105a19b42a893cf07fe24fc4ee848b06662bfc2898afc91670ffc4ee441392964f2c20993548e533ec445942c9859217748e589cd15761ca433f869510561f2441987fb105a1f045868b0916162adc9094abb939a177433f91cb0d2a20cc3fd8b0d161210442838b15164628b24e6c5dd0cfe1aa44e68b111626146c30a83349573) (ReplayFast.packedGroup 6 0x3872474d2d911d20ac2460c01f11812b7656e90c4973b0424962923687a70f4c865405980b21f825cbc30f244d2e2e881848522112d8629e86c696731aec156847c95e343ac01c821311352b6e2ad8b38957319946cc89a4955b148c7484a8f8ce647aa122c5570252119412243718d560dc2544c6750d1e18a49f886b10d8e50841da83ad0a034874280853c91771a4428385e11dc622ec031929494df155ca914191832247d42bf4a3d847e3fc40c349e9881a10545b049e78ce22cc24e8ca830a3229ba193c37f064d11462128da308a21f124e1c569274e14642538209146126a651a8209152d26160aa8b4c92e714f46db442b880610aa492c5cd11dd24565aa8519166d23be24684d71351228654f82b28857109434094f3245a1f1429687fb08561b1a445c05b015920ee99b843308f9077e34781de8fc302b443b4583822e160a3a9c8f30a2623ba215c61b0855041632e91ea814b029408246d391a22202151c5270ac6102c23182a308f9175e31493f10c9e1b1a132cea700e5077e1d6892481ff025c3a940eb911a013c0db852b04ca02ac07588a10036502a075c1b704ca0e0c295888d009e1a4c2b480650bae03ac6bf86bc81d702ac1c1852b0c6e18f42f48275112a53ac07588d1043603fc0ef463381560e0c97894ea84cb15a434981b7111a013c319837d04ca4792319c9f1111618a40fd86330fc10996132865d1581119e33086650da5058633b84991076119474992c9283a058423395230d7e256a487c143027a5122400c52b06fa320c40048f59ef2403c597422d87c208b2446c1b70a560e04446920729aa36a432e892d07020574451cc2f019122360db81e3108a06dc295838107ae36a431d86c890371bdc29a480188ca3ffa3ffcb9d1a9d1bde01b8dc48da718cc8cd436d8c322ae20dbc4d9036d04b61bd8277025a02a42b1809316b22b0456541b7836e013c34985690dee52d41b6837b0da603bc1d88a8886db06dc0278271112227d440087ff0d2e20b441a883706da1f943ca820f0fc51ffe58787ff0ebe2c32400cb4515d6275c5888aff0cfe055434b92330e911bde37b88011f9a1a5a400c1b7009e20dc3ca88350fca2a3c4e18a9910361f8a37bc1b7009e09c444886191b6627d44c289e884e352d431482712a46199432f88f527e1196634985e8836f06dc26cc5d7066f15a403241b7866e19dc2939207066e36947e681b70c2a0cdc26c85270c2a1aa419a86971c3636cc41683ff093220141558e8908ae1bda26cc6a909b224545cb8a9889b3272c13089c2866f06dc30a86a90a3a0cdc4e48aad15e22baa075c52308ca48f432d86590a124f34a9181cd01d506de0db893100e50db6400866f139627244ea89db13a60c1444641b7836e3694039827106da20046d98679041e1a544168f9313862a3454b8155171506de0db8b7f00e506de0db80730a3a228c33f82711002243c26c86191365228e5458aad15be2bac30c86ad15e106de4e189cb139227444eb86190d5a06da20bc46500e2105c33288f489bb13743f1474d875a2e12321c55d17bd190680d92d915b508be336822f0c86190480c45618e9a01ca164c411114507fe0ff82c882370c3c08d42038ac2080a2b1c56312e5256624d8a3c8a2f279c40544fb8a2e13ea1ccc3a312b107060e0839886db52d41b64049835a012200ad3a500292e7621f8d48895312a46d046d384ee1b4c4a04b9784c22bfa5c5ca99152a1d7c54b44d995162a3454e8a9515260c142a784d893d327a451a498581860cd410486ab152d136633684d91309271630d8c248187030c4e2833487a7379421f90cc87370de44fb839b07a52e2604a80990a192e1e38089dc895b19b4256882d0d2a19047ee44ad8f8212b25c2c62921810d761ae8add1bd10416294801f020a077a101c30d04050c9e1d1868f064d2d9635586ad16c92e06182835a96ff0de41cf826490372a442738a9883fb0dec13b81fc8dfb083437e881a8e974b843a54b7d839a0322256c4ad101d2dee1498f0a96a718dc2359420927b18fc49e83009657094487d411b8d1e046a591c6370b7d2be604987b915f12c067f8925e801b025c0064af99d96486a006c02501260032544cac9151100360068917243512f61da84bc82370ed408d834495bb0d746fd82471c312b6e314868d02b715740ad46cf852e1b3c60c4ad797da21f2569c1f727412b36182936e936726cc6d04abba94a2c9a31ac3a50c6926ce4d98334940b134c6b949fd940a27f424889fe957308244ba4a05891e1234502488d892240921fdc88d07f52ade26a8b849563130c8344aa38c524e3c305865f0c65292e212842886e307641b8488ba34641fca3a888a93df050c0a289708c67087c4f786118c52292c9f843399e1e4d3c91b42458c22182c319948880033a8479a800081e7091419c80f295371ab43548bb8843f478410f86c894bf05c40e581cd0d95057e29d815e94974e143634393a60e0e4a521c01d139b00c420c9112938f4d3c36349c58c8625d24d9c67b0cfe292a192c30507120c924bfc51917691b764bf86dc932f425431f4987940e109450a497f92fe38cc222919492ff112c21e8e3492f722b428543fd8cd20ff2254c337095125d63378d6292cf259c4ba899b09aa261a4b9c4630c2102de05b88d4836f19fc0db42d185a2)) (q (ReplayFast.packedGroup 6 0x1794a1e903a8243037c07084ea80c3018406fc0e1220e47e4405406181c213ac09080e108ea290c09d8df508ee3b4c01e846b0a9204dc83881251fa606bc27580df0866440c03094f7174e18dc879910d112e041c3198217111d04862f394f681bf038446080df1fa610cc88180611a2a048488384eb0d0e40fc2bb86a28243132458e8443024104ce23b8ed2824347cc6fa40e1846a038488184331a2a0fb4330866907ed038611a8959220e038488091570c69038611a9107082203840908df50886019208fc44307b90386070823524c6053a070c235220e038423b846b1da64414099811f1bea3f4c22184c907bb4c8c30440e1a20e44048ab91fd01c2047c88490371fa6131c4248282846b12e4880813b1bea010c2528125026e3f4c83881af01a20f7422588f92216480499b84370f4244142f0910d0c7a024437b848321e6223c16082348c6b4804881843b163a13242628fd32212074429e43dd81a2010c03f86eb0f362874202910307ba48022b7c63b21e5147621991028a2b532440d44078dda40da19bc337080d129e95d8608892b06bc226c12f1fa5044e224844d08864404885811322050eae36290fe86ab4c643dd430983e23faa133c6871e1e4e14364400b80160d5442784a70756098437382eb04ce125417283050bce18fc30d82210aa618b455a426780160c5c1338309009e274224ac3550016129c1d582610dce0b943d8877d10121dec3f786b30a2a15446cf861b0c7e172431a856e87570c2403943558a3a129c144830903461252184c4a70512147447a880113e1002e00583aa85df499483e84a284fb47844cb400b801617242e98f211229002e177800b1e5a2452005c9150ce614748f2800b094e0a2447a884f092a1454184827d146d0c2648a800b0a321454339851d23ca125442788f5094e0a24518827d95ea0c22005cab50a2a129c14488f5138609f4039887d0fd61fd4401800a85df22fc25382890a3a23d440082ef061327c403942ef85de20b441b880500150bbe261869a80171dfc3ca851d094e0a2447a8801092a0984276884f02ee1acc4958387077a0efc1aa835905ce06b432883090bfa17fc24182ef001524ae28e84a7051223d4400849504c21acc49548bf894e0a2428e86b311ea200424a884f05d622fc4168837100a1e541de838713e201cc130892b8eea43044e28ab4917f27cc34d484f84ce213a31ac4a70512270c4b193a684cf24ac28e88f5094e0a2440089790d66158c4f085dd0522027444688bf1586257433f82611c4a18d43bc8805126e099a495c97f0a3a23d42538289100225e41c085111b52479c72585dd13420e8c49549a18a2223d47258979094e147444688bf158629ac182869713c224ac416895d070e1de4844497f8a3a14449ec4979922a25e428e495d98821464611492b8d92057c5ae48bf92fe2eba28ac963169d058e0b1895c894f1454253892b117e03ac48a48bf894e1474496830b117e14744d0826f02ba03224d0c51d07060dd40b188f4925724ac28e8e83169d258e28c8b309257146428e8e831661231e0af80c891331a7c8b148019002068a345c68b20611456339851d0a222264a1c851d2486145244cc51d0706129a427cb0b0a322c4226bc4d72a011dc69e68753a5aa22b23a3c52929b91c066ee893503fe36dc593821f068a07440f98a9f0b6d03c6332866701e1190e806869f2011177e33789e68b07085c687856b947e4cbc55040058f7a00122b1c381164907f62ab81fd0251153693284978aaa178c3448f9b12560b7c9008e2088c7179c3b443d786f20e7c8d1863f07ae16d43178b768443185c1104455884a0942205c213042200e21cecb5906ed07d61c2897d06ed03a60fa80e8850b522c31f4275934e25c44898c4f008a4da44c0425184a209d4727824f1bf509d612c824d224109468b28e1904a243e211dd0610476096412890f4847738541278df684474a6c9318584834f01b4048847f254d056e4d08b12814b0cac15a402789b2029407e8691004d03f6446804e804f029433b8027093215aca6f8e93009e03f40ad8bde81fb009ca6f80a50ad6013c24c8e930cce115407e8582804f02942c480270cca15340d3874701fa0aac1ff80a509a6226474b8072834f14a48898e0b07fe0e0c1be88c704521d4c24b40278a5215a42c4802702b6069c04b911307fe53242ef8222834f3a4c33b8bdf01d5056e205893e804f126c33480a50a5219dc2b4858907ee11a4013815b134a444c1ff84b72992069c111c8c70ea608ba0adc67701d6088c11d863721e102967b080eb0aba4f8c31393432036548c23180a512c6056c33b8e930c8502962ae8275070602943b8415b8cc2056a13fcc3b1726089c53d4245842e14ac142839d03e619d42be94dd23ca18a4122884f04fe2184366439d873a0a12229c4390b7d0a160d18284873b14ac0f9821729ba114c8d14367975210f42258dd2848b20042329017048901c6a12866700e10a8e108852705461c041b3423386f619d420b8557108209dc6d8856315962d64a12823323aa0e722a5c54b24012ed62ee86968f43169c21b44858e2a1e84266848518ca21a25d6cff103ed2eae0e281c71bad1b3e17586ce856b48dc15a8f0e9753424c2228dd095bb168456e843b1c2d2e9e31d8bbe974317344df4b9f849e) (q (ReplayFast.packedGroup 6 0x37d401480f7a4c64402014c043221a012488380050876111c88180098f42442a002c043221a001487f81b10092441c8848013220a02440308f57001237d401f80d10052077437782c50e7a25140df81cd1da640dc0bc823903790026021910d000a43fc024910903ae0184100800902fe0b144a281d102950026024910700c23d5c034800900da3f4c8818433220212ac07b420181aa15ba0bfd1090086443400290ff0362004c882809100c23d5c96387e70ed61cdc0df8ed3012601440bf817702f202b481b8289039a032416a82f521e505fe0d88013220a02443f3873702fd06fe0d880611eae06040bfc4c70add010e00290ff0362004c882809100c23d5c1668043220206fc7698045019a05fc11a81dd80ce07720bfc04322020124883820102fe37d2100c1bf1da601847ab8181019a010c880800521fe0b3430d81b1002644140488433220601b497392b1253608044c041dda4d600a20dfc043037b11dc8804043800a43fc16681b10092441c0099105012201847ab84ab008637d40de80090ece056207bc013220a0f840308f57009a10143cc879f0f2e1c4422d80f709da05dc0bc8e2d206d06f6009910501220124883800521fe06c416680431bea01847ab88311da603349ca92e68087019c22480d124d6010a002c049220e004c88280611eae06f4880804d09560f840028df508924ea4021400580c23d5c0249107037a44042559109000a443442b8a5b1da602543b380db206d00160308f57037a4404026910903a62cd487481d7058e00145288095012640dc0cf82a91da621342fb40058026441487485f9220243cc94d90ab28ae00143ae41bd846a0124883815702ff110c28e415780c23d5c23b8ed3030218d2085c84715a21d92024c10b2212004c8828049220611fc036809100c23d5c0ab910111f210f424a910b0c7a18dc879910d01aa0b0497392b1129e05664188ed282af44240858013220a012488183e308fe134c0308f5708ea11dc76980cd0302253c37c86f50e1e4a4c3cb845d02b21254097822b1fa60cec89c84cb02ae24846394159802634546fa8445221618f431b86bd07ca2354031857d0542209a085d10900c23d5c085817f1bea00fc068807f0dd64ac423b815882ff498c085c10b029f0334068831d1da5042e00991050092440c23f83e32202053c39c87170dd601847ab804d00da024403f8df5092a4b9c15c812f1fa60364085817f0126032432781cd21fe40dc1c692b882ff01847ab9101009a004c8828049220611fc1f1814f0dd601fc6fa812f1fa63b4c23e8181067614ac4338156829f1e6c0308f57009a0cda024c061240210dc25885230ada40ac2754013a66e11bc769814f20e201847ab818108d644040268013009237d447c80e0829f053c2358013028205fc99b88f882ff0184009846b1eae06f481b817f028237d4880804d01c106f6045801300c23d5c0958fd301b24ebc88481bd16ee0ae499b9103171613343d280cb07b902e643484cd0e3e1eac9bd4013829e02e483881dd2212004c0439036802702e483881dd221201847ab8181220e15dc0e880130e1e0b82009c73b002502e688380611eae02e46fa80cb037e40dc0bf82390c6506fe05c8457037e4ebc88440b9a66e18cc8819107024e3f4c21d80b887bf049c7e940b9a2060f7c0308f5709560114264853f23c602e4481453f89560114a7c87a28507482c902828283bb01847ab9107019a06cc0c0853f03ba11ac39d9101254a0a0c2a441bf9bea032c0df9104880f01847ab81c30392101c83841bfa20e37d40308f57007e3454237846d08d63b4c880844900fe03843748177030205fc3c0871520e240dc9058b771b8e3f4c15c83b9078a4eac87f8351037e0e52328d32300fd080631a809b0e0e42ac14990f3059e0a2468a863d221608049318df5088a440c8fa8ee30785080629586bd06fa11ac10046358c6a08d20abc06900c23d5c02280a10bee055c15c864f21fd18d60308f57008a0382258c78b086d0f966fa90ab21e6223c1f2432f9c5a0cbc0ba433b80c23d5c0c080451fa603640d781ad06761c3c07b894f04561bd426a8797185a188c226cf4b22050cee0308f570df2253a0d6c0611eae44e49ca87168093115c235846f035a440476986f90df64ac404580cd25261cf40249037266e0cea024c0611eae134c06d84b100923e7c244844c8677021c19d4487a2723f4a19dd10300da01847ab9109171606cc1fb92e720f60ae47e981c917c90b860308f5702f2036c88393510c6506b60308f5708de05664a78ed280272f940308f570e4a4b7c00990f316820b4c19d401380c23d5c06d81ad0e4a05642768be505c2443426390ff05b2004c8de9102802706b4046806d090e004a170c2d505c243cc26390fe8c6711ac880457783ae0184269814a8a934cdc88144c781aa4ca2252c2831fee4d421fbc4c5099a113488343dd828237d2021c043005108d69318df48277443416090f2824318f431b90f3221a0b043a240e18c12032c95f40df802a317a030c0df00c204dc83840618242037c09d8df501a20184880804301c21d3c900910311f20f7c03f819d8dd61e6c19b414f88de3b4a090c12101be04ec6fa80d1029e066c0ce9356829f018488080df027637d4021817702423b4c05086f925764bec304910b11f2) (ReplayFast.packedGroup 6 0x14ac94f847c8013003c00290710012004c882910307c601847ab81271bea04ac01f9107023e110c76980b308ee1e6c8d69100801f001483880090386440c0098061001e00a488384c5221207948fe943123f2259c5bc8035022e077c2af833d0f6500d600290710386004c8149453279900a6002907102560022007c00520e200240959103220e1314884800f1bea440c8838443000a41c400481c3008640a40029071067a00a476980930069010e88391f90a2d00d61d98a60805300148388013220a440c1f1847f0c1247f4374893909da1b143cb88d508bd003e0029071024e0026881800520e23f4c004800f09920504883400f80123f4c881800f2212001483880611eae0504883828301ed003e8818013220a0f8c23f8fd3005210c400787170f6a11742a9862309da1c743c392b10e4600240029071038e010c4a290e90096012436290ff00a240dc0b787df003e00d41bc8aca80a30ee430d8013220a01847ab8d131a2e13cc1a9933928c61a0c18d8ed30fae014404180ac809705dc033804b206d019e0bb800520e201847ab809503162dd476990f3008a033c050404b800a41c40e3894521d201847ab80d927060eaa021d103002644141f1847f1fa600a4218800f0e2e1ed422e85530c461c743c3800900c23d5c06c806d0122344c68b910d11aa18742c885ed253642ac02586d503da010c2779036809300144bb9070808701b40099105012201847ab80d907c6012c36a81e7000a41c40e3847f0f6a11742f5862309da010c87f81bb009207940308f57009649dc0bb80f480930ee41ca835103c605c2021c36b20e5003e009910522063f4c1f1847f001201847ab80d900da0014838809110d212249c59109206e43fc94d90ab0096003c22e87b70db207ac49c90e8801f025452d80131a2a17ac007402980c23d5c06c8013220a0f8c23f8d150f461e9c3da85ab08ba21a4244938b0bd6442481b90ff012a296c007c8d5032e0dac3618aba80133f4c8818013220a01847ab8df5007e00a400780092365003e014800f1bea3f4c0099105220611fc222910b00c23d5c06c800520e2004c88280911a2a11dc23a86bd00863b4c06587a5226e06ec81b90ff031a0f146e34029801e37d47e98013220a440c23f800520e213348848029084a11148fe910b09da18dc021862306aa4432014d103000a41c4009910523fa13b423b86231da6129c3db400f80c23d5c6fa803f1fa60364009910522060f8c23f800520e2440447c80b9221247f427686230f6e1e7419b40098f4e1eac2d586f3015e41ea002c02900ee00140d98013220a01847ab80b100123b4c066894f04561be437a852f2526003c89c806700923f4a004c02900ee002400281b3002644140308f570226440c0a781a700fe4a4c06f88f88227044c097407f80ee01847ab80092202013400281b3002644140a781a7254a4aec03f40b1825e004c882800922020f840308f57000a120409d8ed30226440c9ba813280ff01fc8d980b11be9044e0098d15022504ee1f0894f159e116a089d20107ea008c01a84790d7a064c089413380ee004c8828005090206cc048806d029e4b9a097c013220a002488083e1000a01847ab903709e2062439587bd046d044e176940b0159037e09783f7090d02162f284ea8053004c8828009220200140eb80611eae345488380df206e021427680291c5a05d41be933f065d021688380611eae004c88280050012440406f903709020f8401480850fb208f2042c1c90a5a004c68a84c528a6440c900843707ea516475f88e50109037e06d817909e24d446be818880ef044c03b8df5089a02c61fb800480ef002488080770896037a03bc00900ee0ae40309101000a075c0589103240200c4064813b028d02c60308f57009a02c403f86e900264414240841b12a612147e9813321e618ec2c580de8277004c88281c924aa101a089c0b100c23d5c0049101009a004c88281131fa604ec6fa814b220623e4328414b8572480421b8b1d0062112c9c9910b21fe169c166910c8277044c7e982b9001244040308f570276036c81b8095039220a48818b1d0876052a09dc1131fa604cc879813b21d20b1c43f413b82263f4c09990f305720024880800500c23d5c04b863b221a0b3487f81cf1052440c09d84a5029704bc883413b80c23d5c0bb818127663b4a099c2bf05760b0487f90e9221a025c9b9411380c23d5c89c81131bea06b40ac41138b561bbc058800922024bec06fd10b008718f431b813a8013075c030800924c6051a004cd1524c6002481b804309da38b48f281748087055c9318df501be442c004903701a2019c0099105000a12040d980910866440c089842500864b1c3ed86370c4a4432089d263001240dc0218013220a498c6fa80d100ce001424081b301221c243ee85388087072404a804281bf111428e40099bea03440308f57007e019c0048013220a001424081b3012213c42b281890e361c8437d87050e6e0ae40ed83b905d243cc31e830101be0a2404f8ed2809304bc6fa404385720322004c0611eae06040994005a21201240099105000a11fc8818483221a002488380611eae10cc88084ab0052074421b92010f421a9c01a84bf22162fac2e9811c805301840eb814a8013441c2199101088e0022002c043221a012488380050226))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c5a88aeb044e1a0c59085e7169e00ac57f869f276a2c448b387730ff615d459d41b391e600d451b8be716a21a1c0158aeb0ce62c8459d854b149506c621481ad884a2cea0d3c3350cfa2cea0cec675240d062e4aa88b9211106067d091692252396c788919f214a060444e418991922bc20bfc5971ff20f520bdce130d3e387a0bcc5e50c4e188462d863e82eb178c28385a307d6125c7ae416b89d23dda0b4cdbb087a36f20b1c43f1a950566851909b087e376a0abc0bf12e6230a0a8c02b08d1053e3558da082972d7429d8bc882673b5402794c7073e18e436640d381a6374c06a8e1881a7034c0689080825f111422591a08257420c2c041278afa0ff4205412180560e12089c285235503e6847885a81ef45c4827908b227e45443238efc81bf162c425407f96be29d42128a688057037c291800f042e5374138807f0056298c284836109fd02b68b29121201a428c8ce898b1c9d01fe00780df0a46200410b807f015a19d47638063042a00bc4bb8411068241f493185a916ba03245d9893509d603e203fc523001e037c400821729ba19d4763827124ca026417883f901ee15e42f085e700fe0c2c48c407f809e22ac03f834f16be0484113801281ef03d409781f481eb07cc07a40ad911611f2007c2710a4602b433a8ec729ba3e6407b800f02d60d84089802b09fe1422089cee3009e025444d85e716be0d3c03f8121044e00141208c67022504860278af282270d3c121824123ee156ca1387af1a56051a03fc04f147d003e29180ad0cea3b1c07b804f1dc6298c03f834f16be003c09386650cbe15640909221087200140898a3e824f3b8c29186751d8e013c03f8b5f069e16042c2840d082a10e431b8a3f022600148e68243021203041ce411384922642007c0ad0a4619d47638a6300fe3e6407d8977001d01fe2f38d970b0e199423593cc801f148c53180ad0cea3b1c07b804f1f323b8c1a78b5f022610dc03f80ad0a4619d476380f7069e003c111407f9b9a36e46b68e2702f601fa007cee30a46100421c86751d8e013c5af80df0cca197c0909221000a003c31e880b09d642143c28a26822702b477185230cea3b1c0278b5f1f32037c37081131b71048636288cc8227037c0568f990dc2373477184371c4e01fc0bc8d8719ae13ac0a840f781ee148c05681132226161c1d486372181044e1858523015a5374235840d082a044c72593cd06ca05ac7e180388227148c05694dd08d6103420a811301be1984332850306d2171422789350501044e5c48edd0a1a142401c836525a903de0568f991dc652cc2278ed51dc619d44b589350d1e061a056c52301be02b40fc81a30242044c230802b05e203dc763812b024e04cc1d48f1a826700ac1fc814b12ee11bc099414b81ee052c331868902120dda0a5d0a705a2488416f85e50c7d049e0958523015a07e4089802b08c20bc407b8ec701be0484093804f006a15aa09dc743145104ae52a80ad03f2044c015846105e20484064812b0c6e18f41d782e28267013c1a789df205a4192095c12b025f1b14528863e82573e1461b4127822602b40fc802b08c20bc4227411f8006051a089c0ad0242148c08f80c702d2044c327850c8243148c08b411f81922af406480ad03f2037c49a8c370cc607ec3438851069e1654027856b21a1045e00e94df1399044e0b48f1d14c903de35c865d06e902b60568465005614ec07b811303f630da089c097019103e608e814881ef037c056846501ea09e404b8937005503d61408fb51c1d02b606f852301ea257c35e8ec706c60d7c1b2850d279a198424c849f015a11f44bb829b0832008402b80f6815b148c06f80f512be1af41b2850d279a128424c835f1d8e1b8466b80ad004225dc07bc0f70c6e0b6c4a2828103a20d0c70840f7a79a198436440f58cb6148c53286570cba1ae404b88a281bf037c291837b0d7a53747408a6701ea09bc06440f58cba0dec560836e81bf037c1bd85230a0a1af41bd865d1dce48bc59a837481bf148c5c484170056148c1bd8c830a11033e3388ae4819729042ea8b6e817305542a281d90c9214c429983bf07820e2c14a93b6816701cc2ee8e1a816302b47db40af83b23ea434d83870f5220d2050cb79246d0216113800481074d84610407f941210944fd4077a0fe2d02036d3612161019e2ee8b4a80c324d44a890c080a324d42eb404b904a141a024c2ff06fe0e8c6db868f126a09ac94081c70e022282021c54d1dc500fe2928162806b2f9c5ce4029889247d4861401984861a34853400fa30212ba004cdff173e396a002c005001248041fa8437003244040078df500c2112c224910b220e0aac04240058012480401180611eae003c6fa800520e2345401490430c12034c76990f308f24a8c9c080ac8053004c882801922020f840308f57001e37d401f819c803310cc004400f800a41c40a09263000a41c41ef91072202003c94d90ab02b201847ab80d900d212ac009910507c2013404880350052006201ac013220a0f840308f570956013401a840901b2081c07c87130ed6048201ac0611eae0364255804d0f3e00a638880f8801f003c0308f57220e44042558013220a0f84026800520e2442c012844710623b4c20287990f3e1c54388920b18e6442481b81c712ee0e6c4d5847c801f004c00290711a2a) (ReplayFast.packedGroup 6 0x2d3c341837f0232012207cc349064d019e0338b5102aa15743139523112103be07780f882ab05545aa804f0bba01cc0338b5111e605e40c590ad169e083c30a86770d521a6c6d0882d1b661fb401586db09323a5c2cd83ff170d062e3488b551642004c479800b165e202c198869b169e20b433a85550a0e3b8c3e08db107fe27a410888af21a905e659080131d06083c5a7802700161914597415580ce2d4491884e900ce2d44590807300162cbc78a8a3702ea2d3c2ed833080cf00d451b85d516410126597840300162cec2398450806b2c840248013151e275c01a8db3168a1a1c5888b3b00ce2d3c0558b2f02320dec57f8155146e3abc3b78aea815711cc21540678092179c790858900921a1c00985e721d603cc5758a37044e2cec21b891a80932d5433d8697105a1fb400988f300923a0c1c191eb01562d3c00d82b701d6081403340498092002c5aa867b002623cc34b882d02f22d3c0c585570c521ac40d9860b0542069e2358128831723cc5aa8073009e154c5908cdb00c105e633681b70d1e24d42eb80b380e61aa475c404996aa19ec336801311e6491c0248b4f0a9e06dc76b868f126a20b4402887106f62bfc2eb8073016618541ff94c51b6627743e784570bf603f630d806080cf24d4347887d0bae01ca024cb11002628dc5aa88f310e20dec57f8323081e2bac021c63700c1004e0248b510086003c5aa8a9902f2179c5a78b21146e153c48587eb0fee004c033860b0c3603f459d4067801e2d540bc85e7169e2a6430c93a71642172432f80670026003c5aa81790bce2d3c0248b51153228dc48587f50ec618649d3804316220bac14b825f0c6e183a009c00f16aa05e42f38b4f00922d4454c8a3712161fd43a88217274e1724021943d034e2c440c5801305d6180c575825b069626420d3c049001e2d540bc943d0bce085c9d38b2116a20d340d690cc8317003c5aa81790bce2d3c0248b51153228dc48587f50ec618649d3804316220bac14b825f02ff18dc30641798086003c1a18b548093010c0078b55009205e42ae85e5127905e631380428093003c5aa8179069201220bcc00f20562d52033d25b037901260078b5502f2010e039800f16aa01245a8806715fe062c0bf866f00862d3a0c5c8f303162f045a7418b953228dc0078b550bca1a24351834916220bac2cc85db164105fe0248b51001e2d54918817f09d22cba0bfc06715fe2534575807300922d4454c800f16aa1a243548b3b091a1a140218b4f0aa220543bd88070315019e0248b5100ce2d3c28383ff001e2d542f28555025623cc771923109a61a2454c80730c2e1aa4339907d12fa499424984b30916002c7918b2e80cf068c0078b5500922d449188a9900e6185c0158db3146e306c2748b2116762cbc2ed84128093019c51b8b210baa01cc5a793a700923a9c0df8afe81fb1a042ea8dce80cf003c5aa85e70d0e28dc03985891532232421c8b210baa019c57f821f04c206b48a240678bce2c842c488c9087200d434380671daa0da429e4067946e162457593610361004e54c8a3705d6004a024ca9904c215a42a9800f16aa28dc9d385cf12162bd456b87eb1622186c3b687f702fe243457540138ad22a6451b93a7085a242a007ca9901fa2d440338013169e18640248073034e1aa42e5867b1eca0cd4102800f1b6501260338013169e06dc479862900c1004e07e8b510092155c0dd86290d622dfc1359421239a2bac51b8227002609c40d98b3b086e16ec5909211079a1094111835c8377012407e869303762d44358874d239a2bac51b834f010906ee0248067070a06ce33a862902430f2ca10404980ce03f45a8867b153201cc2ee86a90c2e012419a85111b660484a6e404981fa2d4403985530bba19d403389d70cf62a640d98b2103761a54416883300921fec0e08aeb146e2c5c59d41b38bba01cc03389d701fa2d4433d8a990366012471241b3964219d403380fd16a21a4c0e08da515d628dc93288ab10162cec2758439044e214a024c8050ef2154c30b86a90cf619b457f8049129a09841ad881f0bfe054c0aa848b08ae4f345a2406781fa2d4433d8a9900ce186430b8b4f00e618a43588a6f0aae09145a294270b0a17740dd8b2f07fe10ba033c0fd16a206cc033800b0386155ca1382450d61070e033851101fa2d4433d8a9900e617740d185530d2e2bfc416883704c220143ca85fd0c364f64588804f21820e1c60c8a3680cf03f45a8867b0386073c0338072839f155c35882450bba06ec094942707fe12b459741c381fa2d445a785cb274e030a0d9c1b3169d03f60e18b4f039e190407e41cf8ba6070c5a78a99146e4e9c30c859f0eea2c441c383ad05d61b3c57f89010ac1070e4798bc0834f177454c80730c2e1aa40d3800b1b662d3c039855115322bfc13086170a4212640e188070bfe115c3e784c116760ffc33e80b283871774039882f0fde3a5c1ff873122ad06fe0d1802b1b65012657f80491532243430d867b0ba623cc135807304c2154c2fe8807101a20bc3b186950376081436882e5068d06ee26986931072202a0d9d3a71ec900d601a81b31e4200d601a834b23f2134c01a8b210bce2d3c4798be716a21a1c59d8eaf001610ac5974035946e23cc5f38b5115d600d411381bb000906f659d800b08262cba0ddca3711e6)) (q (ReplayFast.packedGroup 6 0x1c5c94992b10e76027c17381da810305bc040808e830b3f6c0989128812314ec4fb408f8cae48f2046cb5f04fe012c2978085971e021453a408ba31e163c8bf408982961b22038c423084e2c7201fca1322f9003e045800f105a00fc03888890116003c416867f0d2e022447e85d111c10226045800f105a19fc34b85c9011216f2038c0910116003c4168789050900fe0e7867d11d5003e01f808d011e1cbc45a81970116003c0618249030a23da01fc08d0fa21cbc04881970772022c0338249007e23ac03888ec830b0df43a3408f830a09e40488089082e02363bc8091032e023404788d70e920d644698387170906163e88091036a0652048c0910116177403993ed100e20bc0a740918116065c1dc804f011206144168805051623f403980fd0122023c139428b81122f0447b42858c8223f2141c5d100c9065e142819701160a2c14a867f05050a560cb8bb501150a2e0458a2f1112227c33f942a850b022c2e9819711b6167c1078e9f11f90a0e0cb88db01160224446891d17821e2447e419791b6065c015837910e220b413cc7d1032909ae3858150832f20b40cb88050122023c486826b0b3e186c03988fd04e7154c3004195811a02440ca41978ef2023404788d31702235a0cac8e727ba23b20c2c08b0bba053e107869a8117053c46d8197116a220c0ca808d0116023c175827904e60a6435981850e661e4c96b4279832a241c0ec804884e71d843c892d6832b065442f422f8a5e13d42488681084a136c2674197832a217c0cb814f011a024404588ed11b6004c47581d9092213ea0cbc197120e06540a7885f11ae236c024837b27ce07649a6873311ce1e4c9fe822e84133a3427e8ed4832f065442f8013032e241c046808b011e4f9c936872d25320d641c3820911ce08be9f387350fd2375c29688eb09aa1512104c9071d5e234a0cbc14f11b506560ca890682bb057440c4195829e49145478687032a065c1048f0f045e181c10f426f9e0e4f842344209832e2a3c0ca8209045f11bc2fa42098d0e19cc10f8607246e074c2804197832a1a1c54786730412087c3038f0f246e065c90e4209832a09bc0438dd72262072c10483b6832b2a3c339822f032a09cc5478687011a02440479045043e0b643f88091011a023c8228a8f0d0e18a410f4273951e1a1c0468091011e09cc82293f1043d09ce547822f04df19cc0cac193032908be34386730122022c0478ee50e06087c1178dd7246e2174302895a845f1a1c0458091011e3b9410f87030ce6487416c81cb032e18a41e442098116023c1a58ede829f08240a7890711da4ed4274834d045e1f4c3e587c311d6238447384910a5e1b8c26b88f70a3e23f2117c08d01224f7427a89648413053c483867329f6217c28d8687069a496c47586a311ce23842e482710bce01cc47788f6829f01244cc40718ebe13d40a9845700e1030e26c8013041e1a6c41688370fda20143ca80c3029e1444005851304123d84075868f126a08bc130d4b50bad08be075807303be3a5c1ff822f08ae3a247f6828b0c363bb2117d1130cee1af403085b90c36255457e42098026144c005820905122374587849902c201cc74b83ff127d053e107869b105a16bc30c8da10d561aa4039814f15fa1d34075414f8c32083c6d086a900e60a240da40c3841e082406186190512053c1178da10d5206d4039422f851214440058677005617ca0a7cdb3029e2752104c88d0ba6243430d80c304d601cc354820f0d3620b44028d9f12aa097c7a08f93139617c400540c382ee06dc2e9861901860824130822f07fe174c130801304de130c6d086ab0d5a28d40158a2a84df09bc51a86ab04e628ca137c49922ae134c6d0869b0d5220d403987e5110d030e0bb81b70ba6186406182618a36004a12dc523240d09269f3885e848f2614583421ba5de0ada087c10f043508f600f8033262108e652789db015e2c5211bcca70d7908d63398687200908ae5ae9236842b1464198405d8832017415b42078d822c0a081c61310d6112422191148163149c4ac83fb0822040c8ab80b084031a3c1bd8e8d075a15cc76a81cd128a1b220fcca591382076454041c3838629120fac2471bcd07b634384f883bf01cc2ee887c83bb4ec44ca41d7806600b425d88c083370ab40cd8182839f174c34b41c18aae249a0bacf2d09d2002c2f384d302ea070451781cf0afe19944428a3b14622ecc31794c30a5e03240af8a34839f05d42698a310bce0d0c1ff8a2f091a53cc3e287bf0ff61f245148885147601cc3428bb3084a1aa42a9861b09a216742e141c189d2002c23185e7032228bc9b084d329ee050c0a28131027a07044d781d91459070e52081d9136107060ac84770382109451d41c1a14641d46e98fbd004a171c4218ba710e6420452482f682b30d9c0ac41bf8cb60fca070c03d01c106f61958308837722ac47441b5805627c20d8c1b5262906b64a5840e83430c4c3ef418b827a27ba0bcc09715f1044e08993f682ab537423c82b28097310c5cc401380922d54009806702aa05e4446804b169d05e6009806705fe23cc1a341558092004c03382ff06fe23cc438880b09d60d1c5908b511676109451b806700262bac0aa8227086e447a0aac8ab239a068207cd3611c050126009806711e62f9c5a88a37164203e457587690bce) (q (ReplayFast.packedGroup 6 0x3865718aef12222b92041c38910f2048c11d404b809e0d3c5af8005044e2bca00ac4d31eee0d3c5588015000900f602585810cbe1b2c29e81cd0079012e01f80b50012013c02d88930306037c33a907d24ca15ec1c98439011500f601f80b50012013c02a81b30b02085432f86c90d9618bc29e830103a2245c51f94f70d4204f4078889a80131da4004401596be012c1138ab7171d002606f8009101613ac00a85dd165100560048a2f00aa224c0d980df007e19d472d90db2316065407a907d05fa00541e683d110a23c4491e856302e60384440832080130ee402d80550366060c06f867503221da440584eb001211dc0f0803d0106042c325403d89d6202c0d38e5b22523c440af803d05ee18ec8b441a7804a17745ae8b5f150629d403f923b0b1a447a004c1830322016c02a81b3016a037c01f86750ac613ac23b880b001218ec085815f0bba28fa0afd1b72252470c2c98a3a8217020c194918a810717742ea8b5e801313ac405863f07ae18bc8f08083032a0022041c09d09d6202c50c8ecb20fa26bc064888109d6202c19081c90215016e2c392e50afe41f45ec805b0cca197c93280550366060c05a803f034e0914041815f1de109160648b5d0c7e0b4c3644083818e020c5e488450a76071c36484351f6d020e517804f06022ca404186a10316273a0d3c57f0cbe161c972907d17b2016c9328183087219d4332805f00aa06cc06f85bf09d653dc5d98ba7069a050c5ae81590396067c46281a7048a094421289da848b05d44dd41a793a6062c52b81d914e105e65738227167d0156931857f0cbe19d42c3857f0cca015205acf2d0169055e0ba8a32816b069c49a80df101622ec05a8157048a092c01792e5047e0e6484c8178848b268c05a824a82af199c111867511761a3c49a8669030e02d412280df1016092c04a809925ca4f340bc8157213102d634788bb01be24d433a80bf076a3b0c29d81c703a228f41a280b50cce088c143805f208d0a1e33389e90b0909ae1da8a86849724d406442458d1e00fc0f8c7271daa0eb41b48b5d218106ce0f8818311bd069e06f84ea830722945e0414da9be2e1a09bc445087a391206fc411011a037c43b8137055624fc0c141378cca12644938637138e1b2206fc8710822016401f826b070a24fc24c8f6e811b016401f86610cbe149c2088871049624fc3f0826b0709022e346868716be1a3c1a788ab01be001435f808d01150166208805929be455c4ee814d027a04dc31e8b7907b1053633a805913ba126449385870cbe017e02f8f9481cf446c39f8e0280b317c401f8f6f07f6016443b403f807e104401f86b10aae4dac2c2824525d2017c0a681b301ce09ec33085d6807f45840d386b1048a0d0414386290d62155c01f8b7f05161614a448a6f0b750a2e2359160850f4dac3148bb309d500fe544936b0c522ecc1a786b1178247340029161287a0a1c5af880b007d0a1e9b586291766202c358936b17822a248e69161287a18a42ab85eb0d260d3c7c1800522fa46342c982cb0c3e204c95d828721220c02143c557229e088c3aa8e2a84ff031c1d2862f072106ce35881b3291216ec1c2427989ce2cba0a7c5d3029d042e6508e10801f003c085425d801e1e9205ec00f017908ae007928c818b031411f4215a1320032042c08516bd04465998b03153a19c419640aba992251a014c5750a82368a000c0290156000484c8ba6805302ac0008b1f0ad2085411585cd161e2a5c10b89a9022228d43fa82eb0ea2432412e894900524c6a115cb49042b085429e8ec0842b04d410a4221860a088209ac1351d81085658f8215000226a406380ab0d0e09e41da83b10c2208ac3f5876d15d22d245878a3526662bf213ccb1f042a00044d48569042e2eac0559237086e18dc83590c921c2435c1dd8bd3084a2f32055c001163e1a1c2b493b5042e26a42d88215015602fc5d583a7179207445d383d90d3e0d240a293611f9e4322055c00112e602aa115c87d18722b544858a7881572114728822a8003000481380a10c5e03245d583a725010006547868704fe09e4000862927e2074c7874001951e27540008477163e2a3c13f8be7015610dc000811906f609e4063883109d23abc591826681570004547827f17ce1a1c2b486730156204466b40ab951e09fc13c81cb17562f9c58f8b2d042a004c58f840309c202aa10ac5db0b9a29da055c92f0156076458740aba10e1a7c84b4001951e09fc13c81cb17562f9c58f856901560a1c10a828b0002100c596428b951e0a1c3a78fb70d762e9c36982b6842b085458f428790ee13a475140ab81560a1623a9356842b28345058a0f13fe173410a41cb839607346eb40ab951e36cc547827f04f21a1c1bd8a5f07fe2eac5f38b1f0156283450785cd0ff902ae1148b1f0d0e19bc055861516c617242e686a1186228145e940ab963e47d45ea8c391866309c055842503b2136c60e88650972428213fc5690126026401294b513123a04437898f0d76146c5b1847c84f303243438c37126a07b205dc0bb1fe20a1a139c63d0561048e0918bbe84b322648b2424d800a1a7c8904249a24e531a0e7c62f039d076e8758e3d2676073e17d863e822718a4089417b82f638720cbc98305ae0a3c85f4195832a093412c9128832b2cac8b4409f801e06bc06c91390f4a) (ReplayFast.packedGroup 6 0x62c4d38c4f122626040228c8e81332e244bd406b805a00ec1a18014805b00ec142857e804b032c03a803b21d6020c00e802d006208c4062843923e6038406d80250132024c016801d012e02544a5806b19420332070c0310076238c22980db929613aa066d129236e3c448a3905d238242948df8fa1019a011416181ef0372036c0ea40cb80ea3b02045c075007643ac0458ec10481022e041834f000a020c02780751d82038203ac6df00ea14f400a833280eb00ec05c90eb11be076c00a94dd01c6020c05f853b01e2013c03a80cb0566022c32f80e4811700ec041857f23ea022c072c63b01e9032e23c94dc80eb43ac2c3847b2175005605c803b0d76076c00a85810b0e199432f8477056218ec03a80bf01e901d69b88244802b01d401d81cf002a24dc7294015802a15ec59c401580760a9c31f80e30cea15fc1e3803b054e498c21983ff00ea020c1c189770c7e0ab410980e30a5a43ac33a82890cc22ae445680e517c2002c430853d01ae18b411f811b009e032c00a8f770026044403f407580760a9c31f86c501060e0c4bb82ad0172076c35d80e321d60a2404a802d017e0304012853d0c5a1afca6f8e4b047e03dc44086650afe498c074804f29ae0d3c00a88a700ea01fc4d3891312e2313c11d88d9008a08941c4886281d300941a2868b0262259c0c040e38cd203e435d80e3017e4dc2071c0f90076199c2c082a70d7615fc235863f0d8a0ab41c180b913d200ec87586670cd2073c3ba823f010625dc2bf926307fe16042968289062a03a406b80ed01c6143c0a38149069e134c493801300fe002c088c275248222f207cc03b0cce20742bf40cb869e13ac405918916bd02e61bd803b039e02e407c86670cbe3bcc06586cb02170ec406440cb86f6032a07cc03b0afe19d423a940a81eb18fc3648a510d8d02e633a85c080ff055c009403b807602e41bd807f0c5624ca05cc03b0cea18dc090407f80fe00ec2bc921102fd00ee01d8e83010601fc2be85790bc219d405c806701f203d42919113008503e601d894b008503d6107868f0b9203d418180730472395c39480af13f903d6347866b1252010a078c68f04d502e601d82010bce01fc5948e83002624242f08b5f007615e410882130d1e10dc5a1842501720c3c1d08127169a115c11740b980d63a0c4ef89090cea22bc3358a5f048e2ae4275905880d7134c164880a8077179c041807f0bc222ac1a7800501e203e4741808300fe15f42f0803b00d62c540098aef16922c0c3bb89da80d701fc04185e11156179c1a7800500d603d4516406b810601fc109821101f2042c2f38e830b9219ec34b882d0026044441b8795106a1f943bc872f0afa00ec9b585e111560d3c002806b02460a8c5b280130f821cbc336800b101e2b7c57289c901722ba2091c227146a26bc51581d908821b5a088c4d309c6139c1648b0b145e2dcc1918ba4821701fc04185e11156179c1a780e1000903e674180f926d608ca07cc07f0bc222ac2f38083069e0014078c04f01c32d7c067caf3044e28fa065cee70a7901fe023837b03fa179c2f080830cea033c56d85851152199c32f820101c24014438834f00fe013c40580cb14362d7a067c411008e0dec93185e7010607f42f0867504020384436834f009e06ec4059057147d011e067807f051215a42f38083019e0d3c0708839101617840dd8efb008e498c1118adb0252197c5938272808f433c00281e9008e38ac82b86fc80ff179c07088391016020c1a78e830bc220c407880c7048610dc82b917d145e01fc20e8b53009d03c61a785b281c3179c07d84ea81b314ec76140cf8c7a18dc07f8060819718e41f840b98172098a04fc8310b6d02161bf8332810719d412d827f0cea481c17f837f204e24c423a80c908f22b6c12488b280f701cc54e861700f601cc35485dd041e368203dc0df001501e634785d3015d01c692380de80b71aac9c640558bce012e01f80b50012013c0d9818301be005403d807100960e1c01f800900b60ffc44981b3030602d406f800b010601543e094f3010a033c5b48aa700f22e0a042c227000a0d3c11a8a4b16350156041807100f6012c1c3803f016a0024027805b07fe015444981b303061e343d68085044e00141a7823514962a4460c8b08810b021411a809f16ce032c8e2409f877a30641728455154902165578c1916e1020e038803f016a00240278a3f01063dda03dc07100960e1c01f80b50012013c02d83ff0306037c0058b5f1eee134c03d878d010a05d453f4085962a306454e407b8f8253cc599407183062cfc00480b5030606cc01f804f010a3ddc449823529ee012c1c3805b00aa037c0058a3300e2033c5b58aa9171a01e61758617133901c658e85d50286134c09e8227085203e40c28f5f20f201c403c807b01b206bc12e82b908ee0c0476d818b013e43f2042c34f0109012e01e802b01be02d40c181b3001200fc027803d00b60ffc02a8893009628fc7bb8a33010705d4033404b809e0054005804b29ee3ddc11a8dd7027a14b429d814301e2042c04180e115cd020e91b861b0222020c581411180e6154c08885d5149644441c48afa82232bdc1108a908217042c5848b0d14962c52085cb6701962dbc5b58425049903c607880f5960a2b82078cdd70a5a002c039820702f2038411383890221)))) (q (q (ReplayFast.packedGroup 6 0x20c48f982b700a602740a2813f0122342c64a809b19ed027600d86b9056e00dc35b86751a6e340411b8c89028233bc04dc1a92739024601b81450121026694d8036812304e4657408f8cea19cc33b8090806f4eb401b83e918e100de01b808f07d210cc6a4408f8112112c1f48d590c6e0fa433b86750d6e290c04c4037806e02241f4808e806f006c33a8677013634b423b8c91006e1d2c1448293083e341a01bc01b1a5a094c01b8d06813719dc33a86b71486022422283cf1ab218dc04cc65700aa010c69e408f8ffe11242218d44808b4eb4685403780c6006c33a86b9042e4ef423b821a8037011401b80890cea19cc00d85dd104100de33a8289042e00dc14480890cea19cc31e809b011e18ec2ee8f730ad610cc7a58098811f0a2431e808e813718f404486750ce610dc2ca8d51192e20c423b816318ed00de14486750ce6026c31e80370c763dcc2ca8044811f19dc028808e806f0b3c9009337086e00dc9a182808137026c04486b7013a20ec05180ab088a498c630828f18b1011633986770c7a011204ec09b01121adc04e883b014610f4055c0ab051e248a055c63d1a1d028e683828f1a490276682828f1a45026662c844b1a090246028856a811f19d433985828113022400a80648113023c03280b51652022401e408f80ca00ec0d6805116510226035806480a30144326808900a200f40a7882d001619b4542880e8113014402c8089004b00f434980b5126a01d401289511d85022602c89d900b200a4047801309c60222047c0090bba00a45978b0b041e02ba028c69300d60144014808d8c5252d4042c5e901e9014636f8059005201940428051011300242ee801313b202bc589405180a200f40a7882d001619b40594051811218c444a802900a102260448631112a00a480d827b0bad022602c81b700ca0214004871915da05f4589405980120164075803d00d652d4014862901ea17249f880890c220b6480d8a6b0d2e20d43f286c70a5a002c52e85430025022602c803d005230dc130405980b21d34496805900524fc41da86290d8e06d429e408589ca09e2040c1a5101d016602c810502ba24b202cc66d0016053c41681a300b101fe316806080f726d406181a480b3363440780b50ca900f6004804e80531a3c01480eb0012013c01e86790cbe01ec02c8699105a1f44314860b08ae37ac033405980521a3c0048059009d01ee3478009009e01ec02cc03f00b2017a03dc68f0012013c5a3865f0cc2548c35f941c8053002c34388f10d1e2cdc03d802916b600ec0458059022500a63438a3f0d1e1a345af8b4315e600a4594407b8d0e2a84347868d16be033c51f8b430cf201ec3f787f912162d6c01f804b00e617240518b2880f71a1c55080130fa601ec4fc807280f71a1c5a1865f0c52548c3058957169901ae314803f1082017e01f803b0225016634786871276022a01ec687101500ce58080f2805b260c0cb88ff1dd5002601680830011004631b805480130164107801100f608a401685630bba002407d80b51402060c035400980b200b42b180330cea00241fd805f096a02c2004c07b005a00cc33a801100fe00f42bc800880f701640168563006619d40088379073e3e8c2da81a10d91016601f802c807b41f45d682ef116d00ce016803f002209fc331802d00f601641bc839f0b6a214401e8281006602048938ee70265016633c85dd041e1a54416802d011a002c347868d002208a402c89b280f7158c016405d9efa0172016c01100ca01ec03f888d005a2bb45ab827f048628e421b8a4b167901fe03f83470c76243203fc011017e25ca03dc02d00f618b48af407b8b3e1dd41cf802d013a16f2022c4eb190d00b632c868d005a18b43ba839f11860152016c59f0cb10046022853b00f6537c5ae820f008a01eca6f809124d2004c016890d111a004403f851b13b101fe022802d121a22345398695106a1f947f7407b808a148c016853b04e201ec521820f0c9a002c2d6888d14e619546ca407b86fe3a046d48b5d00ab2de43644011808a14ec015802d0522004402a809d0121015605582f880230a440f18381005600441ed887b16f101160228817008a1984a0e4045808a148c9038b890cae2f22022cdb7005601142928381013a36a45e440458a46011402a861b108a1b32022c02b1b6e223401681a50bba142c32a804480ab3b046db802b111a00b40a985230caa17741078a6b0d2a20b44028779034a0114329850914fa2afc4f28457159a2b642fd40458932002c254402d80aa01140168379073e26340478088805b083c2e4802d0016193404286df016a01ae4fa86530d2a20b402cc9f50cda01cc03d86170aa62a2c5468a9513d62a4a02ac085007d0116042804a805b14840ce8058802b0154022802d0aae005405c803b1cba076c31f875b0af62ce40aa4045805a197c2ab80752745005633a923d005a00ec32f85570cca020c35d837b002a2e24285818902ce3cb412a402d807643ac2bf812b017200b435d838300d6011404a807f115a4c0a03fc1cb02e10116035803b0b0200b4153857f24c60ab435d80b9025643ac1448099018a3cb47bb863f037a19d403f8c210316313c34e8143027a19ac4d38913062a01144c080d7191d0316931863f0cea19843348f9d07de1a8435183931e5a01fc0a180d7037a) (q (ReplayFast.packedGroup 6 0x179409a8775166a01841d28935069e009494d802d05620142012c62d0c7e179449a8775074a0d3c16e80c1026a2cd42f080610d1a013c01282b1037e1bdc11e80b300b9013e10b802d111e013a030c775026a18b40498be71062027403080c908de0e9416e82d926860d3c03980b7006d0276049877514a23b02041c0bd0d9101766618146806b3a2c04c80350172002201ac0890056000401a805d00e6406c07785cd0a9e020c033812d040a15c43f987c71fb2004a041c40300cd01761c385eb00b900d6012838700460dac13b80730d52066401580011d1602e447880090c2a00d4247808901060e3c0094035806a2cba041c6b50b29017601580010156008c03986a901723a2c0048dad0c2a208c3e180131b5a00247ec803596160e5c01a40258046071404c81e48047027c1bf8083004603e402e85b70dee01a4236809d268617a4012409d86fe020c17f805d0b6e0acc102821b0a8e002c0049027120a4a040f0894522be1724132405d88f20272011c54706fe0bfc041805d004611dc2d240f98a8e13aa04fd29b013d00260048b5a8117002404540cf8012033a077c00916bd03ae004856a81b7002483140d980122a6a061c00909ed02be004932e81570024508408580122422040c009133501fe0048b4280f7002458c407180122c1a035c00915e5019e0048b3680b7002445840598012233a028c0091541013e0048a26807b00244ef4037801228fa01ac0091405009e34783ad1d860da43ba830b06f648bc05c806512d6082406d816e8013009c0048693009e01ac347808c806318a4a5a80f4804f00c40138034806300242ae93e300fd009e004855d1dc6178480d812b01de4ba2012c453011100260128027001200f434786931882264c614807f0112016c61f4009801200960288071004900260288031041e00f40a7882d0fa200242ee8027248e24d401b805900ce27b44a18ba317a245dc00084bd00f303640644067804e1a3c34980af10ea281c044807f142a016e2f483190c3603d202cc027001200f450b807917b900c601880590caa01440d1803d126a053c416882f004e19b402d808100022584086405981be0142018c05101be0144004852701f1009e013827101d6009ca5a85690d261a3c44886290109009e013887100a1009e07585d3029e20b43f680731d2e0ffc0ef8205100a18540138551158e0dec01886db00a21a3c4ee849922ae0534065830d040604f409280aa8063009c1bf80eb029e01cc30a882f000219b402d8066804f0024028802702060e144384027804e03ac2e981050fda0144294805929be024c0188fb701860ffc74b88ca80b3040c013856901d601ec082865500a224d4336880f00b2043624c88c6804f52d407585690d260144314868f004e0212082c82d029e03aa081c1030ad200da081c6e501d5040621e84451bf2093c70b40fb8842108c59f4049a096012207cc03700bd03de1cf89ac81e712dc3c74007800e06a2078c0f101e613c40b440f3826e3932078ce41087a3922003c37d000d03a60ee80e901e2379c1498d6e81e303c41498d75087635c2078cde9087637b2074c0e9089210fc5bd90de81d33c1422190d905263c0a00fc021003e008c029c053062a0396251809081c7040c3dc835d15ba168421d81f48037006c1374033803600ca070c01b247902ee00d80ba8033006c00c40dd80362eb206dc01b172d035e00d8186819b006c28a40cb80362aea062c01b15a502f600d81a08167006c29a40b1803605b2055c01b067d028e00d904080df006c037409d8036481a04dc01b03ed024600d866a8117004c4ef8b0722ee2d0a034c01b0d79017e00d85f280b30004289801280a700840118566809f014401a80df006a1a4c045803b038100d6075800900a62f44004805316da19fc0448bd709ce1a6441587c9105a1f4401a8051009e0164000924703690166273852f092213d4929845726862f6a029caed0012013c2f58089006a19fc0bb805300b20e2426f869912d20c94747882d105620dc03481af0ef21db43ca835722ce0ef406e82bd03de09a406a87570eb20f9c949871b0362043405e84210f990166029800900a200d49238f611565014e33f8009006a014402782890202137c34c882d0ef21f44a5a8f611546119c22b893f08e2014c5d88aff09ea0584000405387123a3c7f283568003000402980588003000402ccb4d00be016492380710121026600d91ea811f006c8f240658036502a02fc065011e2c3c0098b4d00be14dc0478db315fa026c02780731fa2053c416880f0132185405c8b468137017c57e874d00d6026a02fc9d5169a027402f809b029e20d441b87e50f2a2c7c27387e280bf0d4402f409d811e0274027404781be011c41e409d9faa01e204dc08f006a06dc5c8409980e6185c54b4091952e030c5a3408f80ca00245a64065802a00045a34053802a2d1a01bc0370d1e1d340f84045805614f201bc035036e013c4f18b6d008a00ac09680371556291c1758b95112229ac47d404580360144293940b042d00d618b81b7162619fc18b81b7009e01141418697106e1e5441a87e513b22cf426e8034808b0c5c0db804f0c822d5a01bc5c9123e16f403285d11735006e04c805309a6011435c8037003620c404c82b7011d014e01b929b006e006c35b86750d72) (ReplayFast.packedGroup 6 0x14ec00e91a303961a1c1b48025086e29b45d582490346006c00a85df00021aac34386a109a6468c00f815b274e0f0c32a8d72803f085c48b8089003e056436e80670386377c18f8d9a803f085c48b847710b226ba008c04b000a00741d8801b00221aec8d181a3004202fc0638b7d003e4fbc445821902a20e74031847c80431b2c01480df042e007a008d1a3018e00449f7801f922e00da00ec005076218ec36680bf01ea198c063801c803700141d880c7017e006c31d80f50d9a198c00ecb7d06ee25bc03b401b933e468c0d18005049200ac04480010096030c6d6801300fe00f403d84db06e100461d880c70dfe07344a04005800a18bc1d780450d99001600280c8801f008456b400d82de4754076802c801703ac7534005800e00144cf8084800f02e41bd8e80800b025c04a80f706020074017800d043a00540424003800a001c00883390c76009434380170d4210dc00582890d46134c00180470c5e02ec0f68a6d03962eac0d580bf0036005400f8033000202240278145027a243c0ac800f0d8a00fc01c80d100921bdc1288040801f05649a984d30dba003c02b80d5057e0eec11580fb04a238346d38d8b19ea37ea007c6dd001e111421f80e7125e450482a92f51cb1003e36e815926a6094405681f9089604bc8ac8459001d00e62698001007e0344024803904a22344020c06700d6010201cc4d3003e128c01c804d03ce25b40338041808201f437586f10e821dac10680510b9a28ea028c0e704b20af4179403f80ae03c406a80e7158a36bc6e18e4f10aa082a00bc005000e18dc19c400b800a1a1c35086a3028a001434386a30d42134c0128015000e000c0238051043e00cc00885df001600043558089086e050c098813d00a605640f6801b017e072c83f80f5122e005c23c8069070a05dc02e803f0a5a074c36e806d00cf019c222843f21b901b69d3813b02b60e2438692e2807f012401f806700d707ac0f490ec8093012421f8a4c80cf436422590e080bb245c02b80d500ba03ec6f48e0d1c92116495a405d81aa4d4c00786dd0d8a03c40738ac51b5e370c42a914280af05ec70b843d1c31014e05188c108320a7c029405181ba08640c783150ace0392001c011000e00143438003175613e2001c0050006465a026c6f711a2031404d83148007001427480050d0e011c00194f5246d011e0088007000a1a1c0234003800a1a1c02686a100220294003801500a2127424d8cc300ae498c079800280af126c7a481190a4e444c7d28fb7070a12ec0cd82a525a9014602683ed000a1a1c008804d2026032c350801524c6075c6618003019a04641c2805108ee0ac2028c011000a0bec31c8266809b13a40024049888a03c201fc0d3007e03c4225812f234a13c4829403f958a29347cb8259007e190c8da905b0902013415d822c8023001434388c300220122027c0a3083101263b48004805b488c0484017833e23144d74007800a0054291811701c2148c02880050d0e01741c280170c6e2d7435086a31756072c29d850d027a11bc0034017800a2e9c02e80e100a20e1401284370112148c00b82710d0e005478780f5056a172410b806700d6122c24c83f90ea6217423e8057223a00b40a1804f00da01243dc404f842e02243c18ecb0886013c82593a6805b085c447802d00db287c5128a21071e288a035c52d070a10dc291868700da0634287846b00d6050409f86a480d701ac044406d8a7614b41c2852300da514c0438f6708fa498c08f406d8112067c287846b022a01ae10b8f4900d61a7c07480e3143101ae10b91f9111e134c1e98a530bbe002c9d3865525c5019e0c9846f014e1dc202ec68702960282028c0050a463a4402882fb0c76099a028c0050a463a4404c8687004a1b6c21c801704e200545ce80510c6e3c3c133853b12ee030402e82b1015211bc3a980b10ee10176343929b11a2047402e84990136043a02ec881023d01460128b9d0112148c04c8687002a073c35086a302d618fc0a2813d0286290c30d80c9039614ec286845708d611bc46282b1040a014402ac9bd130e0942028c0730bde00865d0810104a1005e13880050d0e025c10f8b2704da005c49b8dd6802f09c4002868701961264005821f164e09b40f98021004a07fc11a849f0942377404b8015155a099ca28801701320384083829d054a022420c86370d421a8c4b68145118a26e44db89c1137a24944df40478c22218440b403f84fa4512002c025000a4b1408488ab26c21b24014804703f50016012800500460172002c02501de001401f8629042e03ac028865f0c1650f42ca85e921c242c42c990e480a300fc012808c800b0094077807301b2154c04280cf00d601c402880db0d060c1430b8005069e01b401488f100ce015430d85fd100e2054246807e80db014401b802501de033c06f8595015e085c2f4806c80c3009402ec0ef00b70d3c0678004809f42e4764828d218900963ba802505a604d4760804f00b61b7c74080c880b71aec1538ee31592016608b853c809f1dd4422877528ea00960308775026a18b431f85c90bca178459a8009203601cc35486150aa2009443882b3001603ac4ba40258c5a18fc2f285e1001204d43ba8b35203601cc2a886a90b921aec01280c90102290ca64805b29be03fc00080590a260db2012c62d0c7e))) (q (ReplayFast.packedGroup 4 0x22006c00b00062dfc00385b5073e0de401588710052020c7d1400b800a18dc0068007218224341d6805e8013002c004400d8d761a3c00790c10d8e0ed4070853c800f009400386630d1e1a1c001803501de008c1b791cd00b5001e0068003186e001c007810b0d91003e31b8004801b001401d800d004a17a2006c00d1d5e001401d8a4300850036002803b0d763a040214005800a000c3478f13001a000400985130032001400780db000600440428073001218546d6802501de154c07e86ae8033003c0398011001218546d68005001a000435580130a2620fc3ea892d0115004604280050006003c05a8075097a3b0a007c005000652d42ec400d800a000c347800d1e260212006c005000624d403c8005097a000a002c025000a003c008868f126a02d439383ad0616176476a825703460da4006850301ad0046002802526c1003e00281cf001e19843478018801f003c0e7800706f60014012803101ea009c31d91cd060e0aba007c065000a00942928f61005208040194005811e00441bd8871000a0ec4008893b00ca11b40b280b906f6031c05f802500521b24365861b0c76071c5be8ee706e619a4188825f08f211d41f88089086e0ff4102806f1102231402a800f00e50046008816b00221a1c35186a1027a00141d880111bae) (q (ReplayFast.packedGroup 2 0x1e00280250012005c00380b50bd1002604780008007000404780028003002c001802b001e00240058687000600041d88b6080130004012800d00160424030400180020094004862927e248dc32f80ef0c16115c0448013045e01fa004c007000a172400880290d0e037c0044011801e1b22004c0730156) (ReplayFast.packedGroup 0 0x18005000e0054000852b0c6e010c78780bf00b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36949 : (runProg 6 (evenMask 217) (s36949,get4 s36949 0) p36949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h102 h104 h107 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z7268,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5014 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,(R (R Z5687 u100 100) u112 112),Z1714,Z1714⟩,⟨Z2745,Z6815,Z2745,Z2745⟩⟩,⟨⟨Z164,(R (R (R Z4126 u26 26) u84 84) u90 90),Z7437,Z164⟩,⟨Z1072,(R (R Z5174 u84 84) u112 112),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6034,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4298 u26 26) u90 90),(R Z7589 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5334 u26 26) u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2332,(R Z6362 u28 28),Z2332,Z2332⟩,⟨Z3384,Z7007,Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z4602 u107 107),(R Z7752 u28 28),Z663⟩,⟨(R u126 Z1542 126),Z5468,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u118 118),Z6733,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3606,(R Z7131 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,Z7300,(R u65 Z22 65)⟩,⟨Z918,(R (R Z5066 u84 84) u112 112),Z918,Z918⟩,⟨Z1770,(R Z5772 u112 112),Z1770,Z1770⟩,⟨(R Z2848 u56 56),Z6838,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4164 u84 84) u112 112),Z7470,(R Z269 u38 38)⟩,⟨Z1107,(R (R Z5206 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3118 u128 128),Z6924,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4350,Z7616,(R u76 Z574 76)⟩,⟨Z1361,(R (R (R (R Z5356 u26 26) u90 90) u100 100) u112 112),Z1361,Z1361⟩,⟨(R u126 Z2380 126),Z6446,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7047,Z3441,Z3441⟩⟩,⟨⟨Z700,Z4680,Z7797,Z700⟩,⟨Z1585,(R Z5514 u112 112),Z1585,Z1585⟩,⟨Z2642,Z6753,Z2642,Z2642⟩,⟨Z3642,Z7168,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7334,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5089 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1826,(R Z5839 u112 112),Z1826,Z1826⟩,⟨(R u57 Z2938 57),Z6857,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4216,Z7513,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5251 u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨(R u127 Z3255 127),Z6947,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4434 u107 107),Z7665,(R u76 Z590 76)⟩,⟨Z1391,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨Z2467,Z6587,Z2467,Z2467⟩,⟨Z3489,(R Z7072 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R Z4917 u84 84),Z7849,(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5591 u100 100) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6775,Z2662,Z2662⟩,⟨Z3708,Z7200,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4060 u26 26) u90 90),Z7399,(R u65 Z70 65)⟩,⟨Z1032,(R (R (R Z5131 u84 84) u100 100) u112 112),Z1032,Z1032⟩,⟨(R u102 Z1902 102),Z5982,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4267 u26 26) u90 90) u100 100),Z7550,(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z6258,Z2253,Z2253⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z632,(R Z4508 u100 100),Z7711,Z632⟩,⟨Z1476,(R (R Z5413 u26 26) u90 90),Z1476,Z1476⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z7106,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z790 76),(R Z4954 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1666 1),(R Z5664 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2693 120),Z6794,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3759,Z7231,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3806,Z7274,(R u1 Z9 1)⟩,⟨Z877,(R Z5027 u107 107),Z877,Z877⟩,⟨(R Z1737 u38 38),(R Z5693 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,(R Z6819 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z194,(R Z4131 u84 84),(R Z7446 u28 28),Z194⟩,⟨Z1076,(R Z5188 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z6907 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4308 u26 26) u90 90),(R Z7594 u28 28),Z493⟩,⟨(R u57 Z1254 57),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u125 125),Z6378,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨Z679,(R Z4624 u112 112),(R Z7757 u28 28),Z679⟩,⟨Z1554,(R Z5475 u107 107),Z1554,Z1554⟩,⟨Z2613,Z6740,Z2613,Z2613⟩,⟨Z3613,Z7145,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7308,(R u65 Z26 65)⟩,⟨Z928,(R (R (R Z5073 u26 26) u84 84) u90 90),Z928,Z928⟩,⟨Z1787,(R (R Z5796 u107 107) u112 112),Z1787,Z1787⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6842 u28 28),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4172 u84 84),Z7490,(R u102 Z292 102)⟩,⟨Z1114,(R Z5213 u107 107),Z1114,Z1114⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6932,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),Z4372,Z7628,(R u76 Z578 76)⟩,⟨Z1370,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1370,Z1370⟩,⟨(R u126 Z2393 126),Z6486,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7055,Z3447,Z3447⟩⟩,⟨⟨Z704,Z4702,Z7806,Z704⟩,⟨Z1590,(R (R Z5525 u100 100) u112 112),Z1590,Z1590⟩,⟨Z2646,Z6758,Z2646,Z2646⟩,⟨Z3649,Z7174,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7346,(R u1 Z42 1)⟩,⟨Z973,(R Z5102 u84 84),Z973,Z973⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨(R u57 Z2942 57),Z6863,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4238,Z7520,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u7 Z1146 7),(R Z5256 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6952,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4462,(R Z7689 u28 28),(R u76 Z594 76)⟩,⟨Z1427,(R (R Z5392 u26 26) u90 90),Z1427,Z1427⟩,⟨(R (R Z2479 u40 40) u64 64),Z6614,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3501,Z7076,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4937 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5609,Z1638,Z1638⟩,⟨Z2666,Z6781,Z2666,Z2666⟩,⟨Z3716,Z7207,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,Z7404,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5136 u84 84) u100 100),Z1046,Z1046⟩,⟨(R Z1923 u103 103),Z6001,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7568 u28 28),(R u65 Z427 65)⟩,⟨Z1187,(R (R Z5319 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u76 Z2284 76),Z6294,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩,⟨⟨Z641,Z4560,Z7728,Z641⟩,⟨Z1485,Z5433,Z1485,Z1485⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3547,Z7110,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z4981,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1678 1),(R Z5668 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6799,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3764,Z7244,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3820,Z7288,(R u1 Z14 1)⟩,⟨Z897,Z5034,Z897,Z897⟩,⟨(R u102 Z1755 102),(R Z5700 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6825,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4144 u84 84) u100 100),Z7459,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1083,Z1083⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6915,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4330,Z7603,(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),(R (R (R Z5345 u26 26) u90 90) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,Z6398,Z2348,Z2348⟩,⟨Z3417,Z7032,Z3417,Z3417⟩⟩,⟨⟨Z684,Z4642,(R Z7767 u28 28),Z684⟩,⟨Z1565,Z5482,Z1565,Z1565⟩,⟨Z2630,Z6745,Z2630,Z2630⟩,⟨Z3617,Z7151,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7313,(R u65 Z30 65)⟩,⟨Z940,(R (R (R Z5078 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1791,(R Z5818 u112 112),Z1791,Z1791⟩,⟨(R u127 Z2862 127),(R Z6847 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4184 u84 84),Z7499,(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R Z5223 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2162,Z6158,Z2162,Z2162⟩,⟨(R u62 Z3182 62),(R Z6936 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4388 u107 107),Z7636,(R u76 Z582 76)⟩,⟨Z1375,(R (R Z5376 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2403,(R Z6538 u28 28),Z2403,Z2403⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z713 7),(R Z4906 u84 84),Z7817,(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z5553 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2651,Z6763,Z2651,Z2651⟩,⟨Z3658,Z7181,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3903 u84 84),(R Z7361 u28 28),(R u65 Z62 65)⟩,⟨Z980,(R Z5109 u84 84),Z980,Z980⟩,⟨Z1842,Z5966,Z1842,Z1842⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4254 u26 26) u90 90),(R Z7529 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5279 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨Z3317,Z6960,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z598 76),(R Z4484 u100 100),(R Z7695 u28 28),(R u76 Z598 76)⟩,⟨Z1447,(R (R (R Z5398 u26 26) u90 90) u112 112),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6646,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,Z7087,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4942 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5619 u107 107),Z1649,Z1649⟩,⟨Z2674,Z6785,Z2674,Z2674⟩,⟨Z3735,Z7216,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4096 u112 112),(R Z7413 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R (R Z5158 u84 84) u107 107) u112 112),Z1053,Z1053⟩,⟨(R u102 Z1957 102),Z6014,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6892,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R (R (R Z4286 u26 26) u90 90) u112 112),Z7577,Z436⟩,⟨Z1203,(R (R Z5323 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2310,Z6314,Z2310,Z2310⟩,⟨Z3357,Z6985,Z3357,Z3357⟩⟩,⟨⟨Z649,Z4576,(R Z7739 u28 28),Z649⟩,⟨(R Z1496 u125 125),Z5441,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2584,Z6724,Z2584,Z2584⟩,⟨Z3575,Z7120,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4994 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R Z5674 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2725,Z6806,Z2725,Z2725⟩,⟨Z3780,(R Z7251 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7295,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1762 u100 100),(R Z5759 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2790 62),Z6832,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4158 u84 84),Z7465,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5201 u26 26) u90 90) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2115 121),Z6098,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6920,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4340,Z7608,(R u76 Z525 76)⟩,⟨Z1352,(R (R Z5350 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u62 Z2360 62),Z6418,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7041,Z3425,Z3425⟩⟩,⟨⟨Z692,(R Z4667 u112 112),Z7774,Z692⟩,⟨Z1580,(R Z5492 u112 112),Z1580,Z1580⟩,⟨Z2637,Z6749,Z2637,Z2637⟩,⟨Z3632,Z7157,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7324,(R u65 Z34 65)⟩,⟨Z956,(R (R (R Z5082 u26 26) u84 84) u90 90),Z956,Z956⟩,⟨(R (R Z1817 u103 103) u107 107),Z5828,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2911 120),Z6852,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4196,Z7505,(R u7 Z315 7)⟩,⟨Z1129,(R Z5238 u107 107),Z1129,Z1129⟩,⟨Z2177,Z6174,Z2177,Z2177⟩,⟨(R u126 Z3206 126),Z6940,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4404,(R Z7646 u28 28),(R u76 Z586 76)⟩,⟨Z1384,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1384,Z1384⟩,⟨(R Z2427 u63 63),(R Z6558 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3470,Z7068,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4912 u84 84) u107 107),Z7829,(R u7 Z720 7)⟩,⟨Z1606,Z5582,Z1606,Z1606⟩,⟨Z2658,(R Z6769 u28 28),Z2658,Z2658⟩,⟨Z3666,Z7193,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u84 84),Z7379,(R u65 Z66 65)⟩,⟨Z989,(R Z5123 u84 84),Z989,Z989⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R u121 Z2951 121),Z6878,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4260 u26 26) u90 90),Z7539,(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6242,Z2245,Z2245⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4492 u100 100),Z7705,Z621⟩,⟨(R Z1471 u30 30),(R (R Z5404 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2541 121),Z6694,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7099,Z3522,Z3522⟩⟩,⟨⟨Z774,(R (R Z4946 u26 26) u90 90),Z774,Z774⟩,⟨(R Z1657 u128 128),(R Z5634 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2681,Z6790,Z2681,Z2681⟩,⟨Z3752,Z7223,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z157,Z4104,Z7421,Z157⟩,⟨Z1060,(R Z5168 u84 84),Z1060,Z1060⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6026,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4292 u26 26) u90 90),Z7581,(R (R Z464 u12 12) u26 26)⟩,⟨Z1210,(R (R Z5330 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨Z3375,(R Z6994 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4592 u107 107),(R Z7747 u28 28),Z653⟩,⟨(R u126 Z1530 126),(R (R Z5447 u100 100) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2590,Z6729,Z2590,Z2590⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R Z4998 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5681 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6810,Z2735,Z2735⟩,⟨Z3787,Z7257,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7270,(R u1 Z5 1)⟩,⟨Z859,Z5019,Z859,Z859⟩,⟨Z1726,(R (R Z5688 u100 100) u112 112),Z1726,Z1726⟩,⟨Z2757,Z6816,Z2757,Z2757⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4127 u26 26) u84 84) u90 90),Z7440,(R Z165 u12 12)⟩,⟨Z1073,(R (R Z5176 u84 84) u112 112),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z6038,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6902,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4300 u26 26) u90 90),(R Z7590 u28 28),(R u76 Z481 76)⟩,⟨Z1235,(R (R Z5335 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨(R Z675 u30 30),(R Z4608 u107 107),(R Z7753 u28 28),(R Z675 u30 30)⟩,⟨(R u126 Z1546 126),Z5469,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,Z6735,Z2610,Z2610⟩,⟨Z3608,(R Z7133 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,Z7303,(R u65 Z23 65)⟩,⟨Z919,(R Z5067 u84 84),Z919,Z919⟩,⟨Z1771,Z5775,Z1771,Z1771⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6839 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4166 u84 84),Z7472,(R Z270 u38 38)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R Z2131 u107 107),Z6118,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3119 u128 128),Z6925,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4356,Z7621,(R u76 Z575 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5357 u26 26) u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6462,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3443,Z7051,Z3443,Z3443⟩⟩,⟨⟨Z701,Z4688,Z7799,Z701⟩,⟨(R u127 Z1586 127),Z5515,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2643,(R Z6754 u28 28),Z2643,Z2643⟩,⟨Z3644,Z7169,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7336,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5090 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R Z5845 u112 112),Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6859,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4224,Z7514,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z6194 u28 28),Z2188,Z2188⟩,⟨(R u127 Z3256 127),Z6948,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4448,Z7669,(R u76 Z591 76)⟩,⟨Z1392,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1392,Z1392⟩,⟨(R (R Z2475 u40 40) u64 64),Z6594,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3495,Z7073,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4921 u26 26) u90 90),Z7851,(R u71 Z736 71)⟩,⟨Z1633,(R Z5592 u100 100),Z1633,Z1633⟩,⟨Z2663,Z6777,Z2663,Z2663⟩,⟨Z3710,Z7202,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,Z7400,(R u65 Z71 65)⟩,⟨Z1036,(R (R Z5132 u84 84) u100 100),Z1036,Z1036⟩,⟨(R u102 Z1903 102),(R Z5990 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4268 u26 26) u90 90) u100 100),Z7562,(R u65 Z421 65)⟩,⟨Z1177,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1177,Z1177⟩,⟨Z2254,Z6262,Z2254,Z2254⟩,⟨Z3337,Z6975,Z3337,Z3337⟩⟩,⟨⟨Z635,(R Z4554 u107 107),Z7714,Z635⟩,⟨Z1478,(R Z5419 u100 100),Z1478,Z1478⟩,⟨(R u121 Z2550 121),Z6716,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,Z7107,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z796 76),Z4960,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1672 1),(R (R Z5665 u100 100) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6795,Z2694,Z2694⟩,⟨Z3760,(R Z7238 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,Z7275,(R u1 Z11 1)⟩,⟨(R Z885 u26 26),(R Z5029 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1743 102),(R Z5694 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6820,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4132 u84 84),(R Z7451 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5193 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6909,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4316,(R Z7595 u28 28),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5342 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2344 u125 125),Z6386,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩,⟨⟨Z680,Z4626,(R Z7764 u28 28),Z680⟩,⟨Z1555,(R Z5476 u107 107),Z1555,Z1555⟩,⟨Z2619,Z6741,Z2619,Z2619⟩,⟨Z3614,Z7146,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7309,(R u65 Z27 65)⟩,⟨Z932,(R (R (R Z5074 u26 26) u84 84) u90 90),Z932,Z932⟩,⟨Z1788,(R (R Z5797 u107 107) u112 112),Z1788,Z1788⟩,⟨(R u120 Z2855 120),(R Z6844 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4174 u84 84),(R Z7491 u28 28),(R u102 Z293 102)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6933,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4374 u100 100),Z7629,(R u76 Z579 76)⟩,⟨Z1372,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6502,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3449,Z7056,Z3449,Z3449⟩⟩,⟨⟨Z705,Z4704,Z7813,Z705⟩,⟨Z1591,(R Z5526 u100 100),Z1591,Z1591⟩,⟨Z2647,Z6760,Z2647,Z2647⟩,⟨Z3651,Z7176,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7355 u28 28),(R u1 Z43 1)⟩,⟨Z974,(R (R Z5103 u84 84) u100 100),Z974,Z974⟩,⟨Z1834,Z5958,Z1834,Z1834⟩,⟨(R u57 Z2943 57),Z6865,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4240,(R Z7523 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5269,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6955,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4464,(R Z7690 u28 28),(R u76 Z595 76)⟩,⟨(R u76 Z1430 76),(R (R Z5393 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6622,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3503,Z7078,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4938 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z5610 u112 112),Z1640,Z1640⟩,⟨Z2668,Z6782,Z2668,Z2668⟩,⟨Z3719,Z7208,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4086 u107 107),Z7409,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5148 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6002,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4279 u26 26) u90 90) u107 107),Z7569,(R u65 Z428 65)⟩,⟨Z1193,(R (R (R Z5320 u26 26) u90 90) u112 112),Z1193,Z1193⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6298,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z4562 u112 112),Z7729,Z644⟩,⟨Z1487,(R Z5434 u107 107),Z1487,Z1487⟩,⟨Z2576,Z6720,Z2576,Z2576⟩,⟨Z3550,Z7114,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4984 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5670 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z6800,Z2719,Z2719⟩,⟨Z3775,Z7246,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z7289,(R u1 Z15 1)⟩,⟨Z909,(R Z5040 u112 112),Z909,Z909⟩,⟨(R u102 Z1756 102),(R Z5703 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2771 u125 125),(R Z6829 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),Z7461,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5198 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6075,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨Z519,Z4332,Z7604,Z519⟩,⟨(R u121 Z1280 121),(R (R Z5346 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),(R Z6409 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3418,Z7034,Z3418,Z3418⟩⟩,⟨⟨Z686,(R Z4652 u112 112),(R Z7768 u28 28),Z686⟩,⟨Z1574,Z5486,Z1574,Z1574⟩,⟨Z2632,Z6746,Z2632,Z2632⟩,⟨Z3618,Z7152,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z7318,(R u65 Z31 65)⟩,⟨Z941,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z941,Z941⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5819 u112 112),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u127 Z2866 127),Z6848,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4190 u26 26) u90 90),Z7501,(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),Z5229,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2164,Z6162,Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6937,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z583 76),Z4392,Z7639,(R u76 Z583 76)⟩,⟨Z1376,(R (R Z5377 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2405,(R Z6542 u28 28),Z2405,Z2405⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z4907 u84 84),Z7819,(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z5562,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2655,Z6764,Z2655,Z2655⟩,⟨Z3661,Z7188,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3939 u107 107),Z7370,(R u65 Z63 65)⟩,⟨Z982,(R Z5111 u84 84),Z982,Z982⟩,⟨(R Z1843 u40 40),Z5969,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2947 57),Z6870,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4255 u26 26) u90 90),(R Z7530 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5285 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6230,Z2242,Z2242⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4486 u100 100) u112 112),(R Z7696 u28 28),Z599⟩,⟨Z1461,(R (R (R Z5399 u26 26) u90 90) u112 112),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6650,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7095,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u128 128),Z5627,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2675,Z6786,Z2675,Z2675⟩,⟨Z3737,(R Z7217 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,Z7415,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5159 u84 84) u107 107),Z1054,Z1054⟩,⟨(R u102 Z1959 102),Z6015,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6893,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4288 u26 26) u90 90) u112 112),(R Z7578 u28 28),Z440⟩,⟨(R Z1205 u56 56),(R (R Z5325 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2313,Z6318,Z2313,Z2313⟩,⟨Z3359,Z6988,Z3359,Z3359⟩⟩,⟨⟨Z650,Z4582,(R Z7741 u28 28),Z650⟩,⟨(R Z1497 u125 125),(R Z5444 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,⟨Z3577,Z7121,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4995 u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2726,Z6807,Z2726,Z2726⟩,⟨Z3782,(R Z7253 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7297 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5059 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,(R Z5761 u112 112),Z1765,Z1765⟩,⟨Z2825,Z6833,Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4160 u84 84),Z7466,Z247⟩,⟨Z1103,(R (R Z5202 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6102,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6921,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z531,(R Z4342 u112 112),Z7610,Z531⟩,⟨Z1353,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1353,Z1353⟩,⟨(R u62 Z2364 62),Z6422,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z7043 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z4668 u112 112),Z7778,Z695⟩,⟨Z1581,Z5494,Z1581,Z1581⟩,⟨Z2638,Z6750,Z2638,Z2638⟩,⟨Z3633,Z7159,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7325,Z35⟩,⟨Z958,(R (R (R Z5083 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1820,Z5830,Z1820,Z1820⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6854,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4200,Z7508,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6178,Z2183,Z2183⟩,⟨(R u126 Z3209 126),Z6942,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4408,(R Z7648 u28 28),(R u76 Z587 76)⟩,⟨Z1387,(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),Z1387,Z1387⟩,⟨(R u127 Z2443 127),(R Z6562 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z7069,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4914 u84 84) u112 112),Z7830,(R u7 Z722 7)⟩,⟨Z1614,(R Z5588 u100 100),Z1614,Z1614⟩,⟨Z2659,Z6771,Z2659,Z2659⟩,⟨Z3668,Z7194,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z7381,(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R (R Z5128 u84 84) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1893 u38 38),Z5977,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),Z6879,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4263 u26 26) u90 90),Z7542,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z6245,Z2247,Z2247⟩,⟨Z3322,Z6969,Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z4494 u100 100),Z7706,Z625⟩,⟨(R Z1472 u30 30),(R (R Z5406 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),Z6710,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4947 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1658 u128 128),Z5638,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2682,Z6791,Z2682,Z2682⟩,⟨Z3756,Z7225,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,Z4108,Z7427,Z160⟩,⟨Z1064,(R Z5170 u84 84),Z1064,Z1064⟩,⟨(R u102 Z1968 102),Z6029,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4294 u26 26) u90 90),Z7584,(R u76 Z470 76)⟩,⟨(R u120 Z1212 120),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2320,Z6350,Z2320,Z2320⟩,⟨Z3376,(R Z6997 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z4594 u107 107) u112 112),(R Z7748 u28 28),Z654⟩,⟨(R u126 Z1535 126),(R Z5448 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,Z6730,Z2596,Z2596⟩,⟨Z3593,Z7127,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R Z5000 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5682 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,Z6811,Z2740,Z2740⟩,⟨Z3789,Z7258,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7271,(R u1 Z6 1)⟩,⟨Z864,(R Z5021 u107 107),Z864,Z864⟩,⟨(R Z1734 u38 38),(R (R Z5689 u100 100) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,Z6817,Z2758,Z2758⟩⟩,⟨⟨(R Z166 u12 12),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7442,(R Z166 u12 12)⟩,⟨Z1074,(R Z5178 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z6042,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6903,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,(R (R Z4306 u26 26) u90 90),(R Z7591 u28 28),Z484⟩,⟨(R u57 Z1248 57),(R (R Z5336 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3386,Z7012,Z3386,Z3386⟩⟩,⟨⟨(R Z676 u30 30),(R Z4614 u107 107),(R Z7755 u28 28),(R Z676 u30 30)⟩,⟨(R Z1547 u90 90),Z5471,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2611 u118 118),Z6737,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3609,(R Z7135 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,Z7305,(R u65 Z24 65)⟩,⟨Z922,(R Z5069 u84 84),Z922,Z922⟩,⟨Z1773,(R Z5790 u107 107),Z1773,Z1773⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6840 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z290,(R Z4168 u84 84),Z7484,Z290⟩,⟨Z1110,(R Z5210 u100 100),Z1110,Z1110⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6926,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4362,Z7622,(R u76 Z576 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),Z6466,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7052,Z3445,Z3445⟩⟩,⟨⟨Z702,Z4694,Z7800,Z702⟩,⟨(R u127 Z1588 127),(R Z5522 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2644,Z6756,Z2644,Z2644⟩,⟨Z3645,Z7172,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7337,(R u1 Z40 1)⟩,⟨Z969,(R (R Z5095 u84 84) u112 112),Z969,Z969⟩,⟨Z1828,Z5858,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z6860,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4228 u112 112),Z7515,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5253 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6198,Z2194,Z2194⟩,⟨(R u127 Z3257 127),(R Z6949 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4450,Z7671,(R u76 Z592 76)⟩,⟨Z1393,(R (R (R Z5390 u26 26) u90 90) u112 112),Z1393,Z1393⟩,⟨(R Z2477 u64 64),Z6602,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,Z7074,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4922,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R Z5593 u100 100),Z1635,Z1635⟩,⟨Z2664,Z6779,Z2664,Z2664⟩,⟨Z3712,Z7203,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4068,(R Z7401 u28 28),Z88⟩,⟨Z1041,(R (R Z5133 u84 84) u100 100),Z1041,Z1041⟩,⟨(R u102 Z1905 102),Z5995,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4274 u26 26) u90 90),Z7566,(R u65 Z422 65)⟩,⟨Z1182,(R (R Z5317 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2256,Z6278,Z2256,Z2256⟩,⟨Z3339,Z6976,Z3339,Z3339⟩⟩,⟨⟨Z637,(R Z4555 u107 107),Z7716,Z637⟩,⟨Z1481,Z5423,Z1481,Z1481⟩,⟨(R u121 Z2551 121),Z6717,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,(R Z7108 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z4973,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u1 Z1674 1),(R Z5666 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2697 120),(R Z6796 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3762,Z7240,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,Z7276,(R u1 Z12 1)⟩,⟨Z887,Z5031,Z887,Z887⟩,⟨(R u102 Z1744 102),(R Z5696 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6822,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),Z7453,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5194 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6910,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4322 u100 100),(R Z7596 u28 28),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),Z6390,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z7020,Z3413,Z3413⟩⟩,⟨⟨Z681,Z4628,(R Z7765 u28 28),Z681⟩,⟨Z1558,(R Z5477 u107 107),Z1558,Z1558⟩,⟨Z2620,Z6742,Z2620,Z2620⟩,⟨Z3615,Z7148,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7310 u28 28),(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z5075 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1789,(R (R Z5800 u107 107) u112 112),Z1789,Z1789⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6845 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4176 u84 84),Z7494,(R Z294 u72 72)⟩,⟨Z1119,Z5218,Z1119,Z1119⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6934,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4384,(R Z7633 u28 28),(R u76 Z580 76)⟩,⟨Z1373,(R (R Z5374 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2401,Z6506,Z2401,Z2401⟩,⟨Z3451,Z7057,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),Z4716,Z7814,(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),(R Z5527 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2648,Z6761,Z2648,Z2648⟩,⟨Z3653,Z7179,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R Z7356 u28 28),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5106 u84 84) u107 107),Z976,Z976⟩,⟨Z1838,Z5962,Z1838,Z1838⟩,⟨(R u57 Z2944 57),Z6866,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R Z7524 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5270 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6218,Z2207,Z2207⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6957,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4474 u100 100),(R Z7691 u28 28),(R u76 Z596 76)⟩,⟨(R u76 Z1439 76),(R (R Z5395 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,Z6626,Z2507,Z2507⟩,⟨Z3505,Z7080,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4939 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5617 u107 107),Z1643,Z1643⟩,⟨Z2669,(R Z6783 u28 28),Z2669,Z2669⟩,⟨Z3722,Z7211,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,Z7411,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,(R (R Z5150 u84 84) u112 112),Z1050,Z1050⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6006,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6890,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4283 u26 26) u90 90),Z7571,(R u65 Z430 65)⟩,⟨Z1194,(R (R Z5321 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3353,Z6983,Z3353,Z3353⟩⟩,⟨⟨Z646,(R Z4564 u112 112),(R Z7734 u28 28),Z646⟩,⟨Z1490,Z5437,Z1490,Z1490⟩,⟨Z2581,(R Z6721 u28 28),Z2581,Z2581⟩,⟨Z3572,Z7116,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z819 1),Z4985,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z6802,Z2722,Z2722⟩,⟨Z3776,(R Z7249 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7293,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5042,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1757 102),(R (R Z5754 u107 107) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 Z2777 62),Z6830,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4152 u84 84),Z7462,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1092,Z1092⟩,⟨(R u57 Z2100 57),Z6086,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),Z6918,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4334 u107 107),Z7605,(R u76 Z520 76)⟩,⟨(R Z1282 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2354 62),(R Z6410 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,Z7037,Z3422,Z3422⟩⟩,⟨⟨Z687,(R Z4654 u112 112),Z7769,Z687⟩,⟨(R Z1577 u63 63),(R Z5488 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2634,Z6747,Z2634,Z2634⟩,⟨Z3619,Z7154,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7320,(R u65 Z32 65)⟩,⟨Z942,(R (R (R Z5080 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5821 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 Z2869 127),Z6849,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4191 u26 26) u90 90),(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨(R Z1127 u118 118),Z5231,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2166,Z6166,Z2166,Z2166⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6938,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4396 u112 112),Z7641,(R u76 Z584 76)⟩,⟨Z1377,(R (R Z5378 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2412,(R Z6546 u28 28),Z2412,Z2412⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4909 u84 84) u100 100),Z7821,(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),(R Z5566 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2656,Z6766,Z2656,Z2656⟩,⟨Z3663,Z7189,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3947 u112 112),Z7375,(R u65 Z64 65)⟩,⟨Z983,(R (R Z5115 u84 84) u100 100),Z983,Z983⟩,⟨(R Z1844 u40 40),Z5970,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2948 57),Z6872,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4256 u26 26) u90 90),Z7532,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5288,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,⟨Z3319,Z6963,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4488 u100 100) u112 112),Z7698,Z609⟩,⟨(R Z1469 u30 30),(R (R (R Z5401 u26 26) u90 90) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),Z6666,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7096,Z3519,Z3519⟩⟩,⟨⟨Z754,(R (R Z4944 u26 26) u90 90),Z754,Z754⟩,⟨(R Z1655 u128 128),Z5628,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2676,Z6787,Z2676,Z2676⟩,⟨Z3739,Z7219,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,Z7416,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z5163 u84 84) u107 107),Z1056,Z1056⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6018,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6894,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4290 u26 26) u90 90),Z7579,(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1206 u56 56),(R (R Z5327 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2316,Z6322,Z2316,Z2316⟩,⟨Z3372,Z6989,Z3372,Z3372⟩⟩,⟨⟨Z651,Z4584,(R Z7744 u28 28),Z651⟩,⟨(R Z1498 u125 125),(R (R Z5445 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2586,Z6727,Z2586,Z2586⟩,⟨Z3579,Z7122,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R Z4996 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2729,(R Z6808 u28 28),Z2729,Z2729⟩,⟨Z3783,(R Z7255 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z7298,(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5061 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1767,Z5764,Z1767,Z1767⟩,⟨Z2838,Z6835,Z2838,Z2838⟩⟩,⟨⟨Z261,(R (R Z4162 u84 84) u112 112),Z7467,Z261⟩,⟨Z1104,(R (R Z5203 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u121 Z2119 121),Z6106,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,(R Z6922 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z545 u107 107),Z4347,Z7611,(R Z545 u107 107)⟩,⟨Z1355,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1355,Z1355⟩,⟨(R u62 Z2367 62),Z6434,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,Z7045,Z3428,Z3428⟩⟩,⟨⟨Z696,Z4674,Z7780,Z696⟩,⟨Z1582,Z5495,Z1582,Z1582⟩,⟨Z2639,Z6751,Z2639,Z2639⟩,⟨Z3635,Z7161,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7332,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,Z5833,Z1821,Z1821⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6855,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4205 u100 100),Z7510,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z6182,Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6944,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4416,(R Z7649 u28 28),(R u76 Z588 76)⟩,⟨Z1389,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1389,Z1389⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6570,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3472,Z7070,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z4915 u84 84),Z7832,(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5589 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2660,Z6772,Z2660,Z2660⟩,⟨Z3670,Z7195,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4058 u26 26) u90 90),Z7393,(R u65 Z68 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1894 u38 38),Z5978,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2953 121),Z6880,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4264 u26 26) u90 90),Z7544,(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5308,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6246,Z2248,Z2248⟩,⟨Z3323,Z6970,Z3323,Z3323⟩⟩,⟨⟨Z628,(R Z4496 u100 100),Z7708,Z628⟩,⟨Z1474,(R (R Z5408 u26 26) u90 90),Z1474,Z1474⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,Z7101,Z3525,Z3525⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4948 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨Z2686,Z6792,Z2686,Z2686⟩,⟨Z3757,(R Z7228 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4114,Z7432,(R Z162 u12 12)⟩,⟨Z1067,(R (R Z5172 u84 84) u112 112),Z1067,Z1067⟩,⟨(R (R u102 Z1975 102) u118 118),Z6030,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3021 57),Z6899,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R (R Z4295 u26 26) u90 90),Z7586,Z473⟩,⟨(R u120 Z1217 120),(R (R Z5332 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2325,Z6354,Z2325,Z2325⟩,⟨Z3378,(R Z6999 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z656,(R (R Z4596 u107 107) u112 112),(R Z7750 u28 28),Z656⟩,⟨(R u126 Z1536 126),(R Z5449 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2602,Z6731,Z2602,Z2602⟩,⟨Z3594,(R Z7129 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z853 65),(R Z5012 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5683 u100 100),Z1706,Z1706⟩,⟨Z2741,Z6812,Z2741,Z2741⟩,⟨Z3792,Z7265,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7272,(R u1 Z7 1)⟩,⟨Z868,(R Z5023 u107 107),Z868,Z868⟩,⟨(R Z1735 u38 38),(R (R Z5691 u100 100) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2761,Z6818,Z2761,Z2761⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4130 u84 84),(R Z7445 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1075,(R Z5179 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z6046,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6904,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4307 u26 26) u90 90),(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨(R u57 Z1250 57),(R (R Z5338 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3388,Z7014,Z3388,Z3388⟩⟩,⟨⟨(R Z678 u30 30),(R Z4616 u107 107),(R Z7756 u28 28),(R Z678 u30 30)⟩,⟨Z1553,(R (R Z5474 u107 107) u112 112),Z1553,Z1553⟩,⟨(R Z2612 u118 118),(R Z6738 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3611,(R Z7136 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,Z7307,(R u65 Z25 65)⟩,⟨Z926,(R Z5071 u84 84),Z926,Z926⟩,⟨Z1782,(R Z5792 u107 107),Z1782,Z1782⟩,⟨(R u120 Z2852 120),(R Z6841 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4170 u84 84),Z7489,(R u102 Z291 102)⟩,⟨Z1113,Z5212,Z1113,Z1113⟩,⟨Z2141,(R Z6130 u28 28),Z2141,Z2141⟩,⟨Z3121,Z6928,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z577 76),Z4364,Z7627,(R u76 Z577 76)⟩,⟨Z1369,(R (R (R Z5359 u26 26) u90 90) u100 100),Z1369,Z1369⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6478,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3446,Z7054,Z3446,Z3446⟩⟩,⟨⟨Z703,Z4696,Z7801,Z703⟩,⟨(R u127 Z1589 127),(R Z5524 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩,⟨Z3647,Z7173,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7345,(R u1 Z41 1)⟩,⟨Z971,(R Z5096 u84 84),Z971,Z971⟩,⟨Z1832,Z5939,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4236,Z7518,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5254 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6950,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4452,Z7683,(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),(R (R Z5391 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6606,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R Z4925 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,(R Z5608 u107 107),Z1637,Z1637⟩,⟨Z2665,Z6780,Z2665,Z2665⟩,⟨Z3713,Z7204,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u100 100),Z7402,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5134 u84 84) u100 100),Z1044,Z1044⟩,⟨Z1914,Z5998,Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4275 u26 26) u90 90),Z7567,(R u65 Z424 65)⟩,⟨Z1184,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1184,Z1184⟩,⟨Z2259,Z6286,Z2259,Z2259⟩,⟨Z3341,Z6978,Z3341,Z3341⟩⟩,⟨⟨Z638,(R Z4556 u107 107),Z7719,Z638⟩,⟨Z1484,(R Z5431 u100 100),Z1484,Z1484⟩,⟨Z2556,Z6718,Z2556,Z2556⟩,⟨Z3546,Z7109,Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z4979 u100 100),Z811,Z811⟩,⟨(R u1 Z1675 1),(R Z5667 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 Z2703 120),Z6798,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3763,Z7241,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,Z7277,(R u1 Z13 1)⟩,⟨(R Z889 u26 26),Z5032,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1746,(R Z5698 u100 100),Z1746,Z1746⟩,⟨(R (R Z2769 u118 118) u125 125),Z6823,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4142 u84 84) u100 100),Z7454,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5195 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6073,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6913,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4324 u100 100),Z7598,(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5344 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),Z6394,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,Z7031,Z3415,Z3415⟩⟩,⟨⟨Z683,Z4636,(R Z7766 u28 28),Z683⟩,⟨Z1564,(R Z5479 u107 107),Z1564,Z1564⟩,⟨Z2623,Z6744,Z2623,Z2623⟩,⟨Z3616,Z7150,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7311,(R u65 Z29 65)⟩,⟨Z938,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z938,Z938⟩,⟨Z1790,(R Z5817 u112 112),Z1790,Z1790⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6846 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),Z7497,(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),Z5220,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,Z6154,Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z6935,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4386 u107 107),Z7634,(R u76 Z581 76)⟩,⟨Z1374,(R (R (R Z5375 u26 26) u90 90) u112 112),Z1374,Z1374⟩,⟨Z2402,(R Z6534 u28 28),Z2402,Z2402⟩,⟨Z3452,(R Z7058 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4905 u26 26) u84 84) u90 90),Z7815,(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z5545,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2649,Z6762,Z2649,Z2649⟩,⟨Z3656,Z7180,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R Z7360 u28 28),(R u1 Z45 1)⟩,⟨Z977,(R (R Z5108 u84 84) u112 112),Z977,Z977⟩,⟨(R Z1839 u40 40),Z5963,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2945 57),Z6867,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R Z7527 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5273,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z6222,Z2210,Z2210⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6959,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4478 u100 100) u107 107),(R Z7693 u28 28),(R u76 Z597 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5397 u26 26) u90 90) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6638,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z7081,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R (R Z5618 u107 107) u112 112),Z1644,Z1644⟩,⟨Z2670,Z6784,Z2670,Z2670⟩,⟨Z3733,Z7213,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,Z7412,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5155 u84 84),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6013,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4284 u26 26) u90 90),Z7576,(R u65 Z431 65)⟩,⟨Z1196,(R (R Z5322 u26 26) u90 90),Z1196,Z1196⟩,⟨Z2304,(R Z6310 u28 28),Z2304,Z2304⟩,⟨Z3355,Z6984,Z3355,Z3355⟩⟩,⟨⟨Z647,Z4570,(R Z7735 u28 28),Z647⟩,⟨(R Z1495 u125 125),Z5438,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2582,Z6723,Z2582,Z2582⟩,⟨Z3574,(R Z7118 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z4992 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2723,Z6804,Z2723,Z2723⟩,⟨Z3778,(R Z7250 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7294,(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5043,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1758,(R Z5755 u107 107),Z1758,Z1758⟩,⟨(R u62 Z2781 62),Z6831,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u84 84) u107 107),Z7464,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5200 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),Z6094,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6919,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4336 u107 107),Z7606,(R u76 Z522 76)⟩,⟨Z1341,(R (R Z5348 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R Z6411 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7040,Z3424,Z3424⟩⟩,⟨⟨Z690,(R Z4666 u112 112),Z7772,Z690⟩,⟨(R Z1579 u63 63),(R Z5489 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2635,Z6748,Z2635,Z2635⟩,⟨Z3620,Z7156,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7322 u28 28),(R u65 Z33 65)⟩,⟨Z943,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),Z943,Z943⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5824,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6850,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4192 u26 26) u90 90),Z7503,(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),(R Z5235 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,Z6170,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6939,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4400,(R Z7644 u28 28),(R u76 Z585 76)⟩,⟨Z1381,(R (R Z5380 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2423,(R Z6554 u28 28),Z2423,Z2423⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R Z4911 u84 84),Z7828,(R u7 Z719 7)⟩,⟨Z1600,Z5573,Z1600,Z1600⟩,⟨Z2657,Z6767,Z2657,Z2657⟩,⟨Z3665,Z7191,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),Z7377,(R u65 Z65 65)⟩,⟨Z986,(R (R Z5118 u84 84) u107 107),Z986,Z986⟩,⟨Z1871,Z5971,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6873,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R (R Z4259 u26 26) u90 90),Z7537,Z387⟩,⟨(R u71 Z1167 71),(R Z5292 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,Z6238,Z2244,Z2244⟩,⟨Z3320,Z6964,Z3320,Z3320⟩⟩,⟨⟨Z620,(R Z4490 u100 100),Z7703,Z620⟩,⟨(R Z1470 u30 30),(R (R Z5403 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2538 121),Z6690,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R (R Z4945 u26 26) u90 90) u112 112),Z758,Z758⟩,⟨(R Z1656 u128 128),(R Z5632 u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2680,Z6789,Z2680,Z2680⟩,⟨Z3742,Z7220,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z141,Z4102,Z7419,Z141⟩,⟨Z1058,(R Z5167 u84 84),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6022,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6895,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4291 u26 26) u90 90),Z7580,(R Z462 u12 12)⟩,⟨(R Z1207 u56 56),(R (R (R Z5328 u26 26) u90 90) u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2318,Z6334,Z2318,Z2318⟩,⟨Z3373,Z6990,Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4590 u107 107),(R Z7746 u28 28),Z652⟩,⟨(R Z1499 u125 125),(R Z5446 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2589,Z6728,Z2589,Z2589⟩,⟨Z3589,Z7124,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z847 65),(R Z4997 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R Z5680 u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,Z6809,Z2731,Z2731⟩,⟨Z3784,(R Z7256 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z7299,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5063 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1768,(R Z5768 u112 112),Z1768,Z1768⟩,⟨(R (R Z2847 u56 56) u63 63),Z6837,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z268,(R (R Z4163 u84 84) u112 112),Z7468,Z268⟩,⟨Z1105,(R (R Z5204 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6110,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z6923,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),Z4348,Z7614,(R u76 Z573 76)⟩,⟨Z1358,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1358,Z1358⟩,⟨(R Z2370 u38 38),Z6442,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3430,Z7046,Z3430,Z3430⟩⟩,⟨⟨Z699,Z4676,Z7792,Z699⟩,⟨(R u127 Z1583 127),(R Z5509 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2640,Z6752,Z2640,Z2640⟩,⟨Z3637,Z7162,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7333 u28 28),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5838 u112 112),Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6856,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4208 u100 100),(R Z7512 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5250 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6186,Z2186,Z2186⟩,⟨(R u127 Z3254 127),Z6946,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4422 u100 100),(R Z7650 u28 28),(R u76 Z589 76)⟩,⟨Z1390,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1390,Z1390⟩,⟨Z2461,Z6586,Z2461,Z2461⟩,⟨Z3488,Z7071,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),(R Z4916 u84 84),Z7838,(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5590 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6773,Z2661,Z2661⟩,⟨Z3707,Z7198,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4059 u26 26) u90 90),Z7398,(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5130 u84 84) u100 100),Z1023,Z1023⟩,⟨Z1897,Z5979,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6881,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4266 u26 26) u90 90) u100 100),Z7548,(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5313 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,(R Z6254 u28 28),Z2250,Z2250⟩,⟨Z3324,(R Z6972 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z629,(R Z4498 u100 100),Z7710,Z629⟩,⟨Z1475,(R (R Z5410 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7105,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4950 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),(R (R Z5663 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u56 56),Z6793,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3758,Z7230,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4124 u84 84),Z7436,(R Z163 u12 12)⟩,⟨Z1070,(R (R Z5173 u84 84) u112 112),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6031,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4296 u26 26) u90 90),(R Z7588 u28 28),(R u76 Z477 76)⟩,⟨(R u120 Z1223 120),(R (R (R Z5333 u26 26) u90 90) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2330,Z6358,Z2330,Z2330⟩,⟨Z3382,Z7002,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4600 u107 107),(R Z7751 u28 28),Z657⟩,⟨(R u126 Z1541 126),Z5467,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u118 118),Z6732,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3596,(R Z7130 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),Z5013,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5685 u100 100),Z1712,Z1712⟩,⟨Z2744,Z6814,Z2744,Z2744⟩,⟨Z3799,Z7266,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36949 ok36949)
