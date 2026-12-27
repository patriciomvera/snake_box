import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s30997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053936877918584843) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1026940568519524392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1080978823360118928) (lf 8634103167064992415834) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147479) (lf 936849888703545382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 1080980466318344203) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 8486484153190006341676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711885015) (lf 1103489670777962516) (lf 16711885015) (lf 16711885015)) (lf 3227927)) (node (node (lf 5570224147) (lf 1080949679992406044) (lf 5570224147) (lf 5570224147)) (node (lf 46734412128261) (lf 125352782102580) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772459235) (lf 134703463465030) (lf 15772459235) (lf 15772459235)) (lf 3211601)) (node (node (lf 14698111123) (lf 8634103132980131954716) (lf 14698111123) (lf 14698111123)) (node (lf 8634004080183119200394) (lf 8634058123372137234508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 828759097855049740) (lf 15906726093) (lf 15906726093)) (lf 3219847))) (node (node (node (lf 1335435) (lf 117653515960331) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 128651317035048) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569923) (lf 1035953267077333092) (lf 14698569923) (lf 14698569923)) (node (lf 25233924184) (lf 909828291610361904) (lf 25233924184) (lf 25233924184))) (node (node (lf 112711552835717) (lf 1026940568519524363) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 1053936879261270060) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 1103475377529241626) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 10537312403) (lf 918820090991247388) (lf 10537312403) (lf 10537312403)) (node (lf 8412670172895966150788) (lf 1117004865827602486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1103496271471706186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987)) (node (node (lf 121506840682651) (lf 918828887084204072) (lf 121506840682651) (lf 121506840682651)) (node (lf 112713566560397) (lf 8412679184486756958292) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 8191264177221939052564) (lf 69826438324327) (lf 69826438324327)) (lf 954848891969896476))) (node (node (node (lf 9463472261) (lf 136347495333895) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 954857684640120876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 1117024657439916144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907)) (node (node (lf 1187979) (lf 125352782102535) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 981896874993221684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604059) (lf 1103489671851704356) (lf 8523604059) (lf 8523604059)) (lf 3326257)) (node (node (lf 10805764245) (lf 1053928081825644572) (lf 10805764245) (lf 10805764245)) (node (lf 14564335815) (lf 117656200593462) (lf 14564335815) (lf 14564335815)) (node (lf 16175128805) (lf 7969732104954111623176) (lf 16175128805) (lf 16175128805)) (lf 3359079)) (node (node (lf 6375596055) (lf 128649974415400) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 1026937271729553492) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 8191327230915257237530) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85770362912779))) (node (node (node (lf 1237127) (lf 136348770959414) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 7896161321232462676012) (lf 3020201997) (lf 3020201997)) (node (lf 135804653068439) (lf 1103503963624030216) (lf 135804653068439) (lf 135804653068439)) (lf 3195149)) (node (node (lf 5436219409) (lf 128651317035019) (lf 5436219409) (lf 5436219409)) (node (lf 4765294659) (lf 1026938369496236084) (lf 4765294659) (lf 4765294659)) (node (lf 5973352481) (lf 1103512761730449446) (lf 5973352481) (lf 5973352481)) (lf 3342661)) (node (node (lf 14563942537) (lf 9150539909450900865052) (lf 14563942537) (lf 14563942537)) (node (lf 50032947060803) (lf 1117021358502264886) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 7674728314962298044424) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457393)) (node (node (lf 12013838499) (lf 1117004865827602472) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 8486529212276024311894) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 7453250307880231714852) (lf 2007267) (lf 2007267)) (lf 9060728872)))) (node (node (node (node (lf 548869) (lf 1116987273641295883) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 119855223881768) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933443) (lf 8634112174264247173210) (lf 5704933443) (lf 5704933443)) (node (lf 8523800631) (lf 7674737338654227218470) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 116557293273172) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 981879285223211052) (lf 3154468903) (lf 3154468903)) (node (lf 1777877) (lf 1103472078725873686) (lf 1777877) (lf 1777877)) (lf 3244315)) (node (node (lf 14161191059) (lf 774704901438930972) (lf 14161191059) (lf 14161191059)) (node (lf 11953940561512599404548) (lf 126452293746740) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007363) (lf 134705074077790) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 18143888236557) (lf 8634112140179386712092) (lf 18143888236557) (lf 18143888236557)) (node (lf 1679437) (lf 8855464088253328293964) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 909828289194442764) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 1597603) (lf 125353386082356) (lf 1597603) (lf 1597603)) (node (lf 126455045701766) (lf 94561624293420) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734814781461) (lf 9150666049822886068324) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 8781541988576371720240) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046280383705464964) (lf 1080983764853276683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 112155286749236) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 1103475377931894816) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457321)) (node (node (lf 14295474325) (lf 1026906483658752028) (lf 14295474325) (lf 14295474325)) (node (lf 12027736546106338197510) (lf 1026937269984591926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 1103503968455868496) (lf 65427854647335) (lf 65427854647335)) (lf 3318163)) (node (node (lf 121506840682637) (lf 1026915279751708712) (lf 121506840682637) (lf 121506840682637)) (node (lf 121510062301325) (lf 9150548947436481200212) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090855) (lf 828753600967917590) (lf 132507192090855) (lf 132507192090855)) (lf 1026906483658555403))) (node (node (node (lf 11074117765) (lf 8456142855) (lf 11074117765) (lf 11074117765)) (node (lf 15771984035) (lf 1035922479140749356) (lf 15771984035) (lf 15771984035)) (node (lf 52232775721031) (lf 1103466580228128776) (lf 52232775721031) (lf 52232775721031)) (lf 3449251)) (node (node (lf 1695879) (lf 1053968763756265483) (lf 1695879) (lf 1695879)) (node (lf 1400987) (lf 1080976068271767604) (lf 1400987) (lf 1400987)) (node (lf 8523604047) (lf 1103500666968145956) (lf 8523604047) (lf 8523604047)) (lf 3506485)) (node (node (lf 10805764233) (lf 8412634117704157593628) (lf 10805764233) (lf 10805764233)) (node (lf 1630345) (lf 1117012562409111606) (lf 1630345) (lf 1630345)) (node (lf 1974503) (lf 8191102041038283653128) (lf 1974503) (lf 1974503)) (lf 3359083)) (node (node (lf 1297054836638056464) (lf 117653515976744) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7449731147) (lf 1035944470984310868) (lf 7449731147) (lf 7449731147)) (node (lf 16175177937) (lf 8781397864592202580000) (lf 16175177937) (lf 16175177937)) (lf 3489988619))) (node (node (node (lf 9740061023700435124228) (lf 1026932871938015243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577771) (lf 8634031084182186917932) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076770979996205891734) (lf 1103469879031496716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 14026940557) (lf 136348502573176) (lf 14026940557) (lf 14026940557)) (node (lf 6644359235) (lf 1117010363385823284) (lf 6644359235) (lf 6644359235)) (node (lf 193519952724000) (lf 1103492970789290026) (lf 193519952724000) (lf 193519952724000)) (lf 3260743)) (node (node (lf 972865490509791368) (lf 8486466129995403804700) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 99740291233317385788735498) (lf 136347898544182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245347) (lf 8191327221019652587528) (lf 131407546245347) (lf 131407546245347)) (lf 3424627)) (node (node (lf 15235080355) (lf 1035944469373550632) (lf 15235080355) (lf 15235080355)) (node (lf 7583965263) (lf 1026938371241181270) (lf 7583965263) (lf 7583965263)) (node (lf 2023635) (lf 999900283352629284) (lf 2023635) (lf 2023635)) (lf 94567328546860)))) (node (node (node (node (lf 1106053) (lf 94566456066059) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586579) (lf 8855491117547673960538) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 8781587019075087368230) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 1035945571099918422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 9150611975841031946284) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232909840411) (lf 1103489670912180246) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 8043555121041219354652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182403) (lf 1117024657037197364) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 1103496271069052996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133)) (node (node (lf 1946378253) (lf 8855491083462813499420) (lf 1946378253) (lf 1946378253)) (node (lf 44535388872717) (lf 8855473095452583051340) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 8191264172823892541452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 126450682724363) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 981879282806980652) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16376496348) (lf 936856486981271620) (lf 16376496348) (lf 16376496348))) (node (node (lf 253969) (lf 119855828156506) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 125351036895284) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 1103490771094913056) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 1237015) (lf 1116978477548339228) (lf 1237015) (lf 1237015)) (node (lf 14430036163) (lf 1117009263874179126) (lf 14430036163) (lf 14430036163)) (node (lf 16040911075) (lf 7231754255613330292744) (lf 16040911075) (lf 16040911075)) (lf 3490145)) (node (node (lf 990879889489084556) (lf 94566456066088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8117504253868195217548) (lf 8634058127770183745620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268774) (lf 8191102048734865047574) (lf 131957436268774) (lf 131957436268774)) (lf 1053928081825431563))) (node (node (node (lf 13221798021) (lf 117656804573238) (lf 13221798021) (lf 13221798021)) (node (lf 3288703019) (lf 94566456148012) (lf 3288703019) (lf 3288703019)) (node (lf 47834326425623) (lf 1103475376321282056) (lf 47834326425623) (lf 47834326425623)) (lf 3383707)) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 434205) (lf 981901273039798324) (lf 434205) (lf 434205)) (node (lf 122610245099727) (lf 1103478676869480486) (lf 122610245099727) (lf 122610245099727)) (lf 3424567)) (node (node (lf 14564139159) (lf 9150503880653881835548) (lf 14564139159) (lf 14564139159)) (node (lf 1777861) (lf 1080989262411497526) (lf 1777861) (lf 1777861)) (node (lf 2040037) (lf 828759097586614280) (lf 2040037) (lf 2040037)) (lf 3506539)) (node (node (lf 1319057) (lf 136347495350312) (lf 1319057) (lf 1319057)) (node (lf 14027448523) (lf 9150666041026793046100) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7969903254934091546656) (lf 974947) (lf 974947)) (lf 117656804573224))) (node (node (node (lf 1188972292932182022) (lf 1117004866834595916) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390243469) (lf 8043744281021662281772) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401685) (lf 1103490769752735756) (lf 5973401685) (lf 5973401685)) (lf 3293455)) (node (node (lf 11879587985) (lf 85765396955164) (lf 11879587985) (lf 11879587985)) (node (lf 14161633475) (lf 1053962166686400564) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1103489672657010736) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 972878685320413320) (lf 963856090620674076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 120410282221763) (lf 8634031101774372962380) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 7305604284502109274124) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 29139809902627) (lf 116556688949288) (lf 29139809902627) (lf 29139809902627)) (node (lf 12396716465226540220432) (lf 1035945570495938646) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 8191291207615796346916) (lf 1728691) (lf 1728691)) (lf 954857684640038923)))) (node (node (node (node (lf 1597573) (lf 112159514787892) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1117019159478976552) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916691) (lf 1080983765792981082) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7453277332776530870314) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 1080981567373705302) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494582086001678942224) (lf 9150620983040286703660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558295504352788506) (lf 1103500666028621846) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195173)) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295801989) (lf 963882476215304246) (lf 14295801989) (lf 14295801989)) (node (lf 1603336999258325028) (lf 1103496271203270726) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490135)) (node (node (lf 1946329101) (lf 1080949680932519964) (lf 1946329101) (lf 1946329101)) (node (lf 1495239061920055308) (lf 1053954471447314508) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929871) (lf 828752501322055700) (lf 62129856929871) (lf 62129856929871)) (lf 774704907143184412))) (node (node (node (lf 2483134469) (lf 128652189450292) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 1080958476085526572) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307415701) (lf 1117019159881777254) (lf 119311307415701) (lf 119311307415701)) (node (lf 210015244632158) (lf 999917876880851032) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 385055) (lf 1053967664244621323) (lf 385055) (lf 385055)) (node (lf 3557072917) (lf 136347495350324) (lf 3557072917) (lf 3557072917)) (node (lf 14832738461) (lf 1103473179177041956) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 10256632915856606773254) (lf 963856087936057372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15503909063) (lf 1035945568885194806) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 7674521149379438624776) (lf 16040911015) (lf 16040911015)) (lf 3424613)) (node (node (lf 2214846487) (lf 117653515960360) (lf 2214846487) (lf 2214846487)) (node (lf 8707854109071898083468) (lf 8486529211176512684116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 828753601236353050) (lf 1974385) (lf 1974385)) (lf 1116978477548142603))) (node (node (node (lf 188423) (lf 128649974431755) (lf 188423) (lf 188423)) (node (lf 3020251149) (lf 8412634126500250615852) (lf 3020251149) (lf 3020251149)) (node (lf 103367511432038939215151126) (lf 1103490769484300296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 3288473609) (lf 1080992560946429963) (lf 3288473609) (lf 3288473609)) (node (lf 1515681) (lf 1080980466318344244) (lf 1515681) (lf 1515681)) (node (lf 14967029966) (lf 1103492970520854566) (lf 14967029966) (lf 14967029966)) (lf 3547567)) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 1712265) (lf 1080990361923141686) (lf 1712265) (lf 1712265)) (node (lf 61030076801099) (lf 936849886690279432) (lf 61030076801099) (lf 61030076801099)) (lf 3309935)) (node (node (lf 2886000675) (lf 981896874993221672) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 8486484176279750525014) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7305658340891777351716) (lf 811059) (lf 811059)) (lf 128649974317067))) (node (node (node (lf 106507) (lf 963886877818667092) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8855401020266358947884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1549304248486510676) (lf 1103472078591655956) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3195157)) (node (node (lf 1204243) (lf 963856087935942684) (lf 1204243) (lf 1204243)) (node (lf 46734412128323) (lf 1035953265466703924) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 1103500667773452336) (lf 6913024035) (lf 6913024035)) (lf 3440973)) (node (node (lf 10404368998033204142090) (lf 8855419025868775440412) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 129206509461699) (lf 8412679180088710447180) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 8191093036038052151308) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473785)) (node (node (lf 55528357437477) (lf 1053959967663112232) (lf 55528357437477) (lf 55528357437477)) (node (lf 16174948557) (lf 9150666042126304673878) (lf 16174948557) (lf 16174948557)) (node (lf 2007253) (lf 7969786164642314584102) (lf 2007253) (lf 2007253)) (lf 1026915282100977708))))) (node (node (node (node (node (lf 90117) (lf 1080958476085461003) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1053962166686400552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 8855464095949909688410) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 972878685722574886) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 8634058105779951190060) (lf 3288719403) (lf 3288719403)) (node (lf 1777879) (lf 1103496267847827476) (lf 1777879) (lf 1777879)) (lf 3277079)) (node (node (lf 82814444134824463330082835) (lf 1116978477548240924) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 55530505150469) (lf 1053968763756265524) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789635) (lf 134703731900490) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 981870491076804746) (lf 8855464061865049227292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8634058124478226456714) (lf 9150566957436944203852) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 7453277316283856453644) (lf 15906726061) (lf 15906726061)) (lf 3416479))) (node (node (node (lf 1597579) (lf 119852807651339) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117024657037197352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 16712130777) (lf 936849889374634032) (lf 16712130777) (lf 16712130777))) (node (node (lf 112711552966797) (lf 1026940571136852058) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410684874907) (lf 1103492969715548186) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 14295408787) (lf 954848888547082268) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 112158642372662) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103500669518282826) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 86322065875085) (lf 954857684640038952) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793849485) (lf 8486466160781729382484) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324271) (lf 8191327227616722354196) (lf 69826438324271) (lf 69826438324271)) (lf 963856091224653852))) (node (node (node (lf 10000343173) (lf 136348502523956) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 963864884029079596) (lf 11611234467) (lf 11611234467)) (node (lf 9003002017000365523092) (lf 1103458883646619656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 1187975) (lf 125352782102539) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 1026932871938015284) (lf 2039993) (lf 2039993)) (node (lf 6376087583) (lf 1103490771363348516) (lf 6376087583) (lf 6376087583)) (lf 3375413)) (node (node (lf 10134659209) (lf 1080949679992520732) (lf 10134659209) (lf 10134659209)) (node (lf 1712327) (lf 1026940568519524406) (lf 1712327) (lf 1712327)) (node (lf 16711999717) (lf 828753600028393480) (lf 16711999717) (lf 16711999717)) (lf 3408231)) (node (node (lf 1318945) (lf 131948911951912) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 8634112170965712289876) (lf 7449747535) (lf 7449747535)) (node (lf 202317723467824) (lf 6125057710773940551712) (lf 202317723467824) (lf 202317723467824)) (lf 85771236130844))) (node (node (node (lf 1368199) (lf 8456159239) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 8043735273822407524396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9076798002144061571270) (lf 1103512759717183496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 9731940489) (lf 1117024658043895920) (lf 9731940489) (lf 9731940489)) (node (lf 5033730115) (lf 1035945568885194804) (lf 5033730115) (lf 5033730115)) (node (lf 193520355442768) (lf 1103478677137915946) (lf 193520355442768) (lf 193520355442768)) (lf 3162439)) (node (node (lf 14564139169) (lf 954848891365916700) (lf 14564139169) (lf 14564139169)) (node (lf 58829979623499) (lf 128651317035062) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 8191246156226359771144) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3482023)) (node (node (lf 15235063971) (lf 112158642372648) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 8634103164865969160278) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 828759099465662500) (lf 2007251) (lf 2007251)) (lf 8456044555)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933395) (lf 8855473103149164445786) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 7969885243834116915238) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 981902375571374166) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 1103473178237517846) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 10403111059) (lf 7527046286976412385308) (lf 10403111059) (lf 10403111059)) (node (lf 14295802051) (lf 1080992560946430004) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 2214830107) (lf 8855473069064303984668) (lf 2214830107) (lf 2214830107)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 936849886958714892) (lf 15906676941) (lf 15906676941)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 125351036878859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15436406918) (lf 918828887084269612) (lf 15436406918) (lf 15436406918)) (node (lf 48933972254741) (lf 1080989263351119972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 7969903263730184568880) (lf 2007277) (lf 2007277))) (node (node (lf 7527046286980976582794) (lf 1117012563415990362) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 116553870131252) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 1103478676466827296) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)) (node (node (lf 14295408773) (lf 1035913683047710748) (lf 14295408773) (lf 14295408773)) (node (lf 12027736550504384708614) (lf 1035944469373550646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13208400242012121219142) (lf 1103512764549021776) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408225)) (node (node (lf 121506572181645) (lf 1035922479140667432) (lf 121506572181645) (lf 121506572181645)) (node (lf 130306155323533) (lf 963886876946251860) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090831) (lf 7305658333195195957270) (lf 132507192090831) (lf 132507192090831)) (lf 1035913685262712860))) (node (node (node (lf 13221601413) (lf 9060728884) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 1053936877918666796) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232775720983) (lf 1103469878763061256) (lf 52232775720983) (lf 52232775720983)) (lf 3482023)) (node (node (lf 113259362467974) (lf 1080990361923141643) (lf 113259362467974) (lf 113259362467974)) (node (lf 12013887643) (lf 1117004865827602484) (lf 12013887643) (lf 12013887643)) (node (lf 8523603999) (lf 1103503965503078436) (lf 8523603999) (lf 8523603999)) (lf 3522869)) (node (node (lf 12416458903) (lf 8486421093999130017820) (lf 12416458903) (lf 12416458903)) (node (lf 14564335813) (lf 119855223881782) (lf 14564335813) (lf 14564335813)) (node (lf 2040039) (lf 8781397851398063046664) (lf 2040039) (lf 2040039)) (lf 3391851)) (node (node (lf 10805813393) (lf 125351036895272) (lf 10805813393) (lf 10805813393)) (node (lf 6375989319) (lf 8855491114249139077204) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 7453250305681208459296) (lf 16175177905) (lf 16175177905)) (lf 9328558120))) (node (node (node (lf 1188959098322862084) (lf 1035940071326973963) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 8855392013067104190508) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061472918) (lf 1103472078054785036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 10805715081) (lf 136347898544139) (lf 10805715081) (lf 10805715081)) (node (lf 13356277955) (lf 117656200593460) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1103503965905731626) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 972878685320429716) (lf 8634040082585348653084) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 113813212455107) (lf 7896161338824648720460) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245291) (lf 8781623031379431981064) (lf 131407546245291) (lf 131407546245291)) (lf 3473779)) (node (node (lf 15235113123) (lf 1053958868151468072) (lf 15235113123) (lf 15235113123)) (node (lf 7583965261) (lf 8634112172065223917654) (lf 7583965261) (lf 7583965261)) (node (lf 2023603) (lf 7969876235535350530084) (lf 2023603) (lf 2023603)) (lf 94561624227851)))) (node (node (node (node (lf 1138821) (lf 3624304651) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 125352782102568) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430150867) (lf 9150639022727563657306) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191327237512327004198) (lf 16712130775) (lf 16712130775))) (node (node (lf 95117487743109) (lf 1035945568885194763) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 1026915281496997932) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 1103490770423824406) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 14295867589) (lf 131949851967540) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 1103500669115629636) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495239061920104516) (lf 9150621000632472748108) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 8191327223218675843084) (lf 1957999) (lf 1957999)) (lf 136348502523915))) (node (node (node (lf 2483101701) (lf 126453166161972) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1026915279751774252) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522401300) (lf 1053968765098475622) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640414) (lf 999907981276201030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385041) (lf 119855223881739) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 126450682740788) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 1103496268653133856) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 30238650327059) (lf 85770363109404) (lf 30238650327059) (lf 30238650327059)) (node (lf 15503777987) (lf 116556688949302) (lf 15503777987) (lf 15503777987)) (node (lf 15504007335) (lf 7453115184498247565320) (lf 15504007335) (lf 15504007335)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 3624304680) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8707800064226900869260) (lf 8855419056655101018196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436268750) (lf 999900282413105174) (lf 131957436268750) (lf 131957436268750)) (lf 1053928084040663068))) (node (node (node (lf 7231862348606289805445) (lf 125351036895243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 1103478674856214536) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 3288473613) (lf 126452293746695) (lf 3288473613) (lf 3288473613)) (node (lf 368669) (lf 1026937269984591924) (lf 368669) (lf 368669)) (node (lf 122610177982670) (lf 134702523793446) (lf 122610177982670) (lf 122610177982670)) (lf 3522871)) (node (node (lf 10805747849) (lf 918820094346887196) (lf 10805747849) (lf 10805747849)) (node (lf 1613961) (lf 1117018059967332406) (lf 1613961) (lf 1613961)) (node (lf 2040049) (lf 7969786148149640167432) (lf 2040049) (lf 2040049)) (lf 3539307)) (node (node (lf 1335331) (lf 8456159272) (lf 1335331) (lf 1335331)) (node (lf 14027448519) (lf 1080980467258097748) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 8191264183819008819232) (lf 974931) (lf 974931)) (lf 125351036780555))) (node (node (node (lf 1122437) (lf 963886874261880839) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 8412679162496524402732) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 1103492968776024076) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 14027071633) (lf 85765531172892) (lf 14027071633) (lf 14027071633)) (node (lf 15235375299) (lf 1080983764853276724) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 1103490772168654896) (lf 6778806307) (lf 6778806307)) (lf 3244363)) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 129206375243971) (lf 8855392030659290234956) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690250) (lf 8781343810401557757964) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408249)) (node (node (lf 55528088969251) (lf 981902372551442472) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448525) (lf 8855491115348650704982) (lf 14027448525) (lf 14027448525)) (node (lf 1108019663920054450) (lf 8781623046772594769956) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 963864887317676076)))) (node (node (node (node (lf 1204359) (lf 116557292929076) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 126452293746728) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698602707) (lf 1117012562812010586) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 7674755355251759988778) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552868493) (lf 1117010364392734806) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 1035922480751755308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610379350171) (lf 1103503964563554326) (lf 122610379350171) (lf 122610379350171)) (lf 3309861)) (node (node (lf 46732801122309) (lf 9150359765465805717532) (lf 46732801122309) (lf 46732801122309)) (node (lf 15369543813) (lf 1026932871938015286) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 1103500669249847366) (lf 195719848296484) (lf 195719848296484)) (lf 3277145)) (node (node (lf 10477894764999764770828) (lf 1116978477951549468) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 828753600833699860) (lf 62129856929839) (lf 62129856929839)) (lf 85765396856843))) (node (node (node (lf 4630618117) (lf 131948911951879) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508168) (lf 1116987273641361452) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510330671253) (lf 9150666053121420951658) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 8191327255104513048646) (lf 3162371) (lf 3162371))) (node (node (lf 647199) (lf 1080989262411497483) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 8456159284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 995415378645057692) (lf 1103475378200330276) (lf 995415378645057692) (lf 995415378645057692)) (lf 3211569)) (node (node (lf 10256777031044682629126) (lf 981870486713974812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8486466157489704943750) (lf 1053959967663112246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8191029983444245594120) (lf 15503777959) (lf 15503777959)) (lf 3457381)) (node (node (lf 6375612447) (lf 119852807651368) (lf 6375612447) (lf 6375612447)) (node (lf 1695823) (lf 8634103163766457532500) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 8191102050933888303130) (lf 62129856716849) (lf 62129856716849)) (lf 1116978478823964700))) (node (node (node (lf 319495) (lf 131950724382774) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 8633995055385167888428) (lf 3288703013) (lf 3288703013)) (node (lf 122610110881943) (lf 1103492968507588616) (lf 122610110881943) (lf 122610110881943)) (lf 3293449)) (node (node (lf 5435957257) (lf 1117021358502264843) (lf 5435957257) (lf 5435957257)) (node (lf 1450145) (lf 1117009263874179124) (lf 1450145) (lf 1450145)) (node (lf 6376071249) (lf 1103496269055787046) (lf 6376071249) (lf 6376071249)) (lf 3178821)) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 14563844233) (lf 14563844233)) (node (lf 1777801) (lf 1117019159478976566) (lf 1777801) (lf 1777801)) (node (lf 61030076604459) (lf 999900281473581064) (lf 61030076604459) (lf 61030076604459)) (lf 3375473)) (node (node (lf 6644097059) (lf 1026932871938015272) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 8855419057754612645974) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7674593222366639472676) (lf 679987) (lf 679987)) (lf 136348502523944))) (node (node (node (lf 221195) (lf 1026937269984591883) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9150548925446248644652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384981) (lf 1103473178103300116) (lf 14564384981) (lf 14564384981)) (lf 3227925)) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150531) (lf 1053967664244621364) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181459523) (lf 1103503966308384816) (lf 7181459523) (lf 7181459523)) (lf 3457357)) (node (node (lf 10537361555) (lf 9150566931048665137180) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 8486466156383682871372) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 828753600296828940) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506553)) (node (node (lf 55528894308389) (lf 1080981565829988392) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027432081) (lf 1080981566769725526) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 882806693175001126) (lf 2023543) (lf 2023543)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295879) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1080983764853276712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839167571) (lf 9150612001129799385178) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 999900283486847014) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 1117009263874179083) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8855419034664868462636) (lf 3288719399) (lf 3288719399)) (node (lf 16711885015) (lf 1103503964429336596) (lf 16711885015) (lf 16711885015)) (lf 3162395)) (node (node (lf 10134659219) (lf 85770363011100) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021381) (lf 1080990361923141684) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 134704134553680) (lf 15369789603) (lf 15369789603)) (lf 3293521)) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 8634058123378647646346) (lf 981896877409255500) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177957) (lf 7674638245168773726220) (lf 16175177957) (lf 16175177957)) (lf 3359103))) (node (node (node (lf 1335443) (lf 119856096297012) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 131949851967528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 972878686393663536) (lf 16712130745) (lf 16712130745))) (node (node (lf 6346382602072256233604) (lf 1035947767908483083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 1080958477025542188) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253867210) (lf 1103472079396962336) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375401)) (node (node (lf 117108525670547) (lf 963856087936040988) (lf 117108525670547) (lf 117108525670547)) (node (lf 56630687883331) (lf 963886874261880886) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 1103512764146368586) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 121506572230805) (lf 963864884028997672) (lf 121506572230805) (lf 121506572230805)) (node (lf 130306155323589) (lf 8634040113371674230868) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 6125057705276382412822) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 981870490002604060))) (node (node (node (lf 11074084997) (lf 136347495333899) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 981879282806997036) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834291348) (lf 1103463281693196296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3318163)) (node (node (lf 1695889) (lf 125353654730852) (lf 1695889) (lf 1695889)) (node (lf 1466539) (lf 1035940071326974004) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1103492970386636836) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 12416376981) (lf 1116978477548355612) (lf 12416376981) (lf 12416376981)) (node (lf 14027382921) (lf 1035947767908483126) (lf 14027382921) (lf 14027382921)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581)) (lf 3424615)) (node (node (lf 2214846493) (lf 136347495333928) (lf 2214846493) (lf 2214846493)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 16175194321) (lf 828753601639006240) (lf 16175194321) (lf 16175194321)) (lf 94560953106443))) (node (node (node (lf 1630343) (lf 9060728886) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191327264458147414166) (lf 1103464381473275916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685)) (node (node (lf 10805715085) (lf 1117024657037197323) (lf 10805715085) (lf 10805715085)) (node (lf 5033746499) (lf 1053959967663112244) (lf 5033746499) (lf 5033746499)) (node (lf 193520355442720) (lf 1103489672254357546) (lf 193520355442720) (lf 193520355442720)) (lf 3211591)) (node (node (lf 14564139145) (lf 8043744272225569259548) (lf 14564139145) (lf 14564139145)) (node (lf 99739700883462732043010058) (lf 1117024657037197366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 7674755336560062316552) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091)) (node (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092566125297862) (lf 8855464093750886432854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219)) (lf 9329164328)))) (node (node (node (node (lf 548899) (lf 94566456066055) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 1053967664244621352) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7969903258232626429990) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 1026938371845161046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 8634103141776224976940) (lf 7449468967) (lf 7449468967)) (node (lf 2040025) (lf 1103478675795738646) (lf 2040025) (lf 2040025)) (lf 3293467)) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 15369543875) (lf 1117021358502264884) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921869) (lf 1026932873683042380) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 999900281742016524) (lf 15906676909) (lf 15906676909)) (lf 3473791))) (node (node (node (lf 1089541) (lf 125353654517812) (lf 1089541) (lf 1089541)) (node (lf 126455045701766) (lf 954857684640104492) (lf 126455045701766) (lf 126455045701766)) (node (lf 1531272257522516036) (lf 1117018060370149476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 8191327243009885143088) (lf 2007261) (lf 2007261))) (node (node (lf 7527046286980775231620) (lf 1117012562409111563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691405347) (lf 117653515976756) (lf 3691405347) (lf 3691405347)) (node (lf 999919527894007962) (lf 134702523744288) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)) (node (node (lf 117108525670533) (lf 1053928081825628188) (lf 117108525670533) (lf 117108525670533)) (node (lf 12027736550504854511622) (lf 1053958868151468086) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400242012121219110) (lf 1103503968992739416) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993)) (node (node (lf 720662262378037388) (lf 1080958476085461032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121509793800333) (lf 8412697198885266473044) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 7674593214670058078230) (lf 132507192058063) (lf 132507192058063)) (lf 1035913683047514123))) (node (node (node (lf 11074183301) (lf 8456142859) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1080958476085542956) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 1103472077786349576) (lf 48934106488855) (lf 48934106488855)) (lf 3514795)) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 11946770586) (lf 112158642372660) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451415) (lf 1103512761596231716) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 14563942551) (lf 8633995046589074866204) (lf 14563942551) (lf 14563942551)) (node (lf 1712325) (lf 1035953265466703926) (lf 1712325) (lf 1712325)) (node (lf 16712081637) (lf 828755799051681800) (lf 16712081637) (lf 16712081637)) (lf 3441003)) (node (node (lf 1319069) (lf 126450682740776) (lf 1319069) (lf 1319069)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 972878685319921696) (lf 16174948529) (lf 16174948529)) (lf 3624206343))) (node (node (node (lf 9740061023700435124228) (lf 1053954470104891399) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 9150539918246993887276) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 1103473177566429196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 11879456905) (lf 136348771008632) (lf 11879456905) (lf 11879456905)) (node (lf 13624713411) (lf 1026940568519524404) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1103512761998884906) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 972878684649324680) (lf 8855401011470265925660) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 120410416455883) (lf 8412670172889455689804) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900137643) (lf 6125012663782550487052) (lf 130307900137643) (lf 130307900137643)) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 1080980466318344232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448785) (lf 8855473100950141190230) (lf 5436448785) (lf 5436448785)) (node (lf 1859795) (lf 8191237164420267802660) (lf 1859795) (lf 1859795)) (lf 918828887084204039)))) (node (node (node (node (lf 1204357) (lf 112155286732807) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1053968763756265512) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 1053962168028708954) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 8781623047872106397734) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787525) (lf 1053959969609433174) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695639569) (lf 8634112148975479734316) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275482) (lf 1103492969447112726) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321)) (node (node (lf 46731190509587) (lf 8486276978811053899804) (lf 46731190509587) (lf 46731190509587)) (node (lf 15369609413) (lf 136347898544180) (lf 15369609413) (lf 15369609413)) (node (lf 195719848542276) (lf 1103503967650562116) (lf 195719848542276) (lf 195719848542276)) (lf 3408215)) (node (node (lf 2214830101) (lf 1053928083168247836) (lf 2214830101) (lf 2214830101)) (node (lf 1495239061920104460) (lf 1035940072937799756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 8191029990041315360788) (lf 62129856929895) (lf 62129856929895)) (lf 85764591550475))) (node (node (node (lf 4630585349) (lf 128651921014836) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 1035922479140732972) (lf 26940786647049) (lf 26940786647049)) (node (lf 117112149942421) (lf 9150666050922397696102) (lf 117112149942421) (lf 117112149942421)) (node (lf 210015244697710) (lf 936859785516154954) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 647185) (lf 1035953265466703883) (lf 647185) (lf 647185)) (node (lf 3557187621) (lf 128649974431796) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 1103500666699710496) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 47832446984211) (lf 918820090991263772) (lf 47832446984211) (lf 47832446984211)) (node (lf 14430101703) (lf 981902372551442486) (lf 14430101703) (lf 14430101703)) (node (lf 16577847527) (lf 7674476113383164837896) (lf 16577847527) (lf 16577847527)) (lf 3375461)) (node (node (lf 990879889489035404) (lf 112155286732840) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8707854109071898132620) (lf 9150566961834990714964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436235982) (lf 8191246163922941165590) (lf 131957436235982) (lf 131957436235982)) (lf 1080949679992307723))) (node (node (node (lf 1105927) (lf 126453166161974) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 7896125292435443646508) (lf 3020251173) (lf 3020251173)) (node (lf 65426780905495) (lf 134702523547656) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 5435957261) (lf 126452897923174) (lf 5435957261) (lf 5435957261)) (node (lf 173726327210012) (lf 1035944469373550644) (lf 173726327210012) (lf 173726327210012)) (node (lf 14967062742) (lf 1103489671985922086) (lf 14967062742) (lf 14967062742)) (lf 3309885)) (node (node (lf 12416458901) (lf 7896161312436369653788) (lf 12416458901) (lf 12416458901)) (node (lf 1777873) (lf 125352782102582) (lf 1777873) (lf 1777873)) (node (lf 136355549855972) (lf 891813890416492552) (lf 136355549855972) (lf 136355549855972)) (lf 3244399)) (node (node (lf 2617548835) (lf 954875276826345512) (lf 2617548835) (lf 2617548835)) (node (lf 14966989007) (lf 1117009264277127252) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899)) (lf 126453166161960))) (node (node (node (lf 1187977) (lf 963886877550231636) (lf 1187977) (lf 1187977)) (node (lf 130304007577741) (lf 8486466138791496826924) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901719) (lf 1103496267310956556) (lf 8120901719) (lf 8120901719)) (lf 3391763)) (node (node (lf 14027202705) (lf 918820090991149084) (lf 14027202705) (lf 14027202705)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1103492971191943216) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 10404098780955983101962) (lf 8486484144393913319452) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690218) (lf 6272631652368769122316) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424633)) (node (node (lf 55528894275619) (lf 1026938369496236072) (lf 55528894275619) (lf 55528894275619)) (node (lf 132505178595533) (lf 9150639020528540401750) (lf 132505178595533) (lf 132505178595533)) (node (lf 2040053) (lf 828755801064947750) (lf 2040053) (lf 2040053)) (lf 981879282806915083)))) (node (node (node (node (lf 1335431) (lf 116553870114827) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 1080992560946429992) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134467) (lf 8855473108646722584676) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 7969903260431649685546) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293049477) (lf 1117010364661170262) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795094032) (lf 8855491092258906521644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733373595) (lf 1103469879971020826) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 10182836931262867980292) (lf 774704906270769180) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125908377247941) (lf 1053954470104891446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1103503967784779846) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 88521223397525) (lf 94561490010152) (lf 88521223397525) (lf 88521223397525)) (node (lf 121510062301387) (lf 1117004866230616140) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574823) (lf 999900282278887444) (lf 69826572574823) (lf 69826572574823)) (lf 85771235524636))) (node (node (node (lf 4630683653) (lf 131948911951883) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 94566456131628) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 1080992561886003306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 8191291228506517274698) (lf 3187075) (lf 3187075))) (node (node (lf 647215) (lf 1117018060974129252) (lf 647215) (lf 647215)) (node (lf 1396180759362289702) (lf 954875276826345524) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 14429642899) (lf 1026906483658768412) (lf 14429642899) (lf 14429642899)) (node (lf 14027382981) (lf 1080981565829988406) (lf 14027382981) (lf 14027382981)) (node (lf 131407143297191) (lf 6125039683181291503624) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 2080595991) (lf 125351036878888) (lf 2080595991) (lf 2080595991)) (node (lf 5436465227) (lf 8855464092651374805076) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713616) (lf 7453250302382673575962) (lf 202317723713616) (lf 202317723713616)) (lf 85770362912775))) (node (node (node (lf 581639) (lf 136348502523958) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631447) (lf 1103496267042521096) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 3288604689) (lf 1117021359777448042) (lf 3288604689) (lf 3288604689)) (node (lf 12349472928) (lf 116556688949300) (lf 12349472928) (lf 12349472928)) (node (lf 6376071201) (lf 1103500667102363686) (lf 6376071201) (lf 6376071201)) (lf 3195205)) (node (node (lf 14564139157) (lf 8634031075386093895708) (lf 14564139157) (lf 14564139157)) (node (lf 972891882010476680) (lf 126452293746742) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 58830516477995) (lf 1071957875511640072) (lf 58830516477995) (lf 58830516477995)) (lf 3408241)) (node (node (lf 11208532131) (lf 1053954470104891432) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 9150566962934502342742) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 7969741127546529169444) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136348770959400))) (node (node (node (lf 352267) (lf 1035944469373550603) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 963864886713696300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136903762043093) (lf 1103478675661520916) (lf 136903762043093) (lf 136903762043093)) (lf 3162391)) (node (node (lf 1812111379) (lf 1026906483658653724) (lf 1812111379) (lf 1812111379)) (node (lf 55531042021443) (lf 1080989262411497524) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181459491) (lf 1103512762401538096) (lf 7181459491) (lf 7181459491)) (lf 3490125)) (node (node (lf 120407060603027) (lf 981870489130188828) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314768067) (lf 9150548943038434689100) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177963) (lf 7674593209172499939340) (lf 16175177963) (lf 16175177963)) (lf 3539321)) (node (node (lf 55528894341157) (lf 1117010363385823272) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178579089) (lf 1117010363788755030) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 891813892429758502) (lf 8523817079) (lf 8523817079)) (lf 1035922481355735084))))) (node (node (node (node (node (lf 286725) (lf 1116987274648551468) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1117012562409111592) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 1026940570264436826) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1071957877524906022) (lf 8523800663) (lf 8523800663))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1103469879702585366) (lf 16711885013) (lf 16711885013)) (lf 3195163)) (node (node (lf 10403094675) (lf 774704901304713244) (lf 10403094675) (lf 10403094675)) (node (lf 11953868503918561476612) (lf 1117019159478976564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772475619) (lf 134704671424600) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 18143888236565) (lf 1026906485403975708) (lf 18143888236565) (lf 18143888236565)) (node (lf 8634058124478159274122) (lf 8634103159368411021388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177933) (lf 882806691430170636) (lf 16175177933) (lf 16175177933)) (lf 3383707))) (node (node (node (lf 1597587) (lf 125351036878855) (lf 1597587) (lf 1597587)) (node (lf 11208507526) (lf 136347898544168) (lf 11208507526) (lf 11208507526)) (node (lf 48933972369429) (lf 1053967665586847844) (lf 48933972369429) (lf 48933972369429)) (node (lf 16711884985) (lf 1071957878195994672) (lf 16711884985) (lf 16711884985))) (node (node (lf 7526974222789667537028) (lf 1053962166686400523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275011216) (lf 1116987274044571692) (lf 131953275011216) (lf 131953275011216)) (node (lf 999920078253867162) (lf 1103473178908606496) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408169)) (node (node (lf 10537312389) (lf 981870486713958428) (lf 10537312389) (lf 10537312389)) (node (lf 12027664488512300269574) (lf 981901273039798326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1103500669920936016) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 88521223348365) (lf 981879282806915112) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724033677) (lf 8855401042256591503444) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332567638062) (lf 7674584207470803320854) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1026906486007955484))) (node (node (node (lf 10000375941) (lf 136348770959412) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 1026915279751790636) (lf 15772000427) (lf 15772000427)) (node (lf 1761367) (lf 1103464381204840456) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 1695883) (lf 1053968763756265479) (lf 1695883) (lf 1695883)) (node (lf 1466523) (lf 1053954470104891444) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1103496268921569316) (lf 6376054815) (lf 6376054815)) (lf 3473717)) (node (node (lf 14563860629) (lf 85770363125788) (lf 14563860629) (lf 14563860629)) (node (lf 1777863) (lf 1080983764853276726) (lf 1777863) (lf 1777863)) (node (lf 16712081639) (lf 7969741112153366380552) (lf 16712081639) (lf 16712081639)) (lf 3457383)) (node (node (lf 2214830097) (lf 8456142888) (lf 2214830097) (lf 2214830097)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 7969741125347505913888) (lf 16175194289) (lf 16175194289)) (lf 3489988615))) (node (node (node (lf 1122313) (lf 8456159243) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 1103466580496564236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326221)) (node (node (lf 11879456909) (lf 131949851967499) (lf 11879456909) (lf 11879456909)) (node (lf 5570617411) (lf 1080981565829988404) (lf 5570617411) (lf 5570617411)) (node (lf 193520355377184) (lf 1103490771766001706) (lf 193520355377184) (lf 193520355377184)) (lf 3227975)) (node (node (lf 828750302433935496) (lf 8412679153700431380508) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 99740291179273090748661770) (lf 131949851967542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 7969903241739952013320) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391859)) (node (node (lf 12013854883) (lf 1026937269984591912) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 9150611998930776129622) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 972878685588357156) (lf 2023651) (lf 2023651)) (lf 94561490010123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060717612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1080989262411497512) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151123) (lf 1035947769519194202) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7969930279830390702118) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 1035945568885194759) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8855464070661142249516) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 134702523662358) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 14161240211) (lf 7895981168451274506268) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 128651317035060) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 1103492972534120516) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 1946378261) (lf 1035913684658733084) (lf 1946378261) (lf 1946378261)) (node (lf 42336231399437) (lf 8634112166567665778764) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 7969903243938975268876) (lf 15906480301) (lf 15906480301)) (lf 3506559))) (node (node (node (lf 872488965) (lf 126452897726516) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 963864884029063212) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531272257522515988) (lf 8855491124144743727206) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 909834889216999492) (lf 1941725) (lf 1941725))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 3691405331) (lf 119852807667764) (lf 3691405331) (lf 3691405331)) (node (lf 14832853205) (lf 1103489671583268896) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 954848892909928580) (lf 1080949679992504348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13893165251) (lf 1080980466318344246) (lf 13893165251) (lf 13893165251)) (node (lf 13208400242012120989734) (lf 1103512765085892696) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473761)) (node (node (lf 990879889489084564) (lf 1116987273641295912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8707854109071898132676) (lf 8486484175180238897236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411994831) (lf 7969741119849947774998) (lf 131407411994831) (lf 131407411994831)) (lf 1053928081825431559))) (node (node (node (lf 13221666949) (lf 9329164340) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1116987273641377836) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 1103473177297993736) (lf 52232641470535) (lf 52232641470535)) (lf 3547567)) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 434221) (lf 963886874261880884) (lf 434221) (lf 434221)) (node (lf 105785658223678075989245982) (lf 1103475378334548006) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408183)) (node (node (lf 12416376969) (lf 8855355975473992138780) (lf 12416376969) (lf 12416376969)) (node (lf 14027366537) (lf 1053967664244621366) (lf 14027366537) (lf 14027366537)) (node (lf 1974501) (lf 7453250292487068925960) (lf 1974501) (lf 1974501)) (lf 3457387)) (node (node (lf 10805813393) (lf 131948911968296) (lf 10805813393) (lf 10805813393)) (node (lf 7449862223) (lf 1053958869493825620) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 999900283084193824) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 112155286634507))) (node (node (node (lf 1188972292462395396) (lf 1053954470104891403) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739125901) (lf 954857687458938924) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 1103478675124649996) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 14026940553) (lf 774704900767809564) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 134702523875376) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 972878685320429704) (lf 9150548916650155622428) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 129206509478091) (lf 8486457149184428113996) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)) (node (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 7583965201) (lf 9150621006130030886998) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 7969930278730879074340) (lf 1859763) (lf 1859763)) (lf 918828887084204043)))) (node (node (node (node (lf 1335429) (lf 112155286732811) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 1080990361923141672) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 9150666044325327929434) (lf 14295916739) (lf 14295916739)) (node (lf 136356019618006) (lf 828759099868315690) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 95118293082253) (lf 1053959967663112203) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 8855473077860397006892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558297154224209946) (lf 1103496267982045206) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)) (node (node (lf 46732801122323) (lf 8633850931400998748188) (lf 46732801122323) (lf 46732801122323)) (node (lf 15369674949) (lf 954875276826345526) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542244) (lf 1103512763743715396) (lf 195719848542244) (lf 195719848542244)) (lf 3424599)) (node (node (lf 2214830093) (lf 9150666010240467468316) (lf 2214830093) (lf 2214830093)) (node (lf 1495237412451287052) (lf 9150639015030982262860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 6125057704176870785044) (lf 69826572574827) (lf 69826572574827)) (lf 774704900767711243))) (node (node (node (lf 1409392645) (lf 128649974415371) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1053936877918650412) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510599237781) (lf 1080990362862747750) (lf 121510599237781) (lf 121510599237781)) (node (lf 210015244697694) (lf 972891881070067792) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 385035) (lf 1053967664244621319) (lf 385035) (lf 385035)) (node (lf 3557187605) (lf 131948911968308) (lf 3557187605) (lf 3557187605)) (node (lf 14832803997) (lf 1103503965234642976) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 47832447049751) (lf 954848888547098652) (lf 47832447049751) (lf 47832447049751)) (node (lf 15503843527) (lf 1026938369496236086) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047)) (lf 3391845)) (node (node (lf 2214846491) (lf 116553870114856) (lf 2214846491) (lf 2214846491)) (node (lf 8707854107422429315212) (lf 981901275455766612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877774) (lf 8191327228716233981974) (lf 131407344877774) (lf 131407344877774)) (lf 1116978478555529244))) (node (node (node (lf 73735) (lf 128649974431751) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 1103489669972656136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 2214731785) (lf 126452293746699) (lf 2214731785) (lf 2214731785)) (node (lf 1515697) (lf 1053958868151468084) (lf 1515697) (lf 1515697)) (node (lf 14967062734) (lf 1103490771497566246) (lf 14967062734) (lf 14967062734)) (lf 3350935)) (node (node (lf 14563942549) (lf 8043735265026314502172) (lf 14563942549) (lf 14563942549)) (node (lf 14564335753) (lf 1053968763756265526) (lf 14564335753) (lf 14564335753)) (node (lf 1925227) (lf 909828288926007304) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 2885984291) (lf 963882476215304232) (lf 2885984291) (lf 2885984291)) (node (lf 16040730831) (lf 8412697199984778100822) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7231871364596804927524) (lf 811091) (lf 811091)) (lf 128649974317063))) (node (node (node (lf 1138699) (lf 963886874261880843) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 8634040091381441675308) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 1103512759985618956) (lf 8120901717) (lf 8120901717)) (lf 3178773)) (node (node (lf 7674638256168252833928) (lf 954848888546983964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1613893) (lf 119855223881780) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1103496269726875696) (lf 6913024067) (lf 6913024067)) (lf 3391821)) (node (node (lf 85232590831888008332066826) (lf 8634058096983858167836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 120410416439491) (lf 954875279644983372) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458493610) (lf 7453223273088327909388) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3449251)) (node (node (lf 29140078370853) (lf 1035945568885194792) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948559) (lf 1053959969005453398) (lf 16174948559) (lf 16174948559)) (node (lf 2007269) (lf 828759099599880230) (lf 2007269) (lf 2007269)) (lf 1026915279751708679)))) (node (node (node (node (lf 1597575) (lf 117656804573236) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1117021358502264872) (lf 56628540137507) (lf 56628540137507)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 8191264189316566958122) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112710479093893) (lf 117656804900950) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 1103472078994309146) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 85765531271196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377182341) (lf 1080976068271767606) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1103512763877933126) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 88521223397517) (lf 94561624227880) (lf 88521223397517) (lf 88521223397517)) (node (lf 121509793849541) (lf 8043744303011894837332) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 8191246162823429537812) (lf 69826572574799) (lf 69826572574799)) (lf 918820095219302428))) (node (node (node (lf 4630814725) (lf 131950724382772) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 918828887084285996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9003002018649834406036) (lf 1117021358905032810) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 8191327257303536304202) (lf 3195139) (lf 3195139))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759362289686) (lf 963882476215304244) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6376087639) (lf 134702523777060) (lf 6376087639) (lf 6376087639)) (lf 3309873)) (node (node (lf 117657878806662) (lf 1035913683047727132) (lf 117657878806662) (lf 117657878806662)) (node (lf 1630405) (lf 1117010363385823286) (lf 1630405) (lf 1630405)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 6375596059) (lf 126450682724392) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713584) (lf 7674611231267590848538) (lf 202317723713584) (lf 202317723713584)) (lf 85770967695388))) (node (node (node (lf 1122439) (lf 136347495350283) (lf 1122439) (lf 1122439)) (node (lf 3288702989) (lf 918828890439909420) (lf 3288702989) (lf 3288702989)) (node (lf 122609976533143) (lf 1103500665089097736) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 5436088337) (lf 128651317035015) (lf 5436088337) (lf 5436088337)) (node (lf 1597507) (lf 981902372551442484) (lf 1597507) (lf 1597507)) (node (lf 6376005665) (lf 1103503965637296166) (lf 6376005665) (lf 6376005665)) (lf 3227973)) (node (node (lf 12416458889) (lf 8855392004271011168284) (lf 12416458889) (lf 12416458889)) (node (lf 1663051) (lf 1080992560946430006) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 7453367386077380771848) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441009)) (node (node (lf 11476967587) (lf 1080976068271767592) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 981902374967394390) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 8191102056431446442020) (lf 2023669) (lf 2023669)) (lf 8456044551))) (node (node (node (lf 614411) (lf 1053958868151468043) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 8412697176895033917484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384981) (lf 134702523645972) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 1812127763) (lf 1053928081825529884) (lf 1812127763) (lf 1812127763)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 14698127515) (lf 8486529180390187106332) (lf 14698127515) (lf 14698127515)) (node (lf 8043708269824413548682) (lf 8486484170782192386124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 7453250294686092181516) (lf 15906726117) (lf 15906726117)) (lf 3187075)) (node (node (lf 55528894275589) (lf 117656200593448) (lf 55528894275589) (lf 55528894275589)) (node (lf 16174948497) (lf 8486529214475047567450) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 909828290939273254) (lf 8121147495) (lf 8121147495)) (lf 1035922479140667403))))))
set_option maxRecDepth 524288 in
private def p30997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc1b2408f80f2023a3a2c3eb07250da603f83688e731ddc3b447338eee1d1238bc7770e2d1b463bb86d08def1ddc39c41038f06040a377c7830ded1ace3c186b28d1f1e0c34746418ede190233dc76f0cf519a63bf86688c771dfc31d46d98efe1bba365c6d90d951ade36c86b68e631ccc39847258e661c92388c7330e211bf639986fc8e8f1d8c3a747418ec61d1a37dc7630df51cee3b1873a8c8f1e1c32347298f0e1d22383c7870e811b5e36b87068dc31b5c37042d58e520b52393c7290eb11a6e394869a8e371d5c39346dd8eae1c6a34bc7570d2d18fe3c0863e8dab1e0436e46998f021a622eec76d0bb919d63b585dc8c8f1d942ee42d58daa0b52081c6750205003e323800e8c87190c00746418c82003a31fc63f001d18ee31d800e9e97035c02b8f4a9da703fc02c8ed29d3b12dc74e4f49836e3d220f4c61303d10dfe043837e815b020405640a9810202a21c0c08707010e1604383848453018c114422b80c608aa125c085049510fe2fc843e827f018409f40a78102029a052c081014902ae04080aa8a4317dc29044458bf21112220c5f9088110f62fc843c888717e422146298bea18a2087c083021d060e0418182845b018c1164f4d8d2a07227a5cee500d13d2603d80fd030e05d27a3c50d00551aee2c586308d5b1aec3564f458b1e0eba342c0ff037a01ec329877f0d0a05d219dc06506753d0e26b84d91e83106c2554f3f8b0609f279ec4c514e100e603c80d304ba00e4046413981f604e279dc02706413ce60fd8e529e5307740318f289e6f00a41904f3583ba083a799c33908d119be1ef853e817f19bc05f4f3181ea0f4c0654f2f81ea3cb61ea80ca8d3b1a740484f2b8b760fc2794c53904513c9e37186529e4b1b94378c7810de13c8e04280ca8707021c1c142a38546032a790c0571e413b6e05f8edb02753c860358009064d0e1e04383869e3f285c50e85a114493c7601780909e37195c3574f19877a015c17283289e2f015c1944f158dfe0fc2339c673017d3c4e02b813a9e2304140974f0f8a82083a334c669017d1d9e3c187670bb92d665ae859716b13c3632b86bc9e171a043444ebf801e02fc75f863e8d631ca435846df8ede1b7a784c1df04f91bb636b86ec8d3b1a7405f4f07809209ac782c1df041519ae33580be9dcb3b940e44f0380ae033c046806b1e03195c3314eff881a12fc24a4efd880e10b211fc07d047d3bee35487849df33bd43bc46a98ef21d8c35482369db3020407382711db13bde0e681ae9deb1d8c3544ef38e3e1252326c64d0e2139d673a84e49de31e2438fc7830e3d3bbe2728eed9cea187a3bac7770ee919c633880be8e331c64399878e8e171e0c3854eeb8c0e131431b46798cf21e0432a4ee987ae032a773c3e309ad1aae3bf86aa8d3f1dbc34f4ee58d2a195e3b786568cc31e0433046b98d720a62771ce4b0e693b8628b8ec78bba3b1c39a4ed980920292350c7810d59076602d81d88d3b19a43bf865e8c8b245449581fd12fd18f60208043036501b634e86a10c7a191432986eb00d919b633680be80db3b6403646e78ede1b9a76fc6a10e521baa0ecc1d904451aee3c086ba9dbb021c1e880ca8d031dbc3404edb8d021dbc33646bf8c8a1afa76cc00906513b5e024820a9dab168451a467d8efe19f2113c063044d1a2e3ab868a9d973b2c34e4ed3837a04e2768c545041d3b3e3bf869c8d0f1e0434346e38efe1b8a75fc7810cd51a4606e81c9017e3afc3484ecd8cfa3b2e3bf86529d931e0433c4ec78f0e1d92731c0871cc53b1632286a09d87157c3a5c78904271e0c3a5420d841a005c1094ec1852e1ae605f86b91d7f1dfc3344ebd80c6077411347618f1a16fc325c64b0ec13aee2fe8eab0c693ae600c8029041539362fe8e4c8f0b17f430e46518f0a19443b8861c8da717e418984b50879193e32786d283d317e423e862883cf079c0f485f29d6f12e47404eb5885e1c4430f864d8c9a1dea755ceab0f093ace04c83b89d6317fc30d4eaf8bfa18da756c7730d8b1e0c3624eab8ca21dc430f4ea98bfa187a753ce6500553a9627284050e5a3a8e386842e9d43182431b46cd8f0e1b3274fc4e30e161e0c3954e9d83963a6e09481ae9d3317e4209847f096e04a421f4e9785a2244a74ac407085d3a4e25886309d23244c1688a329d1f0aac746c21d05791da63b485dc9d170ff42e7470d8eee1c32744c7090e3b1e1c38e4e878e3a1e1c3b846498c921b4415f4e858bba1c843bb87688e271e1c3894e83854a032a740c1cf013206c273fc5e11cad39f6183800f0db61dfc31d4e7b8b0212c41ba83ae9cf318cc2de87850f0e1d6a73bc61b09c639d63ba87770e5939ce202842c9ce307840ef82cc9cdf0b34736c08503be092a235c2ef08d539ae04383d905de0e1a000c009000a00041df844d064e04ec734c6e90d071d5c3414e67818e03240154e6583c2078c2f94e6387b60e1a730c61309a9368e1f180ca9b3f0f542694d959b4636542268d9e9cbf13042734e5d8b1e18c2235c08707b20dfa232c46b0bd2119272dc3d509ad39662f18e57897218c272ac3630ac5394e30e85171ca31dcc39bc7830e6d393e1b184989c9b187431a87711c971e1c3c2410f821e060a724c47508ee2e9a723c6030c3d391620b8419005508b60f2822c9c8712fc720c40d0925) (ReplayFast.packedGroup 6 0x3bac464c4e5116b1cc43c748a588e23bac217887d8e1a1e2a435c41b094d066e0cd8fc28fff165c31a419b83363efc45a419b9192229403f807b11ae3f9439186fb0e8e1ffc0cd887d00f23f1c25c901310d51ffe7d38fbd11963eec435419b80fe01ec46b88c9114a3f9439187470336233c2fa84b70ffe3efe0cd8551119d3ede20a86d29193066c46784b30bea18c47df88cb11ae01fc03e8fb70b06163c4648fcf10d5406e3a886fd1f75406620a843c9f7f12cc0cd88cf0bea3efc31850178afa18c2800c2c30c513fd62c686309fdf14547dac6f70e991ffe45a8fb911923ed43ff8fd98b0618c27e8c0e901513f1e0cd8f15119d224e26084e4906312bc20a843e8f5b1dcc754419b83361dcc800419b9fde22d4109819b1f7223220cdc21303363e9c449871f11ae01ec03f8fe5114a3ed43ff863100f601f441882d10f5a091c0bf8ca091271c7c37788d700f601fc449419b8e3e1bbc46b807b00fe066c449cfc71fe9066e465871f0dde066c03f889310fa3f4422182f70e8a0c4c43548939fde22d4109871f0dde066c46b85fd00f601fc23b8fa31f76186c4528fb510d61dec1ba87ff1f7a1cc480a82f71cf63f641f387ad09c613a425e81951126129280ac70b0e6e14542eb842ca0270bfc1cb5011880a403e385842ca01b105422150098bee18c27f7d0010ee61bbc7f7886b1f76153c4654fef9fde0bdc03f90010ee61c7c03d819b201e21f47d188a5201a11dc3bd873109623ed43ff8fc31fb3028c7ec4fef80fe40043b9871f00f6066c807887d1f46229480684770ee2392c109870b11ae01f421684030bae40444358fef096217f42808375094a40242b95011a0021dcc377807f00f20e5a807c8d700f601fc7e88fe5114a12bc18b8442a01b235c03f807d0b1616142bf886b119623247e7cfbb1f9e3fea805c413088140262c99007897a18ca802c7470ac9400e209843ea0031e1446b431d863a14827ffc24705993fee2cb85629fef14042b9468f8bca18c20cdc68f10fa11dc0898fdf0226066c347887d08ee224c7fb88a500fe01e403e84e3097a3fec3b986ef0e16084c21785d7072a159443588c91ffb12c41ba84a49ff7235c347887d1ff311dc7544fcf8e521bd2449cff7114a235c201841b085e224c38584c51ddb1cac271468f82523f0a0cdceed10fa066c23a88931d323f0a0cdc8d70bfa186c3b987711c9618dc776887d0e3e3f44347811311ae01ec03c84bd0982137c452819b095e3f3c2534ff5914a3f9626084969fa301ec03f8403082a3f42776c8d70bfa11dc7768ff51fc93fde03d807f1f46101c751cea30e413fd626f847711ae17f430f88d71fe717f43b88ff19c9618da7f7c56511913f9623b8fe509c93fb618a83b89fcb235c26288930982229423b85fd1fca3fae3b9861e9fd312c47f3c5f70d753f9620d84bd022601ec03c868f03361eb47f1c4b31fc305fc2534fdf8e561cb43858775085e174c30f4fdd8a0a140c0154fdb88ee10bc216811305ee3f660da83b903860f9c2744fd7882a12927eac07f00fa158a7e9c5df0c613f4624c88a49f9f05fc3d64fcd825210fa7e5c2470ae93f1e03f8079095e12c443e886b1f760e5c7e388ca9f9305740d74fc785fe153c45a4fc39f861eb27e2c6fb0e453f0e16888309f830a842e74fbf8b123eda7dec5810b1623247dc88b49f7701fc03c8fae9f7301fc03e8fa49f6f1ffc7dac2cf10613ece30d8fb18eea1d327d7c3eb07293eb677f8fab8e423ea63ba861e9f4f01fc03e85850afa22d44648fa589de15927d1c40709313e8604080e501953e7e00a820a9f3b12c4255469383921a4c0464f9b8096029a7ccc04d041d3e5e06d80cf01b236127cac3291f273c9c0344f2d81e63cb27c8c19301193e3e2fb820e9f1b141c2b94f8b81a60e3c01d80909f1300d41948f879e4e01aa7c2c041014d3e0e2c783b69ec33d841534f8181aa00ec1c880909ea315fc7a84f7f806601a27a3c50f1e8d3df625a85f90c613dee25b86309ef308c4037478784ea1e1a7bbc7390e42124a7bac40709251d8e01787629ee706240e44f3183923cc434a4f71878219a27b7c02f07223db60358f01011d3dae017806a9ed316042bc4f6780c2032a7b2c23f1e621aba7b1c03300d53d862c386309ebf161c72b4f5d8b6a16cc7adc5070af13d6623d84130da53d5e17083268b5716ac0654105820a04fa7aac0611dd11a4e33086929ea70f8c2da4f518a0215e27a7c57d0af13cc632b806a9e5712d421f4f1d8a6e0cea78bc13b0b931a0c32143a98b9218c20d5c0e903560ea40534f158bea18c2789c6691e293c0e215811e8e4f39c410545a78e4e169a13bc2770c611dbe06c876e9d8b3b1432d80709dbf0b841944787875602a23c1c58304f51e062c086308eff1c74249477781d20e9c05441a9835218c23b7c5bb07860fc23b6c65700d11dae39884e28ed33b7c194469d80f21a723b2c0e11e5501b602e806c8ec701e47814139837204e23acc0651e611d5e0dc8f128e9f0efc78b474980f23c72034c05700d101be02b806e80d7015c035407180ae01c20bac07b02e9024603c8090848301f4120417780f605da195c05d06550ca602e8328811b01e4046436780fe0d9a193c05d064d0cb602e832c82f301ec0bc422580b60892111c05b044504ee02c813a86cb)) (q (ReplayFast.packedGroup 6 0x1f9c41b882b1f721d4c35b826303f21f2235ac7c922da21148b788370b0615fc8b987e710561ad40fc86f71f86152c0cd516fa2de45c40cd51758b2e16fa8b7d16f04261d742ca85bea2e345b42a58844a2df45b48b78844a2db1f248b8916d1026180c30e87730d6645cc41b8597109945ce03c807d22e945b603f807900fa45b42df85630fce1d7441b86b30afe45ca8bac5830afe1f9c8b9c82b03f2098a8b8c74d0eea18743018812a2df01fc8518fb90336150c415516d8b1a16242c1882b107a20dc7dc82130eba16fa8b5c48308c945a60fc8fc2a2cf1cdc3535165804a0054107516386fe3d428b0c0d900d9457e170832a9f2b04140b8406d9f2a01b28aec04d025d456e17f9040a2b30b441698a3aa2af182c30086071871455639087250dee1e3c28b85d10c6d454e08c88a4a2a3146c84c85be9f0b038c7c2514f9216244c17f890ca29b1054253450b8a1600aa896c5fd2259452e171838b06c945260f2824aa28f14e4115514587b6128426b51438b0214341b98572a28345048a1890703f6244a8a1c1f703f224a28a0c8ef11fa07f4478513f848e09ea89ec59d0c6a1e2c3688733057a17642964fbd89da3f0c2ce8fbca277079c11451398096029289bc07b01fe06f475f50bd8bfe13b485e861ca26b11dc23a8874a267444430e50d38a4e434a898c4b9036944be0cf80a6a01f101c807512d9d5618ca895c48f09a544a625081829db706e406e8eda8d63082c2904671847e1ac4338469381a21a4a893c1c108a604ea326c4050c02193430d512589620ed2891c19301a2023a890d0351135447e3bc86208a571674295511d8c02187a326c64d0859446e81d8784a2330b443d141d98512076288bcff30f0944562c486309acb35941c78d34a227186c888c6470ee1443e2f685e708d1443628f8f98a217442c11882351c1e17346fc510b9bba37bc11985cd1bc9442616887b68a3b147431851078bfa18ca882c3750ae5440e2c780a3077139d673a8620a1fb032400f90fca2030b941b250ff895e18c287ec5870afa0e027cac00d000e3e5287dc4ed0a2943e632986e3064d43d615590f49f130b847c44d53845e08c46a950f79e1a0a62876c0c900ca018426c90ed09ad43d62768fc30c1a3b1a879c0c90c261362878c6d5060d38ce1618e32a1d70194030805f1ad234ec2268d629c671234875806100ca11940318e391c6636cc702844d0c521844877c89110a208743e850ed883611a2875c0c920ba1362874c63721cf1dac3c750e58966438e0bf81aea1c307dc0fd87f8a1bf12cc3184de3846608c46f150dd803a083a749c58f1d25436e24e837ea1b3005c1134f218cb21ba4790406d80da088a86bc47512cd43560ea90d3851a088a868c4b7087902f619480bd04451db63b687028047006400f80230052391422050cf8dbe1bca866c0c50b6d432e1d090c985da0dfa863c28701a619b2862c1e7044d430e250846aa1831d1c39150bf80c608a401080caa17b1dcc39b8514a177121c36950b98bb20aea85bc4ef0a293ab685b873b0a2e17442ec861d1d5a0aea85bc6c70ef20aec2ea861ca04b130481285d70ba6157c3a58632a04b130481290a6a16b07ec15d86c70d921cec38885170bae10ba859c5d708521462858c62f036206bc02380a8a15f0dd41db50ad8dfa1cf2855c597215313bc7f7cfef0abd429e2608492a14b13bc39a87290abd428e2ca84f50abd42862c780a304f9427e186831b00553cee00a8f3a9eb7021c0428f5aa13b0a3c2df509b9bea37fc2ad8e06a1331bdc3af50978d8a0aea84ac1130575424e2758e52a123122c314508f83f2146a846c087010612cc254508b9c9618d2844c7110859421e1b18e42a10b12e41da50838af215ec2be85b4a103164c31a507f8906119a009c08100260214010820f04fd41f6040808504fa09e42c69066a0f71cec3635069810202141509068a0f318bc13e50778c06187283ac6151e6541ce2778516a0e30d8c2494da583f608746d2506d810e020c257906ca0df0d8c2b2506d882a12aa835c131057d14c629885f2a0d3162413e506780260084107477d8efa1872832c60320c91926324878aa0cb0afc30f877d8c9e1df2831c4c10929418604380831e81417e017806b1e021d2282ec6130c51416e39c878a890b184c2428628a0b3012c054467180fa0a0c338505783ba08a282acf2506d1414e07a840090d712c44354dd3846207541004dd19ba638fc26f8dd09ba7136c2708dd2a0a3039c13380a8a09f181431a504d81e2032a825c4ef1ca541262038494a08f146c822ce510c3940d60309034a087106c7f0504189de146281fcfb10ac140f62df903b8c961de281cc2e5078a3e1e7c38326a06f3bc424a503580ca1192819c3bf1f260cb2818c0d900d53c0e01e8f02a05f16042ba4679885601ac33c811e87570eac0548589080140b6018806a9db7016476d4f0b837a05d4785813a9e373c6c11f425783ae095c11f502b818a16ca814c29f0b1e026c13e46ad85060a5c356823ea04f042c09f50258e4a1e3c39187470b2e157c811c5d10c65408625c80a30369407e1c584e2a03b0fac73c50138b3a39e2752c4711d493f1e0e184e49f8713b428b4fbf880a11c42174fbd8a5a1c1c39a48a5880a22927d3c7370a2d3b862768ee091af11c4467c4c51197) (ReplayFast.packedGroup 6 0x11dc8538e8908593ed62778fb50a2946262d08e4ca30f168475d5185a02a1dca8c1c4c118253c4e0708f12a303130488b4d9983f636628bfc4ef1e7145c600c820e9d0f3a1c30e500589de4014391439d810e0a848a68387003e0bc417982ed22e245ec316839d0b9e0b142f985350b6d45ee1dc917987fa032a8b8c2a1229a021c04d80caa29b0fd48a5c3dd0b9d44fe23b8432a2473e540b75121853e0a027dacfb50ac9440e7858566a18f16545e450af9fe6187a2b3c4f50b42159a848c597225940ce1649032a087392c70f503389624096253901b8bc618c27fbc5971d753f867558eea9f9f3fec2cb8fb18e8e1e3431a4f91925a2b5c5878ae5114a065446b4f6f84121482790c7750f093c2e39c874c9c3f16748274e1d851e0a0270dc2d112dd38667d88eb09bc30b444ae4dd3a2e21d326e5c46f08ee11c48904dbf8bfa394a6c8c7111f7d32de1a18d8e8f430b443d04cb5996a136c2708cb69b1f14fc2aa4d838bfa180c55d4d7f88ee11c45744d779d52391c55d4cb5996a137c6964d758a9216da295c6050a5535ce06d8f209ae301e48634d6d81b640ca3b2c3c30ec922a62c1913e912f165c8124837896242ba401c0331ba51fae07f8f0a806f00dc7c847d381aa3dba13ac4b304e91f16257914c8f0f0ef48a54749806e448a2b6c4b922050eae161909084df12cc821426d81d21e1a09cc059027109a60678748835715fc7fb40b785861212056c047035502ae2c4857d0b0e02bc05680c5015602a46de8019070902b62c4857d0b0e02bc1c183811b7a006405640af912e220405440038d6a0eac001857d0b0645ba001c3ab0d6a01fc03c87d30ada09bc3f58d910f8a45bc03c807d00fe35fc41b80af000602dc126858d04da09a445d8d771b063ee40fd82990ea21af437e8657072a01a469984db06b6363a3e2c26f0fd601e403f85890b0a1ad43e2820d1aed1f162c285890f891fae35a83ab0fa61fac401916e914f0e0c1c0841505da110a401c5850d6a0eac3e987eb04de20dc1c4862f00f201f445488a700f601e48a48d4f07ba0f64125802903d60e140bf84a71ada35cc6b885e91005353e1c1838105e23f82454c6b507561f4c3f59178914f08343e28d749103005c125406d8a4e01b23f5c56d106e18bc03f80790b1a162445d8fb90ea21bf41cb82ff11020b443f588a90f6909be35a83ab0fa6229c6a780e901ca15b41378837071236fc3178275059e1fac3fa84c1102136fe03f807d015a005c1258e1f1c36137c6e54d4f8ada09bc8b78837071202a402380ab20b218bc03d807f0b0a0b3c3fd82751f721fd43a8872509323e8c20184430fe109d60bf84a884df20dc317862b015e000c05b807f00f201f4126858d0b1209dc13a826f1176387c6f08e191f7207ec3a882990dfa1af41ca865700d2353c26d835b1c39229e35a83ab0fa620dc1c488a7018a0e0c1c080191b7e225c6de80ac9b7f162404b82d10f69229e41b8389114e02ac054801700320e141258dbd8c5e239e0bf84a70be20b323e2c7c503f607dc3fd48a78ada20dc1c4862f00fe01e42c6858911763ee43a886fd072e0bdc17f8881114e029c3f588a9a29a22a426088e68adb0b3c2b648a78032011c8068384912f0314125802907011f4e1d586b5097a1faa3e2c7d303fa1f12401c5270a7e066a3f5c2d1059e15b43f587b50b121e5a3f5c8370c5e01ec03f8079112e200c2c287fb1f721d4437e8725072e125c17b82ff0fea1fac3f84897906e18bc03d807f00f216342c488bb1f721d4437e8725072e125c17b82ff115222043f5c4150e5f04a4221456d91b2162440043ab8d6a20dc317807b00fe01f47e7856d097a1fac80d8497114e225c37d872f059e45ec400817f07d6139c0e181b104de025c04e8dbd1b7e0f6c1d5517d87d6138a80dc8370e461bec7dd47eb8ada1ad42c184bd059e225c37a8e4b0fd63a8440848979f7620da2b6c6b51f9e20dc7dd86f90dea1c34725871d22fa460480d917f0c5e05fc82184a7095217c4166856d112e3bac470501b8c5e01ec03f8583203621fc17f8fa3114e05fc82184a7112e100c238842ca3033f3c41b8fbb22fa1bd438e862f00f601fc8a6917f0b0623847f288a6a2ff0b3c03d807f10223f943fa517d9f9e45ee16882cf0f62160c3cb517985a20b3c3cb5177a0361fec2bf8800a03716342c188b89f9f20dc1678fcf0b1a406c03f807d1f723fec4614fcf80fe01f47e78810a2e71d348b6c7750c3945360bf914c906f20dc2c6858b22d920de41b88690b1e0b3c3fd516f859e200a8b6c2cf0fdd20de16788370b06163c4378fb909de1d3437b86b70f9d20de3f7858110023ee4277874d0dee1f1435bc1fb0a2d1ad635b883d0d6a20dc40b858f22d920de8b9916f10561adc41e86b500fe01e41ca86f50e523ee441b858322d945ce8b7882b0d6e20f48b983eb102d45ce35a858f0b021f9c41b8fb909de1d3412d91718dee145a8b7c6b7107a1ad42c6916d8fce0a4c3e448219f56390a35bc62f00f601fc03c857d0b0e161441b881710563ee43a886fd0e4a0e5c17b82ff103a1adc41184991c86100c410875388f610f235bc62f0afa20dc2c2882b1f721d4437e807f00f2161c40b839705fe207417b874d0eea105421e846f090e11ec422911d10411ad603c807d0d6a20f42c4857d0b0a))) (q (q (ReplayFast.packedGroup 6 0x472c8e4835f12ae46ec17f91cd132626542fe90bd1312475c30f87730e1610cc15c90b2a3af11bc23991df12d542ce30f87730e6e1c2c859842ca39b0b447c851bb85a225324abcfa505a21d343a886f70dfa47743ba89510f0a254a2b3cf912392159c16889808acf3e448e4856705a225622b3cf91047a47241af85670a8e0b444c3893d12fe0aac4ab8405016e259a2b3cf91047a47241af82d1130a261c2b391a78a9225fa2b3c5fd0acd3e4611e835f23763e4456b8add1f4a1d1c3c691a715b647342d0854715a9473655586090c69469e1af823d234e2b5a7c8c0a1239647248eb892d161e2b1c8e68b0d016e3e428e6c2ff0bfa42f458191cd08de11cc57291df8836440a8e6c35f1fd61bbc38591cca3af0a8411e835f1f4a1d343a886f70dfa475c8eec2ff22b60e5c0f780890501475e1af823d1f4a1d1c3c68acd23ae2b2c8ed85471589476e2d0904ea3af0d7c8d3d1a71f4946ee1af8b0123ae2bfc8dd854715f146ee57d823d237547663a3878d209d475e2a48b010bfa2bec11e835f15f2159e8b98566a3ab11c45f051d388e22f9a8e8c2ff1ce5473e49089291f6b0bfc7da51cd886606641cb51cb85de0f641c051c9896640960bf9024a29b010c050827687471a3c1664277854209ec13e914d074609dc1c385e5004e43760c182cc814312c4804804306da021c150902904f609f405090dd0195471e2a2819aa38b184429f51c38c2a14fa8dcc0871c8a10f421f82ed024a00aa832c2ab20c946be1c383d1077140ce2628bd69ddb1d3437b90b686d71c7c7764043808640cc1b551ad85560aea1b5c2432326021c1b55193803e464a1b5c1cd2042049c090802b05da0dac2b6919d87f6032a8bcc407233944ce8bc82a12266453400f8386a35346a4588519f8e521d6a802caff200a2c528bcc08707ba0e1c00f82ed22f215b28cec61f0ee61c2c38f842f1f46044c0b981b2a32703241c34fdb89721dcc3bd870b0e623f6a8bdd18d09821c943c78632a267028c25c808705423f048a6839b22f5440e30a84629f6713d42ff91329d47184c231495789ea181488145118e221cf2021d033047a0d7c8c980430a22255c1cf82d1233a25721cfcad1073e2b5a4abcea3233e255c7d991ad1ff61d347fcc7751ff146b616884771c3215144c74fb385a22654743897692af467c4ab8fb30a8a3fec3a68775112e2bbc23b8eb09f672bdc499840708ee46b42b285d11f65467e8cf82d1235e264a8cfd1a916193a8e8cf91b905a23a8c4cc91bb0a8a262a8cfd19f1621470603991bf9e421e2a8dec5ed0bce118a8ddc6050b423ec42b351b996263a1c57951b78eea3aa28dac10b0305255e2a28956a367176c21751ad880e1d343a8870d0e4a46b2288c043232640cc1af823d0a2146c6168895ea34b0f742d9519f85a2265a8c5c2d113253ece30d87730e161c7c8d64511a316469428882d12339144628882d1235e11dc7d98897233e261a7d9c97d1ff617f47d951af92f6225c4cd451185a226642888982a34b46946f051ab8ee618728d2c2d112ee265474389929d4730f460891ab1876463420384771d45462e8c591a515a20e7e1cf8adca34f17f48b951a5a34e46a423b91b1235e469449951b195da225c58051af89de15943a687510eea1c343928ea90c362bdc2e991ad9f46063c21751a995ea225c58a51a795e62c4c57e9005a00a46328cfc4ef0aca1d343ba8620a33711dc7234e199c32428a8cac2d11305010e8ca83d106d6032481991930aa2010a8c7c2d1131d3bc61098e1d8eba16f26efc2d112f9255e5858b0f15ae2bc458184c1231a3bc4039c6050b3a18ca021c5f50c620e8c11e835f00e6010a1cfc89715b101ce039854b073d158e1688986873f0e7c2b182d12336255a6cbc4ef0d6d158e2b18ffb112e1d3416886f712e623ec4ba8c1d83f63f0a2b1c511180630748c690c10acd1446277856505a21d448c78978873f0b444c38999131e13bc851874d0dee1adc48240738a9601cc8cb85630e9a1d4410986f70e661c943ae91a9073e225c8c68ad8873f465c5768aef15e613bc30281099f8616fc117852c80e72c4c5808b090b2a428c3a682130dee1d747e185bf03de3872021c54b06be17d431883a3235e17d4318839f0746090c735822d0212010c0398045234d010e02191a680e701cc0294485a35a2f2a084c5110bea021c1af802b041e0b0c15984851b2e044c08485f30bf6377c8cf8eeb114a1e245d8871f23471034853519f97e627e45f18beb23462cea6efcc15144230cc8cf8bf716c612fc10e8dde9b2f365c6ccc48d0c51365e2fd8d971b320b444c088ff131225048d1c1fb2345365e4ca8bcf144230cc8cf8b63023208746cb51af95f62c2c5878ad715e2101c85387210e461bdc32591b1051e0a040f78fc3235d46c62df859d235f152c58144818c2612042314d99943a308c8d58d98a32b40cc8ca51ad8b3a2f0a8d5c99102322f2a8d4c9c3112e26ea8d3c48d06b946561c3801f232a0a7c79151a5924e225c49751a3843a3ef28d0c2d11329467e51081fb184d46764ab89632337225c4af51998b2e16845e251978b2e16845825195870e007c04380cb03a20b0c16e5193a0660e728c8c71f214d463e392918d880e429a8c5cad715e22c345878e87880e429c2fe8e869d132bc45868b0f080e) (ReplayFast.packedGroup 6 0x3a1c911c2cf153d48867438b0ca43f1e2431a42598aa6096290ac2cf123947e616789109cb31684302863284b3153c12c80a106be010c72c91f9242a486490ed21b080e48741678750a43b13bc39282cf149e0aac30485dca4370b3c5435219859e2a4290ac35f1d0e485290bc2ab222548561af8477059e17f430f8773042648042a48a80a4230bfc80a52059d0e47fe1678a7ea3f339641af91f915ea463426087250f1e3a8455c51f986be47e47438a3108ee47ee2778ea90ee61cdc109851704aa3e928fcc35f1d85475e2778e8723ad47c60fc8e52a3af2b0423b91d69d873a1c5764e599d86453472c9065859e2a9a72cc4071cd60d7c8f88477059e247472c84b90c62177c83287210eea3ac42a48a9aa0cb11dc7218a7d08da29440989064a3e347bc1678a5f08ee36f28f7c2cf152545361678a889d8724cc5808af7162a101c23b8dbd159a39fc25c86310bca3b0c39087751d6242ce2a48b089d8711dc57b91931cd60d7c7d18e4302e62bac75b82cd047a45247918fa507ba1d348e18775240936f617f888191021c3c216404381420a844ab8383229a010c85042599b7a09648fd4dbd830a02848a6838307a20f747e0425985a209623a8d18d150d09660c280a106be36f43a8914d05a6456451e8259240247fa3a8c35f07060e141e883dd1f821ac4761425985a61d4439282589ff305cc76ac2a9059936f60c280a11b7a45341af82d3147a09647fc87209b7b0e0c1c283d107ba3f0435891f084b3463451840a19daa02842c485871b7a096485985891a9d47a60fb89e6a1670b4476ac0a10b12161c6de82591d2f28b4169892284b302842c385891b7a09648f4858923f5096612c82cf04b202842c485871b7a3b5474b91f92422247405085892166151c48d50b3814216242c389090c120aac17f84ef2396109c85987350e7a191c3888403080a10cc487846f220542ce05085890b0a47ba213c2ff09de0ae4859915b084e3b1a908c2d104b147e605085890b0e36f48dd82589d2f02842c485871b7a09642c28e969dab16142c4835f1daa47e4168891524222472909c1fb136147e62c3858923770b444854ed58b0a162474b4259814216242c38dbd0b0a0d7c76a8fef23f20bfc8f58fa504b209548dd51eb85fe47aa908d2010e9a1bdc8f751f98b0e0b4c49051ed85a6247a76aced50141479e26286329b7b18bc7da8dbca3bf0b4c4954fef85a624a276ac5870b0a16241af8a3314560bfc2a485890b0a28cc2778ed51fdd409638387708a8313b42ff8e52814347b48f385410962028481291dea3db0b4405091e723d93a06258836d02fe239c1258e81003a3c8a8f3c541096240248f344a3894617ca8f3d1e723f2150405084b1204a12c490882cf1e2a246a908cf151261483e54f91fd859e2c328f3d1f90a8202848fe920f096240948f3520fa3fa47e42a084b101424094258921108ee483a908d02523c9483e27786210ee61cdc90851fda3f2150425891fd204a24b28fed1f90a8202842589025241e0d7c23b84ef23fa48468a08516a41f472449451fd8e6a1cec39487791f4a08f44738ea9126547e6050854105a2478c8f984b123fa13bc1af91f8a41b152476a520b962a168458352098c2a481e19c84629dab3b5451e52059d622c22440c73b216d15362ff861c8a83220447380a10a8215348efcd4f1245473e53482cf15ad15362a080a10a99461e1f389138b26173a2a6c2d123d9150644088e70142461c8e791e7014222044739187239e244c2a0854d23be480e167891aa3bf0b3c8c4c91d23122452489c0a11102239c8c391cf2396477c8e782cf1216244c48d891d240624243c486090c6a16842a38914a3bf0b3c473890b122624748a785fd217a245490187730c3e11bc23991df121d480e39b91eea39f0d7c4998907125a473c2a0892b23b316848ec9200a39f0d7c496892112520bfc27791cf2297145412c914a91cf12cc47351878142461c8fdc2d123c5461e16880a123f6461c2a69158a30f0b4c51e854108ee461c51a46b180520064358520189ea16842af51fb81420d7c8fd8ec3a3e613bc1699159147a28a43048ec30b4247fe2a38a34a3fb3c548ac51f1a3e613bc8f882ff05a628f423b91cca3f702841af91f309de47e61698a3d0bfa47e4761cec30c6947e62d08549146947de37b8514a3e70b4c51951f185a628aa7dac0af02fe07340d8488181423ed48f891f3110147d61678a68a3e747246a7c2cf12192206050854f110202bc8e589230966353c0bf81b106ee0f440d9832102a6055c1ae51f185a202847da91ed85a628b27dac0a10a9e08f41af8fb5239247a48e491ed23ca3e943a682cf0dee242c8f7d14122b547b6490890712520bfc7d291eb8e9a1d4437b86fd22b609841cb51e9925a479e1678916a3cb0b3c4894fb58142153c11e835f05a23ed48f1c2d3146d3ed61698a331f6a28aa8f0c403085d1ac617982ed0d613c3e02480a68acf0a3c13d40a18ace02848e482a112ae09ec13e8381009200a405380e91f823c3c2db51b7a36e1e2a8eec0e9014d475e17f91cd8a2a394475451bba2b6452e85683969bc3378456b4f9195aa3c86168895a8acf153c2b3495787a2452a2b3c5532392255c2b38f911bc208f48e4835f1f4a0b443a689631e4225824abc5530ace3e44150823d0142)) (q (ReplayFast.packedGroup 6 0xb3c51f8a5f14b60aac3018e8709823ea430f878b0ee618cc2ac87669f8b3f141c9528386c64632940c1af036603940544fab88ee3eaa93fc4071c9d49f61f592429f5717f47d5527b86c63a1a7d5cfab24f3101c831503fa07e18726f6cded15b549de1499236a4eb182489e52738556180c15e52719dd63a8459f5033a06649be1ed84d8a4db135471c526b803a032a934c08300420402933c5fd0c0617fc5ae5265961e13045784e9d896e04a474e90590365498e57a847515bd0dae77f84bf06d5498627a85950ac1497e30186011559497692d8af7097e2baa92dc4c509822b7a92cc101035e06cc00b81cf015146a65868af515960d8c8d45257818a134a92aca871dfe29ea929c2b1056600aa928c0c5054d46be8d783b6a483165c1f59240a49f0bb41c0524d8b2e441a925c363112e0b3c551524986c6225a8f1c4b723c5491e25b846f23ad491618b923ea03b165c80e52438b2e16f2920d0e7220d48fe25b812909121112809c5fd202502ae09480aaa47b0b3c542523b8a8a2a5a91cc1731c9d45b68b6875ea46f40f43c252338b3a16f290ec4b72013161480452058a8a2a02901c4c508ea44b28f9c5971c9947be0b98498a3c7122c8eb51ab82263a060e181ae9be312cc4738e811f6935e62fb858b1cad2d8e1f58df0922f0bb41c2425988260962358c5fd0c062d8a2d1c58b1ef9029638f84988143011c0524043a3e640cc1c183dd07a248942d180a1206647cc1c286b115f600a41c18019042203140548a3715e22b1c17682f100862c3c26089170c5e110c16981291259245e2fc8631096e24b44e0808b03f235e22d1d1f30b4640cc8d545a3a3e6028481980430b46245a8ebc129088945ce48b9172a327161c78a5033808612bc3e280a10bf218c42c4903322e7478c49650338bf212bc31885890f8a245a751c2d112fd39ae26090328143154c050425988fa3a8a050c25923e60e14179802907060f740508e6b06be45cc57a8b150982401458391d7157218545748e4323131c943c78ea0a2e709648f9838307ba0f44912825923e6010c8b985a3870a0bc417685a2a2e702844834b1783fa07ec4d7424b85a22632050c25923e60e1417682f10142010c2d18383070a00a41ee83d1244a0bcc0138e6b06be060c125872f23b229fe8ef8a348e5f28f416989328b4712dc397424ba40a040612582cc814309640219103070a00a41c183d107ba0bb417882df00322c5c8c985f906be462425b91b9088618c423781130006489453f84ef244a0b3c8f785fd22e6187c79c87730ee21dd436282130d9a3e942af85a301420aac3b382bb03ea07fc11f86af0d3e0764160805902021902050c0a1148947be912923294ff47bc2fe861f059e1dd40508a7ea313440c1c183d107ba48941c2802904960bcc0138e6b03060b342f591d707a20f7491282cf05a246226acce01046635628f9c0432207161c7be4259808617e425787c50c62162412c910323cb4564498510384b2010c25785f90c6216243e2890785a2480a12cc043082a12bc2fc86310b0e472c2c285890f8a0d7c8f282591252241c4999173125647ec23784752206249212cd1e5008612bc2fc863104b2010c2fc84af0c6216242c2841523e617f4244921d087909662c48258a42b07e44e351e5808617e425786310b0a16243e282d1242a17f48f284ef059e3ce44775215895e17e431885890f8a485291acf39133d48ce52886031e7226c2917c6150be548b6244843ea44317e42c490fe873b1d34399852c84ef12bc20a8051009a110a050c4c10f163aba021c043073a2b5c8fa80a104ee4882358c5850d614886021839d239e02848d5c38307ba0f449125133859e299a844c2cf14dd0e762a9854f07393f065688add24422b5258bc58507060e141e883dd1f821ac21cec04301422c5c84482771bda028413b80432462180c30e87730e6e0b3c5328d97134509de2c39133073a09da899c5872265422602180a106be2b4456e84c121112c5e02180a11cd60d7c1c1838507a20f74014801905e60bb4912824b245a2c5c9128ded859e29b258bc35f07a20f7491680c5244a02a41088b170c060f441ee922506be37b48eb85eb0c2a0b340b991ab0e3e48bc24c82cf081a2982917c2cf14c537b6912922e964f07f48f44b1796522ccc58b8b27148207f42608df11bda0e446bc5231859e2902917c2cf14de45cc533522d95a22b6c56e85fd0982401456a91d70c2a208456752258b123f02910c4c1200945ce2fe91732401487617b9179a08a42da410c47510414226802854915a94016900874b1cb13b0e844873c9d670b448f24e8989723aca48bc2cf05a2245a021c553008502ae0e681b48087028402185870b0a16241af80ab245248ac9128afb1d120bfc56340ab86be02840218589015616142c3838505da006401482110c5e45e47619005243a3a1c16784770bfa295c52282ff0556187c21387730e1644fa902c5eb23af089c29f5005a40a4862761cec323ae2b2c51d8af5200a130417f82551bd93b0e7618afea2f30d7c9169221229a419490a8477059e29443019178a45b2c545668b01147a2bdc17f8477080e10b48f5870f1f4a1cec12a915aa4430b4412cc2d31479010e2a982590142010c1af922924564894910922b95060b3c5785229961e489e1678aa0a44b) (ReplayFast.packedGroup 6 0x36360fc8b358c362a5e728907290430d8c410477f8efe1cd254ad08b0eb52a06303840d099a40dc31b409f813e44c253cc4b302fe0dc49434a5b896e48f2525c2ab0c1e1ce22c8c173035d0eae05b84e70756151c94c85911cd61a4c16181cd05ba18dc3c4870b0e3e292c1678a8d14e63bfc721817306c6296425c91931d6e0a9a525cae115f63bfc721817306c62b0c25c81af022604a47df8ad28d2747fc5764591a51617a41618d988a8f2a4c1678b008757139c2c884d50a8e29e459a84c10d260b0c0e68a970f121c2c38f8a81059e296c53b8a4b0c0e1034155876709da2a5430883ab0c5229a42378d8c95032b945638a81096e2b5c2388d8d85fe3bf2349cb350982061416181cd05ba3a141678f6103f607fc15c8dcf1b3a049c0828db303723d2c3498d5b1b1a03b40544f61858613047da4e8589824a5431b87890e3e084c94b8e85145e421c5154e8583f209544da83631f4923264648636966b48a42778b35059e29f452f8a51081a0d8c155860f1d0a390a59ac4ef15d628f456683631c861c8439186f70e8e159412a904122b60bdc8f18adc94f3151c2fa84b914f248a426082c3039a0b7454b87890e3e2a041678a771dfe05cc75b8f6095032b9477f81731d364a6a53cc4b92326151c2778b3509820b0c0e682dd051e29e494892950c6e1e34325917524b529e626084ef252e0b3c94e8a79149a2a04303840d0556416a94ec597242618e294bc4c1252a484c31b5291859e07ec15a89ad134a267c3039296a4b728e40fc89c2a4273b8c8394b358b22151c26a84e7166a484a91ec3ab0bd2122a909cf3d05863ed61068de89e7b2cec16792149677484c51e4b35897e49741678a7c952f3bac7508b3a95033bac7508b3c8a8f164454b8f0b245613bc79e8fb520662cd425b923d059e29c452286070556151c5408e590f121d9c201848aa47b28c42a38aef1cb21e2439b916913752cd654b8f0b166a1e2439b870b238a0b3c52b8a63134e07ec8ad51c595be2b44560909788e2474259aceeb1d422cd2819c4b923253cf654b85971e1618e43c6864b1e793ed691e8af29e7b0b0c0e6909d05b93c2e79e82cf24b52a5e54482cf15ed16462fa84e702fe12cc9458631080617b42f8841524d20b34080801d152e16447da9033212e3d0a54bd149047a05fc2598eb723263c8c1b68275097a368c1ef91c51e162a5c94d82cf14ee292c9488a950c0e0aac3c484ed0ecd4a6e5728ad72357235c8d588a4952f467c2cb85a1232e0b3c54b519fa5261d2c31c4f0ba33e3c2c914519f96260b3c5524f0b89de467c1678a9b14a218342ca82ab1e164a4a8cfca3d16121654128919f2525408e81185609ba713042cb863884a313bc2df825104b6374c949451985ee14625edc4c1098a2f6a94cc6070c122cda79ec4c11e794a5e7e0840d20b54a5630386091559122e094848b087d3ec67d8929389de1582948ceeb14f2387c53a528f8b2a2c22943d28724a54a360a1835c9f6b12cc0bf8fb509514a2e259817f1fc64a2693784aaa50f049c04f81b2a50b13d43068595249708742965241865e0bd291dc145029606ba90dc313247d46761f9919ca18343042af51f586c60e4a8d4c2ff1dfa144428d50b1818a136284bc0c5039a42c2844caa7114a29ea81dc6011f59407e1f184d2a03b40ec2e1438387b60e0a809c2930b7d403e1e883829f93165c91b439f957a2b4456b8363073d3a7e74f8efc9c3313140394a9da5021abe02581b28b83058c7e444fba12e1e22273c55109f635e470c84e7153a2c4456583eb161a28ec58a86af0b2e12f455c8fc10f1a192c2e0829313892a7692284fb1af2386427386af097a2a7423b9013201e42445668abb07d6180c73b500f958e1ac4807501396263eae2fe90ae953b12f455e8ad715ba3eac56c44e79af2491427d8e1902fe12cc35784bd153a0b3c5368a9f14ba2a9c5518a4f07d63f043c4878f0dde1cc427184e708e2070c53d81b108360224255835f07293f062cb86090c652a7692284fb0d5e12f46bc8e19059e3f0423b8a9d20264074301861f0ee21dec7258731249a138c1f58a5ea03b28fc9208a50a0272a745268aa50c06187c3b88e4b1cb248ea54ec6b1153a296c807c3eb1ced3f0625e8a6914de294c5358fab8bfa4072328c5fd0ca2493270cc4b3201137c61ed83808d5f05fc2598df1095113ee6bc924509f61abc5608ad115ea11dc57b854f15e60fac70c8fa98a8a2bba70cd23320763ac2357c4fb0d5e35e42a791a8901b12f427146af9af213ec357880d08ee153c7d4836324f62c4c70c854516113ea623b8acd15921304848480da48a2af41b185451f811abe5638b0f24ca153c58583eb2026151458144fb9af213ec90d82cf14ba2a9c54f854f249513ee92284fb059e298c5418a450c0611dc30f87711c96203211fc1d70c821abc11f480d951248142d0863489f735e40c284fb21111cb631d86db061113ee1678477080e4a1439683631d0e203452882ab0c063ea430f87730e161d9c216842f09f613f440887210602045c3218fab09261a2c26181748e5b0b3c23b86b115423ea430f872d0ee6407c8074fab859e101c7d58e4f1541407e23b84c1203e3a1a76ac23d1da94226943924523ea0d8c8448897059e153c5355287a48a0b3c52946fb8df61c3a942c40708ee)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c534838509de29dc2fe84c121223ce456f8a4d1486440c2068a3f0e720d8c3908e4295bf394420689a494ef29f42068dd294d32e7c544482184a2125c2f8928b14aa13bc1678ded0bba17f479c899f134a485c4d145dd9d0229ba128c4970be24a2c52a84ef05520eac92f925d04a228c45178a291ba210346cc4251892e17c4945925d04a2295492f84ef05520eac2ee8dd11b1a29a484884b7025207340d78173104129a625b925f14d22baa2eed25f24c636344dd4251892e17c49458a550bca0aa41d591ff24ba09445188a3d21222b7c7af8a3884a3497c2778d8d14ee271c1288adf09723d7c2ee4adfa4be13bc7d684072225177692f921515b22b9c0b98407039a06bc2ee81131b2129de2778ad115ee2b7c128840515e617747af871123890e1623a838514f929c609488a694ab295474c825494ab095425b84ef092e0aa42f883ab251629c45278a7b150e183c20687390e42295492a4a718756125c15484ef04aa17c494582cf096e2ae4574860f15ea29a620687390e423bfc52ac17302523bda453c4b7088606cc1d088a68a1718542f985098a12142a525d08920811dae2668ff28e331c6422c4497949629c48e6847508ee125c1678a771d3229a224bca4b239a11dc538876b09de2cec2fe8f39059e0e1474c89a2870b130423a848f1bda135491f812924360bdc74e830b14aa0e140b98363092e0ae46d051cd8ed6292c83291cd244e29c28e6ca710ed6292c2778b3b0bfa3ce490682cf1d32268c20391cca41b13bc2fe8f39059e269420691cd9ca2267a59dcb3b1d322cec25b8a710ed6292c09481cd035e05cc167903b14f929c652591cd08ea11dc5388ae51d322b5a538c76b241a130452585fd239a11d423b8a710756374474c8e3d9f6a26da128c59704a1374623a846f091e47fc92384d5096e0734094921b06160c640da8abf070a3f441b18dd11c79483652591cd16763a6423a8aeaa39b1dac5259065161e1dac52591cd147a13048488a39241a44b28f8ca391ebe28aa8e6c76b1496473425b81291d3207340d7817323e217f426090911b1a20862fe8821242b40ec57351f1896e073409481af02e63a648f84821a20626d441089b8a3e340ec57551cd8ed6292c59d906589823eaa7dac4ef23e13eb6567882115793aae0b98fac94e328bc74c8a2c941305cc81d476b8ed63a645044a459f6a145a504c76b211248ac525876b167628242fe908914e1109e30f87730e160bfc21384329413422457884ef146217f48f889ba8ed7292c1d58a4520821dac5048b9fa45617f45384a098756292c52290410ed630545ef84ef0c023ce45044a7189de3ce416789a68ed7498c92e8af715e213bc5188a71249a2bcc8818ac123f63aa48e6877b07161daa538cadf0c023aaa522ca4b1676419490a922b173e13bc1678a63148a29c490bc4051ca1485692e8af1173e17f45578eab1f823964579920b8a922bba832ca4b167605fc166906524160b3c6f6520ba516100c167920b14ee46de8db8eeaa41717f42778e51246941960bf823d075641948ffc4751afe2b3a832c4b30bfa4a6c30f87730ee2084c7258fa51d5e0d7c25e84a8973f11d423b8b9e9bdb11d423b8a609497095474c91ff04aa0eac6f6906502e6292c5408ae8a0cb1304166823d24e21e243c5821320ca0b3c54f8a4f14f613bc20691fca0cb2c3455c84ef0aca1d2c1b1920b162137b61d59064949737b4247840d1495482e8818acaa0cb419458a51ff875647fc8459089a4d205fc8448100a3ff09541d590412117422c5435041882a4a2a81dc4752075125e82083630e6a1c7424b51eb88f6400a8a5c2f7247d2cee12a8751245211dc8a58b3b152d452e23b82cf242a2a5a740ca89080e374e51e8e5114a1373e4e382cf13611d465378397859e2b7212ad14b0756373c12a8aa714762a7c2778e810be217945278397150e101c8fe87210f161d446e9836315463d7c52e439787562a9c0bf84b325163f8c25584bd09a20d7c40588071d42032c3c48eb7039e1bbc52e81b105fe02241cb4e8187562a9c7408a87080e13048f551fd8556182439c51eb949e0aac304905b1d413a061d5880b02fe12cc0808e81211305fc01484b304de106c26884ab24d63adc1c04e81954e422453d81131d02235a12acdcf23fa179415485f1075647ac16783ab161a2ae4277860904aa2bd420384c10e721c843c584931ba60d8c5888f5f159509561d58b0d09de05fc259928b1fc612ac268835f23fe095456551ff9086211c75b80caa3fb373c1d591ff23fa0eac8f582cf07562ae457a920b02e64622905c4c109de0b3411e874b233e2c442a4920aa3ff47ac8fe84ef059e05fc1668101096649a48ff92590226073445281b115d202bc7a051ff82fe2ae4166823d09663adc935836d095609d42f184bd1ebe1d2c58851eb859e2c528f1c58707714626260918924f11d2e2cb8fc10e9615828c9c2cf15c145d653282cf15a5452e1d584e7223f2a441678afea2230d8c3a2508b859e2bd2843c71d20913ed639d911e9ec348443b9425585fe47ac8a5856484a309443ae8737042641cc12a92929ddb3bb49494a97952e1882338c2830ce13a161678a429ca3180c90b4ded859e29ea525ca4b09de488a525c2cf24aa293c52587209b9f0eac6f64db3859e2b6a6ccd1111c8d) (ReplayFast.packedGroup 6 0xecc17b8317217a20a21d4c613090640d425e83a91086212c40d84771f550ea624183a90c9e40d425e85fb00ca018402f816902261a5423b8fdf0c3e138c3b983e70e16444c2194695a22e2222327d035038612f42fd851d039a1e8228ec4771ddd0ea60648483206a135c1d4861300c2017c0b481cd22110ea6309885d0556185446688e9206a12f422385fb0bbe006c0088113025e06140e684b30fb608746e383a90a3a0b04367864f0d8a1e4415d807303f6238c2a788bc8753018c02f8d3d09c235141d488cd11d20324031805f11c616d42ce8d4a8a3b233447480c900ca018c02f86950a3a0d741d488e30b6a16746e4451d80c600748868dc303f6147445e4dc780c6018402f8daf1a8e371c34ac0d70372072434a86570d0201ac002813aa3730734097516da2da16fa848c489212136ae2248daaa3571cdc1098fc323374a4c0f7823d04f5464e14788a8a2af387c084c4ed0f121e2c3c687370e66192c08451218bfe187482187709f97160c7e5511385ee0d72848c3170765406628985549fa3111c89a8471110508a629e82289f7b18147de4d73877e35ca59dc57d1fa120de0518b3a906b12cc41a448b896e122a18ec58b063903462c08836806f034401b417d896605f21d9c4af20310ec61d9862f07611da6293876921a542260dc8faca10b00d40354f8780d2001c11147579ae61a0c3ab800b000a3e1a830c29f019540f639b851aa03b407430e503789823a82811c09722410ede0408087076d3fce04180870955107e929802b024205ec20f8d509fdb038c0544e8189823a0220ec41d05e92a0e8ab8a829fc313047f94fd18b5215d27cfc083010a0b32029c12700a538b60438fd0951b0f5426c417d82fa2a32715cf43095113ee15584fa9c1b00947cf4bdd846638b2407cbdd101e2fd26b3ce0d1ace08cc7154fd185da00aa7d6c0fb02753e0e15082809ec3130453c4ef78ab60902755c2f106fd3a7625b91d69b2318dc7508d909bc7039c74e4d51827a044256fc4b3084605f456f8df109552b7e2598adf094e0e040be8e669a7f354469f8de31ba93a7686685ce8eef012c3bb4e3d89822a1a544ca89097e29f26a8ce3d1aa13a062628bdc9c7b08d41178d429c3b22c425f889e9ba72224238889e9ba312dc722802b024a10fa6d0c4bd14f1366605190849b2318145ad46258c4a184c3118d8d827e05b24f9c4c5098227ca6a8cdf71bc635426bbc5831e29139e2fe84e6973f12e47f641cb8396032a59dc4b91f052b7e25984a49543025c0d84a8d8846129a541c5ff17e113ee27d863494f346fc8834a77812e09f2534c58314e229a42fb85831cad29c62fb90de94d3091c28085830af215d41ee8a55010e0dfc00f80ca94ab025c14f827c9497165c73c48a79e7227b241cce9915d520d60bf84aa904313bc2af480f86c62df23d6c597207a3aa239cc7371c391ac61678acc8bbb181c38c863289cf181c3048b3e892f0b3c4d643858c0e133420690370c65095625b843e84a3139c1288255151a0b3c57d4255870a3a6427384970552095412885470d62109c34991750982101c2ee46b189ce0954128842709ce094412a8547070a09bc2acc4bd1f550e162738497055217c412a825125161ce425b83850d26151c35885fd1cd6187c20687730ee21c7c10987671c961564721473984a2139c24b85f1251609542a38e6b07561a4c15491750d6210142eec5fd0c3e3a1c3b9877104261d9c72585598aba15648114497892e3a6427384971496095412885dd08ea1ac68c98a72892f125c844825504a2139c2a3842720ca1a4a24bc25109ce125c12a83ab0bbb151c7358faa892f139c1288255075605fc25985470bfa125c1678fe114e5125e56991ab15c1109e23b9174875711dc23a8ba084ab139c12883ab223d094624b85f104aa12dc128838588de3f32128c49704a209541c284270e721ac42ee47398be205fc25b84ab1fc60f6c5384427870a09441d59222870b095412883ab161a0e1474c8af1156a180c25b8ae50252073475581ae870b125c128883504aa12dc15885f102fe4a2c7f184ab09a2229c096847b237109561288255070a11dc8e7438584aa09443588385084e17761678a83154213048574427892e094412a83850be23f8c25e86b1059e42bc550438584aa0944587838524ca3fcc6bb4385892e094456b8255106a20e42f8817f096612ac53c8ac71ec235da128c2511d321ce452a84ef070a11dc1678a6f0bfa3ce44d143858e720e1452a84ef092e179415482cf0bba208427785fd1e7239447fb89a3080e298c54284271ebe295a39cc2511d3229543d684770e7228b23d6c38514aa125c2f282a90f5a28c451e8a2d09823a1c848836323e11eb6277880f0bfa36344dd89b7080e1d9c3d6480f9576180c7da89c6870b094474c817f0966125c2f884ab04a209bc26884bd20c229542f58385101e11bc87681cd14f206bc0d883812396049c17684691fa24a3251fce8305b9203e167880f104313bc52885fd2469203e0bf84b30be212ac15486030c3e3fcc537880f084e29e452f438584a209bc25e8a55070a28f45168a291fe6466a1c2ca55070a11dc39ccadd0bfa38f21c2ca55070a2aec2fe8d8d13650e1624b8a5502fe12cc2f884ab06be180c7da91fb138d094652a8497055217c494582511042)) (q (ReplayFast.packedGroup 6 0x3d5a1b0c3bf089a3d5a110c3c505ca0c9a0b3c38f1ed904de0859128826b00c433c40c985c210ac18340c38a0215d202ac0d900d1006e00d8055026a030c064884a8187030c00d8055026e04d2064c46f236d030e00d8055026a11bc88e87711c963bac00d8055026a059c237815d0912058c88e87730e1622247df81190f7e180487280c909b2193c061416788de44743b88e4b0ee61c2c775848902cd04de23791b710c904d602a801b08de207c09a8113113e032426c8ea90ee61dc43bd870b1c961cc416882cf0fe604dc327912d09c6164c1f392251132493403988951122076e2838fca826f1e8c3e281db23c221d209ac01b00aa207c44f846f1f56227c06484d90c9e11bc24488750bfa186c3b9870b100e100c21787fd0f46018e25981cd21c5015602a82211135015600d80c909b2123423788e90d2a210c2448883119e0d843c9806500c6017c02a885d0fb604d4155840522a6229408d813686c31014303806500c6018402f84590bba34ec6d88db50e2a0f3429380d70e163e247394137826e188c6b18d49026e181c10c82171dd643a43c480df077e1d9c1748ebe8443123400dc22106c21e4475487711c963bac00d881f00c2017c312479186c2006c030805f08ea207c312c16905a207343d143618442006c06484d900ca018402f86250f2213142388e3321d6365444181691062070c45580310f26019402f80551dd62a043c4878f01fa1cdc38f87311c86397c1f380db06ba01ac17b8313062e194c43888bd06c21454279863a8f2300443c846258442006c00886250f23400444d462580c2017c26281690386232a2e0ce4b1dd5088600d801100c2017c0b481c30b82227c032805f08ea44743b9877b0e161cc4272864f10620884444401b8036212c417801b113e044c0088dd311123efc388877b113e44742e0d00111d1006e08985c1003613147198fd1098a3eac45288828037170408980c909b2004440f88750c4a006c3c890010d291e4623b85fd0c3e1dcc403870b23c1006e06484d91c66372c00d889a8c4b032426c864f111638cc2038dcb113610bc2fe8ff10e1117062e087d1103d17062e0864f0f42189471987908f4338cc3db45c1819213643d08e330b821e9c3dbc62510851e9e71984150c4a0b4441487b68b8310542e047a1882a032426c84c50b83201c40f43a9896605fc2e042219ce61e9c27441db9fc61e8a00fc0fb081e116200ec35f0ae5004646a87f901920ea426c881b0f4200742fd8011003e3eac061c61f0ef61cc43b887130ee61c7c3858055113e222445887e11f7e101428e8e431dfe138c08d8e5108b2115c06f81b905ca0f140b9888d03b6086489b401f919a219200dc05f1ad2018c7098e391f560b5c5ee87e08023032426c85e901860194031806100be015400f801b002212243698e131b6e35a471d882906fe029c0c18e3f1b26370403f82e5078a00bc06781bd00d6194c371867d0cd20ca41108ed291ab1e841d4801d08ea17a42379135223220a625b8fcc8ff31e8400e83a9105211bc23a87f8905f04a441743818ae20e02414c0c90752136440d87a1003a20a4466c5fb215d2236031805f1a9236ec03581871dc9214625b812924591ff608981190ffa21d2414c5e9105120be16887be903712f43d083a90bd2193c40d84c510530b447f187be82cf018402f88891f7e044c08c8167039a1efa40dc3a90f42193c25e85e9100f3f8c88c47fd891220c23fcd13510621f4609491188f57101422b47a18752207c42584c5003a189623a8faa803b0ea400e8843103e38cc262884a8c47035c798401d87520074311889b11063f442fd88e90d2a189445587a10c6e1014030805f0f121e3c385871f0e6210b47df9279214e138c2728113023205cc1c581c30f6e21c40b384b90b811e86202806500be1e843c4878f0e161cc421684e30f4f0bdc1f3835c8f4317ec31b4625803a188c47483a90d2a032426c889b110617ec2f486370f121c2c7df81191fc61eda311c3a90c461892327ce1d098a1304445462580be006c00882c3224646e4312401d875217a4032806300c20074719861121e6193c85d84870f4e13143d088d50fc208746d58dae8f4f177c2f480c9003e227c44887d121de130444584af094a0ecc1c08631062e43f42c1888d113243847de47a180ca018c2628453089623543f0821d1c151e460949108803b1f6c1d4889b002200743c887a10a92153c46688bd041e07ec3d3821d10b91e9e03280631bb211342448ddc8f430ea43ed87910f42238c44d85e90192030c032806309121b4c438840107d638242268e0e8f430ea43ed885d11c617a406480c30022007410e88cd0912151436984d90d2a22f41078871080207ec5b147918bd20324061806500c6018402f8011003a217424486d310e21e44471840107d60d7469c8dad062e08c41078da68f23018c0308011003a15242a788cd117a083c6d2469591d2131444d464f90a2131443243a98c260ea432788430c2617ac2f480c9003e11ec7ac903509ae0b3c40382d10d2a1eda327c3a90c2a17ac2f480c9003e193c3c8847b1eb240d426b82cf0ffa0b4434a87aa8f230ea430a864f019211ec7ac903509ae0ecc17b8317217a17ac2f480c9003e0b3c16887f90f4e1a560bf8835059a091c1c0464f819220bc23f903509ae) (ReplayFast.packedGroup 6 0xbae5df81fb13dd06364c381fb120901b60b6835319fd003e3be82eb00da06342fa81ef08de044c007816900c2177c31585e310ea0cb41a18d7f08c60f54830827b050203a4791432d8eee1df423b846f0bea0bac007811302e21df4036818d0856271443b8231046a17242708cab194e0a841158b110a460cb22e4c2d719ed0cb627080db07d232c47b18f27065906362fb85f508ee2bfc4e281f9147501b63be842b0bee01b41068ca519820d342e4406d88de044c007816902e20bac3be877700da0614237811302d221d42fa842b00c2177c31585e308ee35fc23188ab031a46d42689061059209f2455c5f5138a06142fb88771156330476c8049041e33c40ee8958915717d44e281850bee012c0ca8ca51db2083c65581dd0466329a43bcc4b18ae13841a68c5c80db10ac2fa806d08ee24c2036c875022618b40da88b12042025c04e806d204d1dde175846f0226003c0b4877d068617d46d8845f1afd0bae3be842b08de044c007816902e218b42fb85f90232046c43a8877036a22c481388ab0eee408404b809d00da117c65982eb064132ce2fb8cc11a2a32bc62b8271041e06ec67881dd1e9625661198cd480db018423785f70bbe178c2318959198232bc62b8d0d1e0e09c410780d719ca33c40ee82831b4633540368d1692b317dc2fc862b064200a410782d719651dde2fb820d194a33043bb85c8915711bc0b488b102e2409c23785df0bc62564455846299670b2413d495985ae07bc2f0862b0592451413d857904a121de43b800f0efa32cc08c85f508ee2564704c1fb120532ce237811302d20aac2fa8119085604c423b8959207a1b3c15f860913352c961cc90ad0a3521de43b877c93a309c41064877822617d408c85f708ee21dc5b489d116a622c40fd817321ca2d24260915524f101b6119806c90ef11dc4a2477d88de177c2fa85f90bc621dc3be8b251662118c25e911716651df623788770bbe17e42f1877d159e118c25e85f90bea2b6c88b8adc8efb11bc089800f02d217d443b85f90efa2ea42f185df08de118c25e85f50bf20aac098864917a91df6155846f0226003c0b481310ef92c9e59385f70bf238244d14b278bee17e45934ca98bee17d42aa477d8c061df243bc87711551df63be82be91570d0c6d8487788de044c007816902e218b42fb85f908be0d84813813f247645944aa8ca5030e327a439c0d700d5003e007842b10e60d4c1ac84e11a2121ce1a98cae801f11bc2ef85e3001e0d8443b8cad029e21ca43bc00f09c221dc0a783591a0921de1b0846f0bbe178c439c34908d10d862fb85f913ca2e840fd8ace801f003c1b083590b93138466343618bee011410781d306b20d241a98361029e1384682436188de177c2fc85e308d221cc43b84e11a22346464b803d05c203ec2e488aa801f17dc6568ca5029e0d640228c871966083c02c80fb03a6077c654807d069232c41a98caf007a0d84170800e9c1307ec5324dd98b263f2a6e9cf270441372e15c85409b930c8c2314dc79d8e1452146c28d050a33f26e0c1d51b770a141114db79e4e01ba6d8c46f196a36c46594db58dc61b6a6d8c4dd09c234a21d0c3a1064136be1d38f9a92b317dc2fa8959130936b619f8c569a4b0cfc67f481f81b6421234ac81f0bbe178c34a80ca92b317dc2fc847712b121d62f28f9e903f177c2f1806100ca11a23d1c8750f463cb406583e307b6044c098862b05b20b6c0b685cf103e341431685f90c560fac6928353075e33c42158b6a9a4b16ec692822106a61b9468b86d5019300f4064481f8bea17e440f48758c5a178c0638ff309a5207e7248bf88f4717e443a87a30232207a6d5c3392385369e90987fe9b4b160c6cac5070ae9364e306924a9adf13d42ca903e8f8b16543e290a29ad3041c8944d63847a159a6a5c28f0f4d35262fc8f7a870f15d40f2853e85e30bc424f83869a8b40547f54d3da18a14fa69dc243059934e61df83c31c5132760ee8f9898d317e487f4bdd8982441a5b1c601097e39da38cc4050c0e3bac26284710e312cee1718367219e0c22523c0411fd923a60a290028eff101c27782ff0a2a0d8c3bf48e3881a41c246ac5970ac1128e25182cc919f141c59d48cd896e110a3a9c4130ea5232e2ce86051cf122f62d48f8c916318b40d7406d879a01b2455c44d2111227e0678068831b063464e819318cd06360c6818718d11da61e681d505c21da244dc027027d226650889c503fa26ba44ac1f703f22bfa448c891156207dc523489183f607e4514488d805e0232445c0ff0275084628f821091133c3414b488385ca0f14194410d821a04fa438c07d00f635ba356c1d7049e1ab20f2c1e5044d21961ec82ef067521761e783c309c5030e2bf80c28583016402d82c09097162413d484386ea3e722cfc59f099218ca417c0d921ee01a240dc3bd07e108460288210900f11d48db47fd8bda129c25582f31be11fe682d86368fe712cc78a47e187b60dfa3edc5970e7241ca3e8c5bd213214523e2c38b0b791efe3a0878c8f6f387c7718fc28f4f13bc39d87472336145a3d0cef10abd1e4e0288e2c8df711c43a286fb1ce51e4614291608d831cdc385851b08630ae421846498c12192475046959e5a0f4c231400f8dda003a33cc1a30305193e070829907e21b5c36046258382112c7d646238796))) (q (q (ReplayFast.packedGroup 6 0x29451d85330a8a26bc54881fb047211c453d83390c2a28ec8ac891b04a2141c29f82150d4f07ec40286a7046d14ce7b68a990c0a293c4d7821d227914be2bf8ff0847329b42c985bf22a21d743ad82ff0e6e392c52e851720e6174454f8f6d0a6618ca052c0a514fa11dc52780a514fa11dc4d7829505223db423b823922b2094448d423988ee11c453d846f047212f471e841b0a5e482454c42398c1211dc51d89af08e229ec2dc8a8714ba430473c852f0b262a6430a85450672141c29f8a91042a45640fd82ff164a20143b186a704712a1e3048477135e11c453d85810a5e2a6430a85450672141c54881fb100a1e243198593070d201681e842b217114ce25e85331c7914be2ab8609135e201440485b90a4608742ce85551df201cc73c87890f160f9c1f583e921821c7c39983150a5e364c73d82e90bae2a1c19384931dfe1b9277cc59d043a182426584c909b619cc2de86ed0ebe1ccc2978d9305d20c9a53ec54b08e202dc53a855114e62694521821d14fa3ef40fd8a2e8a67106c7fe41358ebe1ccc6c940a593460a5405285510a9629945338a410c1a02dc5308a6f1c32167408440a5934602945338a2d148229b42ff861d0ee21b3410e9272814b15140528a2d14ca29b46f689a303f60b44756890d022609440e690e50a0e298c6d585931ec23db2052c54514ca29b44d185390a6628b40fd82d11d5a24340898251039a439453189a303f63ab410a8a4103ca180c83b857b1e72411c77c877306be175c09a80a4a36f0efc1f8508189d617448408574a337417c2f68842966b11d459a511d88ea44727a7c20d041e162478447619e8e3d3a31cc7610c7135866b081b102fe3b9a75ac4050c023ad23abc3bf0ead35862598ee69abf35841c68d5ea2cf3f0477190b6a2c3165c949515380a23c1205ac6e50caa0c9c05a806aa1f311ac1ae83d106fd04d607e81349ef73dec1df90f8a26f06c402381aea26b013402481b29f273e4c11050dd848e2ea453490dca233011c8ee5113820e060a886c0e52213011c0534f3389063cca865c57904fe0f7486551058b024412883c50f20bd43fe2c1824704fd43f61f585bca1731cdc36290b90a2d43ce57689bb146245a457750ef8b52076a77cc61d1df208e2875c2ff0a29438e8b39072a1c3174c21750cf8b1e0a02860caa307d6297234ac0870d2942f625f8bfaa15f13145ec50ad97b630621ced20109ea0e723e8c4ed0fa13f161b18fc511c542762ca85bca133163429050858b06369413d85932139420e2c182470af1417e1ba8f689db316042c782509b33163c6cc40a981ce01240548e571db119e60838678a06b037481a4f7181be3dc282dc5b10b6a0f742bc503f806a3dea24dc49b03053c6e12781d71e3601a214cc28305311db601a876c8d37079475e827e840708c40ea80331ef6080c34d865a844b0894765c0331d950a661278298a06b0a1c336405f87ba017a76fc3bf1dbd3fc628085209dd303d4774487787b621da7f6c23300a900263518ecf0dda194c194800900dd3bde1458ef69fbf0f8c26c4fd187c20cea7e6c3bd05c60d9a789c5bb1e253b2e765806880bf017c07680ca9f1b0f5c26c4f7b81b601a27b7c24f045e0a62178c3db05e114c629a85309edb2a9c23b8a6e9c5310347144f5d89720eba3b6c0db0eda206a79bccc91912330c79b8c789e6b315c1d08c5a84530f84114453d8bee3cd2114c2290a7a00a419d4f4b82a2315279bc44d001d3cc602883209e5b033c82f47018e020fc21d0c04b0bee17e41d047018e023bfe37883669de3013c09743a185da0e8240dc38b10353bbe2fb85f9002e3cda772c00f05d717d42fc82eb08e211d456d42eb8bee17d42fc847108ea0baa763c44d0892326a0aec15d18a93afe06d8f63210a330272fc00b064d21f626b8e1d01951fa643e8efc8f3b104c91740138b12004a3ccc79d05a21e623cec7e90f3938fe04380851e9d21e623b847510f138ee1f584e89c671014239842e8fd30b4c3f44799859e1e62716c3170ea538ae83480851f3e09442f788cf1a291ab607086ac9c530d8c86084928763021c0408315076138760638087010638aa709c5831eb5022e04583989a4b3d742bb4d15818e021c04290829a07165c93b45198806175c28c88cc82db048c09e847f02d932ce2c78e56994f0734094902097531404013824705663f2c7a882cd07ba06041bf4b6b810a021c7a849d18b1a0c7c7b74959848e22a4458c27f1157039c05347a38bee3fd23bec5f713a10d86678833f19e50b6616c8ada865b0dbc2b942d985fe2b2a036c0db1f11003e007846f022618b42fb85df0c56178c19682d902da323c03680eb06a60d641a4842b1a0a11a468083610efa136c65f83b91a12083405187a290ef1284269477d8bee17d42fc8ba917420d845b583eb174e15042a48ba285b30b64007477781b6036467b45c9998e173465e422583aa08c4112432d801e07440a5814900c211bc2fc832d1a0a172417b842b09b634241ae845f07be21e406545c9801e052c0a48c5500620cb468280db00d6194c37181d100c211bc2e488751a4a177c2f18d0108c60884681869587b6032a196c00f02961a54215832c8d2b003c0e881cd08de1ddc43a86948eef17e456782d112a917266828d251a02088468184db24de3422196c34d19fd) (ReplayFast.packedGroup 6 0xdd42be82c90ec215dc6d183fd012a4492923c5f1106948f691e82c9108548f62c0837520be15dc2838f52a4773ff42f684b106ea417c16484a89e8f00447a3523588fe20c23c0c4b10f0148be0bd91be9abf00444738fe30486108a187c30f148534c66af8d30a3fb47f43c5522d8b2645b2915c2e1060d2d8e23a8b62a45308bc62750ed843a49d2867d01704a11256260849485cf36bc86782e708594036257900ca19f0efc1934065891e0dfa030c58d1a91006e05190ce8023004403280610036120c876916a816302c40354ecd9d9a222a326c4730c991846308862889ef180c8b6445989ee1162550c2351a8d073e0e78aa09fdf092416646af809e1aba347c5830d1e3ffa759ceb31fde28ca087c415021d489e48c82d11471111625b8444a39f473c2de4e2388ee28b2710c38d04d136062ad8e2081ab03546c580e11b01035606980d51c45488e2608c04893f127c1ed8eaa9da33b4482b52178cfe1b54184521598462f9460188e317113dae3008f6aa42730b46148c25112e3012906c5951441481e09584409da301147684b358c022cd2211c423084200aa900c47713d93b460ee8ed0a1c31c2c8704d6f8bfe35ba8ffd08307ba3f2a8fdc049041d47c67248bf908e22f428f3cbe5098a30aa8f0c5830a1e09142ba51dd848e3cfa1c0c3dd070104460c084230221475e0428da2a3a31434287812aa39f0e2c2af51cd808634da8e2c1f903f628f28dfc12103593c4e1e18f12a3730f347c45185889a088289ece69111544e603e82830cd9372671e8dc89e4b3a6c7928220a25f091c0615119876a44e41d74fb789123eda886c6050c6f130431b510b87d6170a880c4771d29379e6f38e25045e380a87bc47712c543a627a8d92a0f30c54297504f87ba0dfa7f8c28501c2207c11990f69fb7009c00c812e9faf167487e4fcd9c96413a7c1c3590b9d3dae30185fd16813d36273860f16d13cce30085fd17bd3bfe7408c1a8257048c095802a964b181459244818a661202758c6151e653a9e30391e68f3b17e43ce4adf804a2b7a5cfc58b173d3a6e1e291009cc70e2c7e64e11891244f26d7c3bf1ead017e043805e9b23033c7b5484b8542212a44fc02f113d188e2248622950718645414d458b123e0a69bc4af1fad2c3e0d3910c833b067488948bd8afa22f2438c07910e12c360748dae96173abc6c84adf802a2b7a541c5fd15052c0e2b983e101952bee106820f03be41e2578c0e51f352b96072912e911b0134753488b837a222a054c2710151126e129888c834b041c0d2849a95af12847314ac78ae239b255ac2ff08ee3512249c4e309260f9c1af8f5c93834614310492d880a3f6a288c4ed212e1444875472d898a43a228ec5891a911206659825087d312dc74d420184022b941f4847509022c321f4c20115ca2c3c26283e9090308045728b0f0c0e131428e8eff1615116627684f90e59080655a845915ae24b4237841304022c3428e8b0b1eb22b1c1f58603161e3fc49048b030b3a2982100c51d1616116456b8f59158e0fac20985f90c2615442a58ab513822bec581860d043a44ec581844716162c3c2d882010b3a384425e834309011166496847708b128de2c990fc925b2c3c28e8b0b146e167458186151d622bc420d8d3712593ac626080b707d134de7f88458946f02dc75d8b0c925b120c903451d8a3a46e45724713898243a228eca370aa62c3428e846f08ee2b5c7ac8413227a3a642a4854f0e26029c06283ff0b6e4892389c58905423d3c7c1451d946e0a842a78afb0a3a154c58685890a922c0c75884ed0ee61cdc7e1851503de0bdc14080a3158e484456b867b896e1d4a28ec54f15f6154c5868a370b120a8449685491606270475884ed0ee61de43bd87370e821cc47e181ef10960a04116851d244a164c6c98ab48a3b0f9c1ac835507f24464274910b032a34da22cc0b71619007e202860108ee187c28e87730ee21dec38587130e6238cc7398459003e138c01e81b9023a037c33d8f4ca08701d404b80f69fe312f48214eff891a3bfc2a88b0313823fc457d51b9961e154c4038b0ca2b3105442851518b2629e289ec12b06321102821d117161d0fa67d58b0c84032c3c039859d1fe213b44658a870f121e2c3c683e90e6e1ccc3258fc30a2a14b42df803f1eae0754372869904b60802800c6051fe316740848072821b0434082843e9edb0c2c21e4591897a445a24ac4071d2a125408985909ec30ce430a841308c53bfe30890009df313b46c94e7b85fe474428885149caf406c2524a37946e0b4c128892c9c7b38f461a85a1187538f62cb859d1861372661c8c410b2a30fa592c4f50b4214b254fc1bb1f552a560fb81f915f92a1e27680730f7e14aa39cc5970e7242da53ec5b50ae5298654a85bc948712d421e491b8b3a387c3df852c900b09240f646a7a0861cd21c3c4ed21d508e638f872b032a1392052c0a504720e1c23886a7016e154453946a788e211bc161905d0c5226945178a430c221a9c10e8a748a67160472b43878472029423785510a9629944d18a6714de13b4302859d021216fc8f380730ebe298425e84c10e66184c531852b0836372211cc23908ee29047b68ded014a14cc1f584db14a628b41688a79121a164c2ce82511db2299c283861506720e1a299c603203908e6536847114f6)) (q (ReplayFast.packedGroup 6 0x23d2983c59506c60fac3d04feb86c63faa8e9ca6d08e229ea851c33f0a7d2d3e5a78b2d0ba62c727f5d0a31fd64a12812d077204a4a12843c40508e236f273ec4ef2356421a207c40f1cf92fbe8e98bbe967f49ac912460b97de2cfc3058b5a97df18343078beea4c7498c4fe847113dd4c164b0847112dd4c0e149916ca603243c7218910a5cb091c9724f879f0e2e6a97fc959008e43fa97ec08701820fe488c4ff39fe638fa963c02b06fa1d82296c4ed0a594a261f18a7c9fe717b47f944c990ba132489651139cb216848d5878883d73bf452b4101a5ca07ac88981008d5b1ab42df45698a1e3d1c2b480851a8146660bf84b308420df425550c798663bac5f54485a18e466424242f58bd2179c17a456f818a16d22b4c5b10ade15a494450c797a6431c5e7432f85de0cbc53e48b1916209ea5b9c47717a5227623b8b72910f12fc603487990f2221c238889ca51314346a08e670b690dce1b98f68a1931654963505ba512129a7c3c2ff17a13c368578c0f097e2fc277fd2670c3d3a067408eff097e2ff2713d2670c39156e2ad909a88db11b40a384629bf3432453e479d8a0e1e726f2c1e5228e030a6a9d05b0ae935062ba8577010e3d1a550caa11aa635041198de4954337e45508ddc9c2f0a147864d8188a61d5a2adcd810466156a6c0ce171b02389a786c0d904660a7614e8f0d00d11af616d91228d3f036414282970d7a195c34f8f86a17b0e4479650a5a14a41ca856cbe7180a13346164a618b2e29825edcbdb217a42b297dce4b1d4104d609a90fc907318042fe8838a5f32aac2e98aa8a5ef122418b85210bda1102752c47709d11b0675286c08d230fac87e8e3b22fa170c42e828703761a4297ac4730e1106ce74a8efd022606ca979c54515a909fe042808104fd4bc625c87a2a08713d42d08d929c6f11dc55e4e259c6e17347124fb9a4d6410a6aec58d18d1355e040841e94e316345384d4d882208fe7dc88211f4a0a2c11f455b9aae35742ad8d4ca5df11dc23a8acea5db04a47cf92e702554bae3209034a5d3065471d43ef87de19aa973c2b104864b9688982cca5c7427c84c52e1a3ae25aa96fc2f702261112854c2ff21513f761678200824b04b40928fdca58708cc96152538b2a43f2846c2d11589059e8eb8980819f033c0b34e2f8b0e38ba6afd08d1abd174e23b85d29e9b18047a6449b819e126a3abc0d70ead2b7e8369252804f009c56f50cba19615d21cec5a107393c4e1438f12a5bb020406541678076059a7b8c1bb1ee1089611882249edf0a0c7b749598b062562825d04b0401255623b847512a9013e0278320953f2a7c81a41b385ee06ca96dce9511263d2493c52d98b2e3a9a7b0c47b1ec14b5e258858f07720ebc04d836d01954b5623b89b6a5a7100c96652af9c460b4c23b89229a9f0b446a7490985a24abc48452d185a225b2967c2d112854b362419208a59711dc56c52c98c02180c59b52c78b2e3082962c47b20154b0e142882e9edb3914244843f09123db409552c189be3eaa5d2c47708ea2e92946c47725194afe02184a8a15f13048575071880e41c295ec47717914aee23b8ad4a57311dc59541118566044295bd2b511df23bc16788f0a56b0b44169899ca56711dc59952b189120eca957c2cf23d94a1e943827aa55b4a7494f52ab8b262f7292dc4bd24b54aa62c78f7c8a1717e428552a7a076301a187c47f082612d4187812b23d54a8691392a105a624ba952c9a9059e26f2951c9bd05a223f20dac049009a06d2950c2cf244d4a7e51a82d304a224aa94ec2cf05a2094448a529b959208041b18af2a367187c3b9870b0d8a46cc15d52998ffe3c7c31a5297859e26aa94ac9c325270b44480526388ee498a948ca9b059e2c22946c475175537c66f88042a50f3c3c13e527587fa0fd61fa80caa4a712244189253076549c606284d69cdf0b444e3410f9cde0944087526b87ee0ffc0655269851e497a808d0110f114996252862d0be5410e0e580cb0546410a931c47513c9497e13d91fb04f939de2fe84c11ced496e1af8d36a4b3131400f5253861604aa903c4c104de300a8f7c1250055475e1688200a19f16bc0ed4e8b814612e40d84e358b2e352a0d9c4b9036516be2d780ca9c6310347bb4e2f854a3a2a6c5c51d0bf212dc8674d878e6a1ca4949450b8826142a6b2c62f050134ce6c58d33071a0e2c6c34d339c5e0e446c44d319a6235941c583911a65362e6c58e35071e38c2008c01123ad108e0088422a3a30044903519d80224742446c011111904ae008812a96070044581476180221d8234ac0110d29142600885088a17004428545ab802216aa76ec0111db91e4e00887929dd300447744fdd80223f7243ec01110f941860089060883f004420f41cb8022072a6e8c0111ba143d6008919c947f004451f50eb8022494a84fc011213d3c8e0088f22a09b004482642a380220a8a7d0c0111f41368e0088da29e5f00447974e8380223a0a065c011019500ae008802a9c8b004472250878e86364a7f5c2130e853b0e7a38fca9d4b175c87548378b1e3c522e9c2ff156a17442e98ec30a291c269088fea847307ec87a41b3814620dc0d9835f23dd062e25f82391d2a3a94384818b210d08e60c78239209149562c780a304fd352e3258d4b0b7d42a61b190a8a497004442181811ffa) (q (ReplayFast.packedGroup 6 0xc342a789ed143a28944ef927b14090c3618681ea8623040453481eb8202094418086030202153c30e852f05ee14045b5802726460c4418d81eb059e270c0e289b4862312dc18f83111ba200ac21c817b15390c6e3b9870b13aa0c6c0e28496863707144e14301820217dc2bf90de804f009c080830100c20942180c027038f0c5c2974027804e153c20f831b038e163418085450c0618743bc864b0ee6084c242916d0b7a0a3c986827b204a08f45b78e55175d009e23b8026873b1b3415e4301883e153c18d80270c0622742a2847717962ecc5e28363043a0e745b94027838e1d1484c84ff09d60e7c301861b0ef21d043b98213083e16342a780270ac2121411e856722d9009e301861b0ee6009c15581c70e8a4264275876709fe17dc2f6831b083e179c89d839f080e0c045c0902516fd0c062058409080a101c30182ab0c361dc436682c10ef61cc43bc864b0ee61c2c37786c50f8e0c0421482bb03e238ec88590fd22fa3eec0dd885d25d51f1e21982b91bae37ac10e848317b11d161cf831b083e071c01386030a9e0d4c3a285450b6212141a8916d1ad608d46f947ad976e49f45d8474585ee186c3b982130e1616342168efd0bae1d145c08b850f5a358c46a474585ee186c3b9870b08660ae41a6835107d637ba1cfc41f038e009c18d854f0c06186c3b982ab073e0bdc84c84eb09fe1d9c301861b0ef21d043e384070e8a2f4a3e3cc191822410c605439f8c06186c3b9870b073e1de43a087451dfa304482187c58a8a302a3a2c6030c361de43a08bcb208615145e2441f838e29a4080439f98323bf45e9431b838e0c365388100838f1934080854f0a5e0bdc2808b6b0afe009c2fb9323061a437c0e3430d859e07ae6f6831b061a107a0e3c6030c360b3c3b9870b038e07140f58a52838f29ac77e8a84804f040401384b70bee3fd43a240278c06071c2a787450c3a1dcc3bc871f0c9604043e2802708ee0e7a3e2c2010f8a2b247fb8acc8f8b04041008545004e0e7c3e290250f8d1f1694d8af3231a2c4a013c4b3004e38740bf87fd21320c6c186909f0f2b43ac69d4745838e19361288100838f14bc17b857f0c0604040e3854f1a922b6455e81c50c39071e23b8101084a153c2bf85f70a5e0bdc301861b0ee61c2c77e90df15e6379c0e2c7790c961dcc377874482230b4449f41018a9e07141738101038a04448d88ad88223071408881c705a208044e184771c8e1de43a08545160a410c58941c78c06071449789010c3a0aac3b886cd0a8a3a344c541c5838a04040e383ed1555071e32681c502220b441008aa908ee18843bc864b0ee6084c0e387c50a8a2aca326c1c50222250449a847707d618843bc864b213a151449f41c58c06071432682d10202044430e87790e8225742a2930a8c9b0714301861d05a21de43a081110c9a23d44a692850a8a252a326c1c50c06187416882ab0ee21b34160877b0e621de4325864d0f2a242a326c1c50c06187416882ab0ee21b34160877b0e621de43258741022224dc94285450c9924de3d8890a8c9b066c48541c582220804301861d0c9a071481287790c96151456287c7a4fa2c220e3c77b0e621dcc385847725d244fa0e2c2010ef61cc43bc864b0f8e1f2447889b505a611dc87e910b1c7616642cd81c7038a3b0248fc545137d19360808111040226dc81292f285cf4b3c55b411185ce0444742852e87db0b4449b42e7822214bc48f932705a628a2088c6030a5e0cfc1a8854506a60d3417b8de5020218743b9870b022246ec58289c315922b6410e84770c9a37747078d471c160fb47b18f2705cd044629793270221242e23b86908223180c30e87710d9a044415582c102021dec39887790c960b4416787971216029434841118a5e4c9c08086030c3a1dc436687730e161bbc29782f70a022dac8f692af085a3bf421993230bb6044c84f892720d604428f6ca2d157a248c1f5808aa3770b3c99393249d0b4c9c4844de7957a3bf4560492794620b4c4934101862e46ec6f383170a5e153c8f6854508de0ecc9138475020218bc3a98e8482030c5c297852125ee17bc0805227956e2aa45598201260e2aba8f6d1ed062e1514297854f244e46ec8b992a1204a4a72913c3170a8a14bc2a791bb253d47b618b91bb256d379e18b8de72377163484c85ed0a0614147089317244d379e18b854f0a5e46ec95b8de70c5e151494f8489087a100c728929d09ea45ca8ddc90923da28a26f3c5450bee0c5c29085ed0bce44ec297854f256e379c14786030c361de4325929f059e46ea913c48923a146ee91385c307d646ea6f3c4891542379c0ac8440a53f08049509025253d4cbe168894a9d2f2b6474a8af29a9f353c74b532d92420b3c485532b85a60b44515532986ea420a865c24721954c9e4ac804b21fd4c8e158932293ab275477e89d88e8b1d1487e8bc386be2f0a992c2d112312f0e2c981aa8ac312142b08b2d1786364c4f553239bca2012990d02514a14c7e5e48bc113e245a4537531d97ce301461288e317154c6e87a83b8a63311dc5325317810a22c298acb8b180a0d8c612531386de032a988c9a121fa26b2987c29304c54bd6502903b13f5361e6c39072922324445b1890e935326a44d089a325ea2692986c3eb16e14c1e27a9306a61723dc4ad9285126d4c2647e88f70ba6) (ReplayFast.packedGroup 6 0x205455e8ac903e611dc264865122c23f2442ec4cb052a19c242bd27d0fed209e2c482a1004b1e9c2d0854900491ff632687c78f0a1de432585fd1152091c14787c711520a3c3c287790c96442c3fbc5d315b11fb62cb91ce8f8f2b24358d08522da1674562464d854222a2321c98324fa2602205cb8723e62e221cbc01f004e1e143bc864b0e8217f41cb8afd23e608044548247051e42148b6859d15f10e5e55889bd054222a410090430a922be218dc2d112a5018616782d11239009656282ff15a9007e030801f1b9e4adc01282cf136a362c74c89c3137241041f58b63137500964d08e991b1641044d289ad134e11d41f58e76803f009c030831b0bf2007c8e280250c9a0b3c3bc8d83159a0b4c3258fb51266109c10084b7202e2c4a012ca5114be28f430182d10c3a24743b9877b1b1642e481e8731154a044c17b8445201a11bc23d8a8922f9007e013801f00c20c6c3c287730e6e0094167908f05ee0e5c169923f12410e5e3c287790c96109c2058396804b009c030831b0f0a1dcc0128a2b03f642e481e811305ee40347f08a56804b009c00f80610636102c012459183f628e2205c4b7081500963c287711c961dcc2c8846f08ea009432181fb217240f4168811305ee402c4874643945240dc51845918bfa1e143bd87310ee21b343bc864b004a164448482ab05a20b043cb85490d2224622c8ca31098245f41cbc5492541009624487990f0a1dcc39b841507662b7c70882f7004a0ac428d850b03f6201c517431ba54a151c18d859114b10c6e3c287790c960c6c7598427059e362c57e431b9d6612dc74c8129039a29cc87281af14121a4a117c9f10ba6278a030c02700c2373c3c292a50ee61f1c16789b50ba626da030c02700c2151c11783970ba61ac2117ca5f0ba629ba030c027003e17f418d8061030a08bc16781f91ca613ac3218abd0a922b2414992771df6164c10a8dab24b22afa321c2cf0bfa1e143bc864b156a152456c84278526442a117c02700c2073403087850ee61dec398871f0e1617f41178ab514561fbc3f681fb1e7211dc85c84f109e6044c08d811721ca190c52b868b25b508be3c287711c961dcc5168a4103f642e408990e5206e298a030c7850ee61cdc2fe822f1a9e018455a932a86371ff40c287850ef61cc43bc864b0fee164421382cf04a22b4c413882b0d222bf445e857d06be0c6c74386928fef1ff40c287850ef61cc43bc864b26321fec52c87f70d22152454747fd845e3a423e3c737134226744d186c185fe1b02326c61d059e360a2c8c2cf1585158617f851a845f1e143b987371d660b3c84782d31a9e0bfc4904061a282453c28d401f803e009c03085f91b9e1e1495292b70ef212dc325822f059e26fc4da854104a2096c8859017138508be6c5856080c3009c0308547238a15049484061803e17e401380610b22102c3c287790e821dcc362822f12120b3c0fd82d1235a372c48a422f8e6e08bc51a8a291df2410c2ce9173202e4a822c8c0271d66102e74c83a9825202ac0e681af148e409c244816880c31e143b98737096e12bc7598061059e08be8b491de80c301840fd82d10a822452030c7850ee2392c3b9873721e6443451a401fa4ce009c00f9045084e08bc030847725aa0b3c4d1422f8a363f0c95d92bd0f0a1dcc16790b90856299a030c1f903f6388a00fd2670c361de4325822f1b9e1644013840b24ce186c3bc864b045e373c1d48251030a018400f828f039a120c3fe401f9e1626a416789b9003e26da1d4c251075216462b082cf138626fc7eb89b48ac326b44d5859d26210ea6715857d0ac10c6e2c891c8845f009c20586190f8e094418d855500c208ba18dd2670c361dcc39b931f0636151c17f864c845f073416e822b0966405c1d48cdd19f208bc66447c7804e18642aa802708161f1c128806110ae120c785911680c315f42598e1d00c1215e013840b039a1f1c14787fd85ae37349608e248f8f18640138555004e102c3e3857d04a1018615290df1d0616ac2f080608f8f3aec2c985cf06aa0d641158aa08817102c3a2c4771a9d102e933861b0ee61cdc2058eb31a9e0bfc99591411f86252a326d1c51f862e522b3c98705a22c022b0cebb08ff49ac48944398c32155220fc083010e12a2205c61b0ee63acc39b90fb0a364504204c2d305a228d218dd2670c361dcc39b870b063643ec80a839fa2662b5218dc6931dfa45d2029c09d00a500762c9801c8623104c23f91d0824b17b409288cc861b16744ca41c5a31e2c22055c4b70155040626c8a8d07c6173a030c37b0ae5009e080802700c20712180d11b24f9071608082510202009c2bf8d48804f009c0e2854f06020404538830d06224acc2a2878525721de48e0859d0c96136c2de4311804e07142a78101060229c418681850c421de43bd864b0e620c447fb8b2310ce218c348431190ae21643488b1c861b2cbc5af8b1f16ce49ec5a343018c9a07160808a69004e14bc17b854f061a07143c287711c96009c180854f061a151470f911709822d12186cab703d70b3c52641c5a5662c8c0e28620804f04040f5858d1a920c6c01381eb06220c342dc86030c3a1dc4725858d0a8a0e7c147827b047a102494c8d6f14351026510903714050e7e30e87790c96170c8b6831f1f92165450d431f87d6277218dc0270622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8044a0851b235a08fc17b811312ba4034962897712d62d8c1c590a683c3007c0f785410bfa1e1472987730ee213ac2eb85d90e6e1b1438f8e4b0a360bdc17f81e1059e0aec089877d201a4b143ce85490f0a1dcc38f874d21063f2c1af8593214e480c4b2479d922a25d4841879186be429a3bec2cf121a160c123908083c307bc3c287730e6e146c17f82f70a8224ac49181e1100e24920f0c79d258a07847cc4775899a38a23a6c91107d62462397d17d170d0186030872e8e5b26643de87c10d21174e56e85d3159917567c28f9b06b916b651782d31249158e2878804863708cc18d450d888e3d321b9c50d06e5043e2f8810e888b09449504411a49648f491d431b877e1e42157c6070e5902a63be80a88207039c96e40258fee2b2200fc025004e040c157831b003e158c22289e3173213bc2088f38888b06146c584450fc61f7c51285ad08ea3a644ff45ad8c421de43bd864b0e621a42222cd8b096e07ec2d684ef20e62914729873d0e7e11bc2ea86010dfa1b2c15d8113088a20c480182f71e6644445fd45ad9b1607ec61e83eb1d5a044c74c81cd17ee43945b18c148ac704a474c81cd07d243945f48173254d007e1578103004a007c117c22f03f6158c5bb8b9908ee2a5a2b1c1fb08fe13bc28cca451ca6180c959447f8ba62f3a00fc10306360614012801f004e284c5c688c111862f0423b86210ef21dc43bd864b0d9a1cc423f8691185511fe013858920460a842c488c516aa032c939821d184216b41fb85ce86370abc08180250816009c2b181fb05a22654277831b1ca510463018b2288170b44482439992c60bfc823831b8c06251a157c01f0d62040c1578025003e19c418d82d10ba6258a157c103004a007c01386b10ac5040e23f8103004a007c01386b108161d343c287730e3e1cdc0e6812907d202ac872817301120e64157841103f6146483143999d321e143bc864b0ee6084c2fe839909de45e479c87ed25e90e6674c87850ee61bbc3ba83eb22960e623bacbf3207630423a6c7850ef61cc43b9871f039a04a474c90e51cd629e490a85970d832e1c5f1847522f9102e23f801f02061ac4012840b09931e143bd87310ee61c7c38587370bfa073426482af03f63ce4839851b217213c42798b7110de21b418281130856045c872864108221a2496d44c98f0a1de432587730bfa08fc26484ef24fa229a264c7850ee608fc3bc864b13d62f2c0fd90b9022643948c087ac8817009c358840b004e1ac40c287850ef61cc43bc864b0ee61bbc3a684c923e61b023a6cbbd24fa2eea360c74d222d132661184c90d811d3625e920723cd1b0661188b712151ac62c190ff2046020404e80cb23fe17bc7a3817b1ffd11fe181801e88232e046cb89d88607162483482a108fe393217dcc5f19f208d4664410382061e143bc864b0ee61cdc012801f05f6104416888f5129e07ec6cb854106051046012801f02060bec3c284110ef2192c1688671052a1ac493e88fe8d630b443c2877b0e621de432587730e6e07ec6cb851b21721ebc3d882f702261a44962847512d519c64ac932725fe006480686430bda3842321d08323fe0dfa208c7850ef2192c3b98737004e0b4498481fb20e6150428d841105fe253c181c94d0606252a208c95d12be256c181c24721090bee3c287790c96009c16889491306190c8c9910a8207007c425823d05421e143b98737004a22a4181922105f60b44081894d1b2e23d2081c7850ee6084c2fe841109de3e9479c8102882323fc0fd85410a92262217dc01f004a0a8445487850ef21d0401382d111fa0bec4c043038f0a1dcc39b802706060b4498481fb20e6146c4a682ff12b90c0e01382d12612260401387850ef21d0417dc93d2086469a157c7850ee2392c2fe89df0ffe277214ac5fd120245fc4c8423f8e6e1b020f9c1fb2079040e1b188fa804b009400f802716022b3408185d315ba06660c28849109a07341f48e99107205cc575861d207611d43bc877b15ee192c39892210d222c4a081c025004e2c0456689c7003e040c4994133a44a164c3d34103849a1ac4100874d16260fac27785d315ba21246c18abb0c3a45e4729901d0ee61de417b82fb060607cc14a86ef0426192c87e92b10b322bdc1b18fa51f5e08fc338819903221044157813302051d362e98add1096488411e8af706c63e943a687751b061872358c8a91b060a3c1508b1307d64072264cfbb10dd0e5e4ee85d313d500961cb801f0992009435882010f8e1e143b98737229642da3e3c7850ee2392c3bc864b0bfa215c3ff8ac88d63007c2c18025072e13246a487c68c9b160c1238fcb0b5e354a012c01f072e1e143b987370ef21624150864d040242dc3fe80248ca32f748c38e768c9b193400f44c98f0a1dc472587790c961dcc10987370bfa093426486b1040241cc3fe8827136a205456481f30ca245847e4859f10b9209e39b8201216e41cc01f82f709de084c17d87ed256220ec10082130e3e4a6c5798d4d214d1ff63c2877304261de42c482a1109648843d3823d0b423e943fe854915891ff61b1920a8d63132432687fd0f0a1de432585fd159222a4123828f0d611ff63c287711c961de432588a9264e4bfc147900d22162adc81b8af289931e143bd87310ef2192c3b982130e6e09343fe8201216e41cc4138857136a) (ReplayFast.packedGroup 6 0x4540e685811cfe38fc93a8199018a026415280f7147e056489841999c7e062e2c080cb0b560cb2012c01f03de045410c846f004a062c0cc81151ca63a647b541998ba218743b990b925be40f20c5c02503160b9c00f81ef022a0664277829485cf009400f81ef0a260b040998115039a3ab408990e50c8613ac28392671ca506666df8518804b0864237801f03de04546c1861d0ee61cdc28d82f71d3a007c0f7818b1b0618743b987370a36394c27782010ee2392c3bc864b0e3e175c27582190a2604cc08a8199004a073471b85830a260bfc00e90fd15a2164c25991e1036a083a10cc01f03de18843b987370a36086417b923f022908660c5801f03de144c09986210ee6086452284eb2172044c39b907305820454173829589920a52173c1cd21ca190a160c02922e108be52a80ca8433007c0f786210ee61cdc08a851b05ee48fc0c5801f03de29142ec85d709d6144c09986210ee61cdc83982010b06360c3b886cd1c961c7c3858115030a174c97c8025003a0b040e68217157a2b04217811321c9066656681990ba5085e3bd87310ef2192c3b986ef1f761a420c5c1150a26062c28e8132831716e40c5801f03de085c11785d2842f144c2fe87851c9a445c3b98771079e1cdc36286cd20e60e5c1008b4f055649cc8d685411ca6146c16082bf0432085c01e80fb09e216943aa86810c82189443f870910dd0a5623f8b988317144c08a818b031b004c0c685ab002648941fb80ca831b16241238a548317144c099c20d003d04560f082e72552062c0c681e1052a062c030858f09de2b744998d8315762124426884f1ca618748bc803f0ee61de43bd82f705fa1c2c38f81330e622c4c6a585990b36102457b840722021d9c0c78115032a0ab4824863f1d4a130c1f74409a1ea4b5a0c6c29505a2251c27786030a26063472941338b1e0a841fc813283170784173858f1efa0b9c0c58409052a4682204c29503c20c3c18286030c3a1dcc38582d112c625f487b8407220239446e584eb131e1f0c7e58247205216ba187c4b11c3a1042182c2d1128d062e1738201052a07844998d8315ba213c30e8247082211dc3b9902915ee1c2c38f9101031e062c8248fa315d612f41af8483210646f419a80ca85cf018414ac40903c24aa40f087850ef2102418287730e6e41cc0f784f3052a17f48bc82f70b1e38d43bd87310e821c7c38582e705a220fc56c877d08ee270c8218b0525ae0f9c27484e3032a12f4262842f25a62b9a14ac3050f0a1dcc39b907303de10243bc81e10b1e38d4187829509e7163c83482a11a8a1e9c04d859307ea489214ac295125d0c16187820105a20c3c10087850ef61cc43b887730e3e1c2c0f089410f5e1ec415585ad13220c144bb84f312ba3d643b5896a89e717f423b840724f244048c692db1dfa191c07e811b05c61a242798640860b07847db87850ee2392c2fe830f0b3e250415587b30f621ebc204877b0e621de432581e112ba11dc4e082f7060a0bf447f8f39216a13cc08b864125ae0f9c2e185bd153e13a22d6c30f0f660784204858f0f0a1dc472582a12206257423b8651138225dc17b83f925ad102620487850ee2392c2fe85ad0ffe4a822d6c30f22e5102618787850ee2392c8b991db0a924ab21ccc3db01950c3e0f087850ee2392c2fe874d061e0e6420482d10c6e1e143b88e4b15e620943ce85071c3e2bba204c399061e1d340f087850ee2392c2fe86370f0a1dc472587a512f21e742838e1f12e90e6618781e107f248942c98e4c83a307442d5430f8e9a07842c087850ee2392c3b9871f0f321eb41cc92a10c8a0b445ee85930b3a1024283801d205e103420382490b5a0c3c6a746458f5a1e143b88e4b0ee61cdc2898bdd0b3a1d1427585070c8a145a3a2c7850ee2392c3d68bdd0b2616043b9871f003a103420385731a9e0d7c7ac9301059e16b200ecbdd003a429a1ccc74d0f5a1e143bd87310ee61c2c2fe81e10a26440c6a78549080e1d1421787bd2282424c1cc47bd832a224a1ccc7850ee2392c28991410a82245416783988e9b1d340f0441186ea420c2f684108f5b249c16891f9124d1e761238781a3fe40a4065477d925e2bcc56c8477030f44040c392788e9b1e042f185e10e99061e0c388928e9b44147fe85931b41078628981e08e5b13144b2423f9f863f3439a41e1847e07843a6823f03c21cb428382d1265a3f2c2c98e4d12a51d363a68603003e07bc72982d109de25323a6c2d112691cb611f81e1003e07bc2a0932e847f078455486031242007c0f78e530c3a13bc3b882011c964cac123858321022b320f0c1e105a208fc0f0801f03de0b4c396801f03de1504859472d9b062c4c51e8e530c3a13ac27787790402192c3be423f83c2007c0f7823f0bfa0b44825423f8bfa078400f81ef05a21e142a08e530ee61de43b882d309d61cdc3258e4b0a360bdc17f823f0e5a1d343ce820d21fa164c0ed479d94fe1df66ec90fc8e9b28e49588fcb25562bca396c01f0afa31a41cc85a903b608321cccaef14fe37645ee423f8f0a1de43258d4f15aa43bc7e58a3715b1078600f81ef047e07841cc89470a82180c30e87730ef21dec85c903d0c961cc408982f7258a263c4b8854908ea1cb21ccc01f03de0e6211fc93303c317f400f81ef03c21e1472987730bae13bc39b86c50e3e)) (q (ReplayFast.packedGroup 6 0x23401c849b049a0e6a219c185031235a46dc439b9baa2b1c6fa41019bfe0fec01b8e030ca61b8c32b83c91c0e03bc6a1805701d235ec07a8df7078a0884441872d088e11242918df51c0a43347a9856b020100de1e48e0701e637140748d7b01ea37dc21980371b360d041cd40378caa198412f8036886706ec0dc8e051b52116c7c6439b9bfa196434b86530cfa0f2470380ef1a86015c0798dc501d235ec07a8df7019a0e6c1e285d31bfe10cc223845b1b52222c09d8db901f244a40c281c8886721dc7b98db88737194c37186570e5a37d41cd84471f1a381435381471b510e6e1938f5704420b7c6fd8dff07360e02217c3551c050f2607a8df7050e03bc6a1805701d235ec017807901e6371406688730ca60f2470283cf037619a21e4c0f501de03a46bd80f31b8a350c01788730cae015c6fb83c91b7206dc6b883cd07f70d0c6fe43c98caa1984329842f1bf603d46fb828701de350c02b80e91af600bc03c80f31b8a03341e48669037236a4048838f1bfe04dc0c2849b07f50246048825307f70b246fa43c9879a0f246fe8dff07f6430a217c0f51bee0a1c0778d4300ae03a46bd802f00f203cc6e280cd19a60cf46fe83cd069621cc329865b0dc619a435f81bb036e06e47028db91b52042c6ea825d1a7e0a5a085c0ef01e605c408580c1085e111c230845d064e0b7c446442f81de03cc7ca42bfa4ea449214ac17f0d1d09d614a825084972714168890281332c1c12587f7013214745e3818516b630e4304858905422c1c15588d10abe164c31a87890f161c7c36882bf085e11c43f592791f7230344ab83e304e910be5ad8c390c12157c2c980990c6a1e2438f81cd0fee14745e3842f022643948108c0d17264634389838b0fd110be5ad8b071432157c2c987f7013214745e38c390c120a8415586350f121b1438582bb086610bc74a81ef03f60bdc2018c0d0036307c29088348abf1fdc04c88d1167d026661a87f716b630e43048099183e1ff46188e3d0ffe1e243c6864b100a26342af823d1f9e0d7c468882521fa2e4a2afc7f70b1a1c7c5ad860911a22954065855f0bae209c40a85f1059a05cc0bf90631819209e1af83db112e239c60648158fee234441a8c0d2492209a2afc21316b62c1c15587f711a21d9c2af840306be2054413cb93104b43d46cc480585a22c1a3fec58d0b03091c2c0409998721fdc5ad88d10a261ff42c182471aa617b42f785e10bce143c1668173104a164c2bb88050d6205fc0bd8793013230344669189178d20962758c3916b6182458386350f121cdc35b8a188ffb30d461c8b5b0c122c1c61887ff0f121cdc3fe481586be2c1c1688363131a20d460646ad8ffe1e343258fb11b4e1ab4530418183024b1a402c24b160d1fa63f490368ffb365c50c47f7960e0b3c54c47ed8c1a18145b447e385a226123f0c98505a22bfa006c4c521ce3a9a004c4a10fc1001e1e685270012434c00680071b6e0ca23e3cb65004a2d423e1cb93173601cc5ce47bd91321ef444a8b1714751ef6508889515211ece48391e48f5f4494938479d8a021e723d2c40d099a3dda3ccc58d0a0229a4123852f2196417c993476183de007a2c2c57d048e0a8442591dd24be4594160804903c639c43b091ff0f3a436a290c5850a5e14842818df08ed70824103802a8eb32554982466d80ba01fc1e2866c8eab0e443a6c6670dae198c36f86e705c23b7c8db83090a4616e480c474594ca47a456947399d0200943374717981a2d2410e8a068cdf19bc7358be88993132403944e99ffe17bc84144e589de393c8fb872088af1794166432585fe1ce209cc4050c0a13142388ea709d217743c4878b0f1e1c2c38b87311f7e115c272803d02720c9490b401d8ee61dc438f8e4b00391cb606991388d4f19f437184530796397c893466f9cd6221a328ce450881191e02b805d1aa919161eb85b48c6f0b442d646258eb214fa2ecc3e30cdd174e6fe83cb1c09172e2b885b68b5f4c5490941278a8a21942a781271fa206aa2d6c4c10e5914162c68505040e14822d2c5ed13a239122d0c4b1106d167e302891a8b23094403045818a02354a249c2f70925138e27188b500e515b61ec8b028ac7172c2aa4541823227ba28cc5190b2226b228cc1f903fa270a11fc5a1047d04b625b812d0d5e23321b7c36f1eb913ce1bc830b248113c635390fa89d3404475344c99dc643ea23fcd7f15b510265ce82ff17a90fbe257841520b50b9e2c08ffd06ea0b9a1cbd19704010dce6da922a8667163c139801e865f17447d3432d810a020413e42fd82f60b32173d2890ae50a562c084b920360a5210cc3470a7d04860bd8121035d049e199832e813f155419b835c804b04540e6802481330b044464025822a009404c809f0bc232ca04fc115004a026404f80a3097206c4041858f0c32144c16490a12052495434d82c10c9a049c7e9817f235e428c2aa41279dd246946cc40f786a20d542b6409f814612e40d882a10592428204cc11504a204540e680250b02045425c8127004a160404c8f5b1a29026608a8025013e144c10680f70432026475b922f05ce0b2416383730056451c2b142e7a2860b9c81740f78c3203dc80c42e7849200aa10cc5af0431049e2f08630813f049c04f429586ea20d210cc581262615ca0ccc58109ae3b9c19640f7804a) (ReplayFast.packedGroup 6 0x207c32986d90f0e123c26a4081817237140408e0101fe0f6c26f8e0481df39a484440b981720d5405c8e01021602e407780b9028e04dc6fd813b1a86207c329867d006e449c34a8e04828f00246cd80fb01dd04ee0b080b8826f0d4405c41018292350a05cc087006e02e41cc8e048173020405c8e0081ff021c01b80ca819f3c3c00f40bb86863802050c34f1a8502361a58e0280734bbc23f400980720024040c0371db900260508009028e380a004c0a10286350c0468dfb1bfe0b8c01c83431bfa0f140048d7b1b220e3c0c48653088e112436c8e0506ca0f548954009807200dc0408009034e371426e8e05008f0f540654009808e002478880a19bfe00e401b8da906aa0d0c1ac8e031bfa350c22680a1031208846bd86e922121a0c1c4888b1e4a36e42478678814302346fd8035030a033c6bd81a7034637146dc8ecd10e502361a680399c02028470184e11b8a05046d48e010142380c2708dc50176381401c8dfb01fe37f422683531a8602346b9848f0d06222c6dc84a11bfe3c940c48389036d03fe01c809080171b8c33e8327001604ea05dce01014202e626d8e02807302847018e010072136c7024039807237140a980391b8a05046d48e011a86207c329867d0db202e46dc888b088e02ea01cce01007202860858351028e36a40ab8dc51c02056c6a1875708a638141df80df090600dc6fd8035103e0b847c486530caa19f409b8d7b01fe36e40d181a510ee02847a2910881ff1d5c228845500ae01ec07f8ed30c7e0ab427c87670d9e0af2078c60f0f5502ee26a848f1a86207c32986d90f0e49bc6ff408d9ae602ec3418dc5111606746dc4009891200241d981971c060404700808d1bfa136c70283df09a5023600484891c060404700832306ba138407840098912380c0808e01006e0c4c21a830b06a60cfc6a18dfd001235ec4289108801300242268da9028202320cbc41310a2040424481971bfa3d642238e031c02109401b91091af607246fd830b06a6350c004cd7303121a0c6ff84e109b6371470280091b7205044458da8839336bc01d839106e5065e7ac8e01084a00dc1a4833f1a8637ec1d9867b006a207c23591090caa37fc69986d5032d05e640f838b05c643c432a4101869a37ec0808dff05c605e421280370912380c09491091af600ec1c783070db61b84371865d1b22350c1a281431bfa46146d44101885e05e401b83d108020d3423783b31d5611ac21e8dfd0392111c22681011b5107260568d7b1bfa37ec1ac85c51a86381c6c883cd0ca61b8c7ab41b7961e35ea0bcc17907f5065e171830682f3122470181791b8a0c4c52183b30826137470283f309a505e62448179074a3df20c9c44d0313374c6c841799c0637ec52183b30826367c0ce81411c0a36e46d4844b227a188a080c1411b8a13742698e0481e3054c6e240ef829a36a2072c4df1c0103067808f80817711343ab40b9833a123c25087871bfd00e62708e02806f00e470180371af603940778dc4806f03c46fd80bb018203140808dc5209a37dc05c8d43006e38046c88f2d0ca61974126825d04a61b6436b8dd51bea1dbc7368e070aae15c47318dfe81e302ec06080c5020237148268df70172350c0788f2c8177030406280bb020237148268df70172350c01b8e0107120e341c88dff1bf60bb40048db904be06443b141018072380c077c03701d7138470040b98072380c01b8e0101d602362708dc480730d6c01c8d7b068e37f405d8d43011a02e406080c51b8a41346fb8d910caa198412f8268817300e46bd803702023802046cd7b1a8600bc01b8e01017203bc33186890de600dc7009257091e02341c68dff094236e40c481b702f102360668749011e3a6c0464137832e1f4a077c44708b61d5c6d4403981760d1c07780e71bee038c6a180371c0237f41df80cd006a3e2403585230ca6197432b86d7007216e42dd8f531c0d00e601b8e010dc636bc22380e51b8a039c6fb83bf00ba0334669881b1bfe21dc6dc807b036e40d489c8e07007237d205dc0371c02381426d8e030176042e1a38dfc8177031401b8e011c0a137c6e28fa11af6136c70180bb02030e4407740f1849a09741298dd522a637d205dc0bb1bfe031401b8e0109be37147d08d7b00f203ac6a1805701e237dc1e08101049a09741298dd51bea2b1c7368e070aae0a1c2dd8f130eca132c2d387048203031401b8e0109be37147d08d7b01d6350c017805701e237dc26d8e030782033413486630cce1b9c32b86d7113e0fc4148869d098e36bc077c3511bf502ee01b8e0109be37140788df7018a3e846bd80eb1a860f04172838d01763884331865f0dce1b6411084bf06c902ee01b8e01071a0334126825d04a637546fa8e6d0aae0d9c37986d90cae1bfc44f829307e102e632b8d9081230cfc6fd408d9b3610cc6ff40398ae20b141788531219900de06680e901de35ec6a1802f00d6195433086530dc61aac1e48e0701de350c0748d7b005e03cc6e280f51bee03346698037007202e405d81bb036e06e47028db91b52358416481371bea02446ff8257071e37546fd810b067a37f201cc6590d2e03cc6e280e91af6033401c8d9b0326072201cc0371c06195433086530dc60f2470380ef1a8603a46bd802f01e6371407a8df7019a04041a18dfd069a37ec3118e050866))) (q (q (ReplayFast.packedGroup 6 0x1c7c38589c313da0b4448084b9092a06bc0bf8a0484a727b405bc9c3144a273c1558609016e152c2a889fb142e283c20284c509da1fe20d9cb6b0365084630193028413105c27942079506182a0fec0b9162107c61db931a83c311cc75a41c98a0e15a20dec2330d3d02ce385871f016506de05a8098836703ec3cc40d18a02417c0ef82111e0e03420d3cf1f001648320d2c1fb0a3641ec15d419f843a065e11580008327167491b418f8b2e00320c4c1fb140d060618e802682f3079475e827a82ef264c4bd836312a105c675c8f0522c5047e75c837e813739643df8b24812b12c42c3811f012a026c1b8804315ae0e8a0b0c8911366267c0fe89ca82af3cf45098a9303ee2c0204dc09b023e025412881570b0e12c497e415b8f7a32fa0abd2750962047c04d809504a215240ab40958b0e12c41ba8ff32336441c7b48577030217b42d59275094a02543d741578b0e0ed46f19118823f047c1ba836d1e4635d4717411f8b0e12c408f8630828f31e40078cc8827731146268ee518bd047e2f182c91f39026e2c384b10276402400982a1023e0a0413d809b002249d42e7411f823e161c2589009002604ec0a3826b057d051e15080130b0e09f404d8da307ea173a08fc13b0b0e12c4250836d028e18c42f282a1059a3c8c04d83fd023d051e09d836d0942021c2c382b3059a3c8c151809b050212c48049164827712c420f8411008612c42c38e56826f0cfc1f2411f8b0e09f414091e304861e4a08ed2470599042e2cb86ac81ff134413740eb896e38b205dcb2307d62d9a05cc0ff04022c4c05d85010afe03ac57980b915b24b2c00e8ea8820341e401340ff81fe03ac05c92cb0aae18843b9870b0ef61cc438f80bb088a4bc43be8b1281ff02e456c80eb15e62b2493d8b1281d72c4c05c8ad908ee03ac31087711c9608048ed8b050a8a02ea075c0bb01d6009c41f80fb01fe2b9c51c8b1301722b64169925881ff2c4c07f855908363f8c95040ff81724b2a07dc5012106081c1048ba906fa00aa075c4b11fce02ea072c4b10d75033e9788274803b101c00e40b98172033c07281e115f903968488af323022c4a067c0cf15fa035e25b8d490f4615fc22240cf896e02e42fc8e9915ce144c00f820d1fb207bc59a82008177009457e40b9a43612d42fc8e5d254102d610e80008167101c0d940b19286167449f400b80163c7a050c13f02d5027604e827c812312cc14a4081937207e4517405d859e2712020c2a705b900de2ff87ec801716742cb8a148003000404880371c0600246cd800b1a8600c400080811bfe10ac0bc80ba806f0d1c000400b869200060598dc5000205246a180091b3600c40208037030a002c0408dff1bfa0b9402e80b31b8a01fc6698189044202d46bd86ed1d92067c32e8db900de40b407e80d90c7e04746fb81f103523754024826c808302cc6e28e010002010406d8100808302046ff800b1bfa0884376865d0166371400080091b3640b40804037801600046fe80b31b8a02046ff80091b3600dc70081491a8600c406d9038806f002c0598dc5000202046ff8dfd05ca00246cd80370292350c0a680311c0606246bd8221016a2c3437486d51bf61b74064842b0712033c23c400b9bfa111c0058e03089238140208a8d1c0101060058e03000202cc6e281491a8600246cd8031088e036c03584710caa3b2409f902701f236e40c7811e801702cc6e2814d000337f40598dc51b52002c000844d02c2380a000c0011b5202046ff8dfd00820882046c3e30b6d01060048d9b01f602046ff82e5078a00dc37286e90de21a0c1b39127111638146dc80831b460b2484d400b9b5237f40408dff0012366c6a1803100160104110400b9a8600046d48dfd088e114c2268e051c0600246cd8031010237fc6fe82e5078a0d5470080db00d6194c32e86e30db21b5c4418e9b06ce0fc42ca848f203e381a000c0091b3636a40408dff1bfa0f141c480011c0202346fd838f1af6002c6a180a1089a10ba050c03d1eae010637486ed0d0619740588fac801700246cd80fb010237fc1e280b31b8a01047c28ae502c206146dc8e03037a1134781800b0ced02366d480011c0237f40468d7b014202046ff834b0326380a046cda9000238040408dff1bfa0f140598dc50012366c6698b0d033e36e40de80b91bee0d3c6a1803101b20234226806b0016194a05ccb0d009609b40d44001871200246cd80fb010237fc6fe82e500ba02cc6e2807f006e0e341c58d7b1bf6012c578905915ca06146dc81bd0172036c0708d431bee058413382711c0637d46ea844d0002075c78b40b9837a00246cd80fb1bfa02cc6e280811bfe02e433f86810d0e19b40bb84911c0a3e841f18e07050e0a2c6fb82671be902e60de80091b3637f40598dc51f5a113470181611a8600c4342806a816702e407280b9037602046ff80091b3603fc6fd803d016603ac1ab83411a8637f406b806b0cae19b2075c0eb1c0502ce05980b9068637f4224842e816702cc09b8d430012366c07f8dfb007a02046ff80b9078e01ac32986e31eae37f41a0810a826f02e41ab810b89ba380a07fc08d01d7137405cc0b9038600240b88359017203ac70140ef83ae3bda05cce05068e37f40408dff0012366c1a880b9088e116c11080ef1b5102e61aa8dfb010237fc700835b1a86) (ReplayFast.packedGroup 6 0x1b2438890b90f12013c31485eb0bd218440848fbf02222a6c6198bc9091611041d992e4822303b408281fb014242e43c491ad0d8e1cec8398eeb021303b4308905d17e229d45f58d771d423c34083c4b302710416076804f014218a42f4861120ba2f8461084c5020a38e473083b3114a2ee2082d1d51772122c751404f809e03b405086110aa20bdc1678a8b149226ac15581a4809f41742fa8353020e15440848111009e20dc659858f075a0414778816f22ca0b6c1404111a0ba3f6c086c1cd224504262a8810706a641740848f3b1b190426050861120ba168408641078c22028482e810702221e8a083c6292552179c3088107021235dc2c184af0aa637e2084c55305ee184482e81091436035c4fb89cd142a282c26291668213184418c81070c524aa49278353045602842f4905d022210fc26c84a51e1a0424004c0091bd208c46ad41098212083a088c4af0876043626a8f0d1b39042631485e920ba10fc78a84d904e6129416e819d1ce1041e31492a906a6184411582f701da02842fd85e70bd641742fa855306160c6408884af10620fbc7ec810d020e399c0bf810905920d7c0f681ef1d46146c39a873f1c961b2c86390a5235a2d62084c5b1059205bc16d81190ab6042208cca1b01ae28540858a0a822313547868119122e044208ccd7708763672088c5b1069a04da084c2d1131103b63088111158a042458484c501da2b5431485fb0bce296c4958553160a0b4c1f58a351cf2164c7e58396822318440768ad50c5217a436941098c22417457140ed8c22417457180a10c22229458440a18226154c05080ed0c2205ac08c8ad5021211c4314811301da184408c816b15aa2c242a98109080a09541cb811084ab29fc58488330bce095414f864c84ab0b740e188d6823305ac07681130c22046413882a2823305ac08c861101da044c1388f208233154c08c8255021203b408986110142262c4a583eb08e20aba12ac61101da05ac089825505160a8e4c7811917910a2e0898255021203b431485e70bd2184482e84c50aa60a2c08c840508e2262c088859713120b9c936428b8c2203b40b581131e42095681980a082d7154c0768611022618a42f48831087e18bc2208f2b04aa179c0b58b0915de2b145829249040237e48ff8a7e82d718a42f48113087e18bc22088311e56095407685e70c220b444c7894b12ea262c9248989059e37e48ff8914821303b431481130bd2184482e8ae302122e8c12a813985a225a2084c11320ba18440768ae3023209c44b440ed81da04e4084905d0aa615440b58ba113ca2b3c5d58ba703f608747de416b8aa2154c0768629022617ec2f4905d04aa3cac418844105ee05ac15182d105150a8e96884f105222de20b5caeb15ce2b8492e84c881db042431481130bd218440b58f2b08820bdc1158001043a03b42a980d70b3a131470c84c90f1a154432590fd13b503b608486110456000410e8e6f01d905ae0768139021218441158001043a0b444db40ed8c2208ac0b580ed0272042431481130bf617a482e8001043a23dc4788f2b106223d414882958aa6035a0b5c139021218a408985e9051609540b589f085170424308819f120904e62a9828b023204e4084811302d60284482428b827204240cbc9c702d7087430881968273154c084905d027205ac4dc821d15ce154457084ed0b3d09c62a980a082d7046409c8109022618a42fd905d0aa605ac138842909e202844b6427185560ae4770416b8aa2154c82e80a112cd04e626284710c52044c2fd8719026205ac0e188c88223131475385dd0f1e04c43988fc702d5042682e828b0aa6042413880ed0222046449c813912850446076811107da0422076c55301d909c608881090aa6044c3088b2b0232028449f41118212044c31485e90c22095408886290bd2044c4188f2b0882095421281090aa60a2c2fd905d05ee044c9678291163209c4264855116350a462ce83eb0c6e39e2084c6110c522acc1458553156e167482e8aad0bf615444d98ab102123a9a145c55315760c14076c113014318a42f5905d039a448c16e816b014203b48138015237e0a9c7459051059904e6262847100e61674271878907d61cdc09c82b91f8509c626284bf166620c45a5410f821e4a34087802507562e942a791f31c91043e23a8271248a4b842a2810f05a22b8c55689b90a9e409405c410fa48a24e44b488f90a9e40944b64023804611042f884191f3e1dac0874271804a11bc5f192c915c2187416782d10ee629cc86b871f096e20a40949159039a329c2018bd7035e48e45bc426d83ee29ca134c4bf12f9099e06385090bb1097e0fd87b6823b05fc08e42579f2e03840698d3484a7392c81b40d793864a4c05bc253144a095c05b8a23141e035c08989c30f0a1dcc3b090b8816f035c05b812913d9095e4e18497144a035c08989c3139e0aac304825703de46b4361871d14d228742c6825313be29c46a48a05250627b212bca69143a163412989df004e288c2a18a711a92285c50289ed09ea130420383631eed094e2408d790bea283c0128a2281af094c94a80d714b6288a06bc253252a009406b8a0e84a7273c4e182d1120207341298a23004a283c51289c304a6288c4f682d11202095c4ef82cf135a43945348a0524f6287212bc25314464804301861f0ee6)) (q (ReplayFast.packedGroup 6 0x1fba0cec2cf01c600943b9882b10261f2428086b50e3e1acc071807b00fe08440ce859303de15cc013818106ea20747d18822833b01e403e930e832f16742ca88e082db3e8c43d41418392420a09ec2d10f2d04ae8ff81238b06091c11740e380fe01ec0718119115a048c4428fa30e4a1e3c475903710bd048e08c88450006352416887b881c7038c08cc48d0011038e08c88db01c61ee425988eb00f601fc128817f039e217c304812311ca445495f8ca307b621f2091c8eb00fe01f47e74119908a038c3dc8077233205fc1678809048e1ac47ff8871009243aa086c17f096601dc03d807f00f201f431891c91942328c63383db01960e0407380e90b9d038e1688844810b021404380c71a4902d6015820e815b292c2cb85d10f41013e7848280802711ec7ac8e9900261d4c96292b10c5e013c05a810d065a02b49738310815b18bc198811905820a0405680e30ba90436091810d066a104c7088f591d3222ac23d8013258a4ac402780b5053e0b5c0658d330f3e0b4440c4123868604360868f5908f6004c96292b1009e02d409184131c223a6409591b50b9a414c06383d508da0bd4010412b8026043423d92b11cb61192086c4131eb211ec00992c52562013c05a835d0286043423440b5a01e11ac1c1835d028645aa027c41300264ac49628e111d323d64015804f0a9e083c97f402b805200aa027c04f00264ac423d8f59082602d401591d0816b004c962841308f64ac474c8331016a050c23485eb25c902d6009847b1eb20cc4962919d04121d4c1ae80ad20a64772027c083010e13a2015c5830a1e00aa009c0130b0617e43188e991eb2004c18583170826384425793270b06083c0f1802b848a05aa010c7950055004e185847b067e02d409e8f59003e0c5c0958021018e004c7cf85b30bde002411387dd2386026443088bf009e211a095c123087611ec18583170826384474c8f59025643ac121850b116205b4474814103d2158c16e416da21e08ac0f6413d8826384474c8f5923d618bc13f88b105920b141218d51005502d618584131c2217e405a86151d623d84732813d15be399c26b40b586160c5c2098e111d323d641a9819d034a47ac91a84d7032e031c0b680b4834b0c5c2098e111d320694973820e834b048c21d830b062e104c2fc906d111a184c88a8554833b11ec19f830b062e104c12c916b08c617ac0ce92ed239a15520cec13d0616104c7088e99246a3e7c05ac0b50055065e9388f9b05ae2bea0b5c575209e15e200ac01500a209dc4668182826f00cc7bd41198a061072071c09701c612ec23d835c82230144022835c8213139c2868bfc820b1d547c040ed83ba47ea05ac1831ce10286262826880130b0c004408ba11a252a040c2cf14e901ce039808115c101ce0fd826c809f0874155860d09da1adc1ce87348013154c0048073009e1544558404f801201cc4d9808b001201cc55d804f20ba2ab4262900080e7013c00481970aa20024045804f0c52179c308905d0b3a02d426280730f161e34399864b014220b44de80ed250a041410040a1809e1314039878d0c96167400480a10c5217a480088cb150e13242df83e706460bdc147835d05ba054c4528441136d03b64de9013146502d60cf89b881170024027861102122ada004c04f0c22022c2a981090012022c2a98b2f20ba2cf45b380a1114900262a980ed0116013c31485eb0bd2184482e844107662f6c26a855101ae08ac004834900ea054c16e82a7021a0d7c05a8b67167a2d445a381fb22aa3902086c5eb05ea4bb2004c0d70766002410682c125d903b62a980ed0116013c3088109833e035a076c0ed011615445a840ed811603b42a981eb011603b42a9885b16ce144c02786290bce184406b81fb020a08fc5af40ed81420bdc02790fb0e7e1b2c8d681fb052a022e2a880ed021a0424045804f05a223cc12f893c82131544084410da0ba0734088410981da022c17b804f0c5217ec308905d033e0d4c08692a3055613b487d84c91b8e1cd4383852b05a2113c47c408b81da0bdc2dc804f014218a42f385e90c2241740848551033e27fc50987e521f61cf439b86fd0e221d747df89f10626122c4f1890507d6022c87e89b1020a069a088c353224504262a88b55009e13b407682f70a2a41745a080a10c220d4c1a689d304561cdc3ae873d0e2216e47df8b3306262c8c05d8d59221503b602780a10c5217a482e810901da2d042a88b5509da274c35b873d0e223efc599843d096e0c12076c551009e042482e811901da028431485e905a20442076c109009e028431485fb0bd241742fa825f0f9a1edc0b081f505a20ad44798cb301d904664e4825f166d044649e90d1114a2ca2084c6290bd2013c05085fb0c2241740cf8109022242ec1d982d1120a0a4447a411185a2241447c88a511ed042630886290142013c2a8819f0bd217ec82e822b0002016c10f90d10212284c4fa88a513cd04262fa8481055603b44ff89e30a2227c2076c4ed0f6e07fc0768a870992232c03982e107d61e244eb87cf0ece229420740eda51627ca027c55101da0b3c02786290bf618444d585530faa179c0828118809f03b431485e70c224174027885516722d745a68a4903f604145ab90730b821cd2082cd770b0a47fc2da8fca809f03b408281fb014246b4363873b20e6) (ReplayFast.packedGroup 6 0x17d431589ef138a28444fe8a1f049610141678dbd135e2784051869a800f017c06f85f7034e050c1a382a1041a171c16b8c55000234046858cbf0462001a0a1c043045d037e02f80430bee0d6c0d382a105ae17dc2fc81431a0e00941d5405f8bc2177c16b80df069214fc0218fdf0bc2177c2f285e31a12017c932819c81bf0b5c16d80430c5a17dc31581f501be039c14f912306a20ee4099814281bf07d402182db05ae148c0b78f6707760cdc8918351195a315467f8d051a02037c7c4416f8bc2177c0b7834704323f7c6568c551a0a34046478d811a1107d616d82d70a9217dc2f085df0bea03d41aa8cb71eaa05ba0a4c3ab17dd04f60a4834906b6054c6478d011a0e113409e41f18bee17d42fc803924c60bac0fd83ab17cd0696253819d8bee17d439c41618dda07d20adc1f1003d050e2fb85f5041a056a021c5f70286083413480430bea178c24181470f7a05843c287711c96482425e8ea0828f051c65f41438086067422385e31d62120c0a1419d90ea09ac02185f70bbe17d431585e304e23ac424181a5241206740f282270d363cbc04f8eef014646d422b427190ea4182134c26b00860a3c2fb85e104ee00946158b550c0609a475e922d1b5509a643a8271008609dc01285f720c22c0416889870bc2007c92a81e51b5609a41ee8d9884ef09c443a85f70bea2c545138c2d03f60b5c65f8ebd034b010c2f085df0bc606920a3c4470bc63ac42418145028d09c62fb85f5041a09c43de827385ae32fa138c5f704db00942a3426b8a92010a134c5e10bbe3ba431240438bee17d4021855483170c344c841438286053c09e40438bee0a84106887504560a3c2fa84830b8e010c04c87bd197217246668cc90a4e13846618ca5066a4132021c5cd0bee0a841068875054a0a3c2fc8025026609a4136804304d6138465240438c5a178431581cd2232062c34a804284db17dc10685f90b9209ae23b874484d30b5c683419b8456066a0cfc523033d042e302859722ae042a131c4070982124c77e425f8f161ffa12cc2470d62160c52a81ef219e1edc04c41238246141c8ff425582fe12cc0e7887c848b034c12e8296847f0ac47f7421b843602fa03bc79d00ed08be16b86bc840f41f4833833304fd06ce0128eb2814302842d6897082732ae410e89c4820f0c1455d40e592ae172a040c5f701ca06ca03fc9f7048a2b8c10385f5010201fc53a8fd9096e04e2040cae30102081c1228ae30bea3f641178be1020e08fc10385f51fb229a425d422f848a2b8c0fd822f047e2dea122cae3040e2fc42fa8beb255a09145f081fb20e60b4439b89690eba12045bd927d17da16246c587f317462f64857877e848b1544103423f840e2b8c2fa8481027108be1038ae3001211bc2fa82cf14ea0b447ec858312d212dc86f8ba323522f62103c22f17c2081c57182cf14ea16341688d4912d1081e5718099174611dc1178be1111e0b3c53a82070c3e0b443bc877b12d2192c39892f116f6000c2a78bec845f009404c421f8be20aa484a84428007000c348421180061162107c0031ee108260018eda83ff000c31d41f5800619ca05fc003017d07b6001866a83d7000c32041e980061ae209ec13d1a0d078e6ca8098834f04642aa409b843a026a0d2c48320c21764904419d88360cd4268846283370874313800082db08740b64197890e00220c0c181183600240c0848d1835060657b914d004a301c0c08ddf004a301c0cb8b85176e29a460a84770c421de4325854f18320fac84e8545181d065e0128c070a8a004c6078bdf223a1de43258181170a0b444be854f14d230649298c1483034bc46ef416d85261aa483b413d801e31fa086c2ef05e614fa071c20103f63092068c5550a3e0d72067c2d10eb102be2a089c480ff0b3c571407d932e264c2cb899a80f7208492d863280f3152404c407783664372001c0e30006180c2fe88668007000c30e80e28007033c068813d02da000c01280e2800701dc03d807f00f201f4415809505a21ea4259817f000618c463391c9021a328c65083db233202bc065826b204505b63b9871f01c601ec03f8181004a05b445041818ee61c7c10980e30302009403d807d114222e488188691c9e175c83741818afa35240718025032d04f60718025117503463b982130a9e20f48b7807f00fa0b443da8a6911b2159427a91c6819f1dcc06780d101c600943b88e4b027a214c45c88c30c06091c31a8e1f0301065e3d482d1105506062c98da5033504f609e80e3004a033c126877301a245dc2dc85450b0216c209ec197019e1dcc068813d0301065e067877301a21de43a084eb0a0213fc42c819b032e364c3ec4181a25e080209ec7730dde01fc03c8faf03020b4409e4181a5e23f2c437413da25e1ec2068c0e3004a084c03f807d1ff615942eb88c3109a16342fb871f00f601fc24c88b305a2437c3e040cf81c600943b9821300fe01f40678ffb118603440c087e71af204f20c0c2d3059e35e43cd40d181c6009c0f7821300fa01fc7fd881104263f5437786b300fe01e403e82630b760b3c1ca8816819f033c7ee8800819f01ec07180250ee61c7c03f819d0ff61404068802703021f9c3f882d11f461e5c06787f481a31dcc38f807b00fe03443fa8fa30fe206942d187ee834b1dcc3778fba81a31dcc37780d11f76)))) (q (q (q (ReplayFast.packedGroup 6 0x33443bb82251efe1ef4301865322da3b3c86a406d8a4616ec0368c4d1972333418d8537198501b62fb85f50f7a39340ab406780aa013c0038c5d19b633dc663877704663b2c6e040558bee17d42aa8067009e17dc2fa806f041a015462e8c4d0a72318c2dd81fd01ae14640fb8a8e80ab14ec0378067009e01b429c85f50bee0834291835100aa02f42dd8ccd1a5e08d401987bd01b6347c2398d6c81b717e459389b6817b035c11a8cc9028e02262fa85f923e101566958d19198e0a1c11a803300aa194c32d86e30d7e220c1228d21074231d2036c5f70a7601bc10680670a46013c29c808900da3462044c03f000e013c3bb85230112347c68b8ccd1dbe3c9c02a40898bea0a1c2dd81fd01ae08d46618cc11dbe1bac35f82cf053501be003862b02f101b600387771a5646e46884067809e001c3158cf718a614ec06d8cf300ce01b40f2827a80db001c027852318a614ec679853919fa33dc0448c6f01b6019c65e8d390bee17842fa862b0f7a007c0ab838900de01b467883a119ea15cc78c91490dca338c35080ee80df001c6298033009e33dc67980db0a4601bc1a88cf105c23b7c37286ed0daa197418481f900d101be027800719ee314c67985f70a460d741d08cf51e320b94372806f0de22a5468183668113001c67b80db00ce32f42fb85f50c56022414087bd003e0e241308f2c80cf001c2fb85f500ce14f4076820d19e200b4637824d0209019e028853c809f0d5402785e10bbe17942fa862b0bc602f41e983d107ae0f54932857308c6019c0878e8103e2332a033c143017a0f542ef85e50bc617841e8926507a6118c31583d70ae6019c06c85f50bf217dc0278cc901be346c6918d2f1a5a00cc11a8f0d1f2612146e4925d0cde372c0f040bd809e17dc2fa80bd19920d0c06f8554817b050c027800702de0d0c1a6803f01d203dc07980bd0ca603e465e8fed197103e600380551ef2334205ec0070c5609ec3718ecf01f202f42fc823501b201546e0865b199e1afc12780a5053103e60038cbd197232ec11981d881ef03e432986e31d9e04fc00380f7017b33cc6688cf105c208c405e40f7846a370407b8cd505c2457c3118329088e337c1e68fdf19c103a6027814302de0d0c1a6803f03ca03a207cc00710e632ac02a8ca481e703cc79140e9869a001c315827b01f2194c0748873000e18b42fb85f50c5601546558fa102b61ef202ac23500a903e61a686e3027e03e46728ce722be188c170844719d60ca41e68fdf19d904fe6618cc105c2457c3118329088e332c1e68fdf199903e63718057000e075c0ce8cf319e20b848af81ff088e113407c813f1919067611a80d905063c6a0cac88900d105be2918ca8828717d42fb8555009e313462f85e303e204ec83a814518a903de0038cf31b82335a074c007206232f2037c0330a46001c03786530dc63b3c19480bd079a334429c8cfc81bf148c0038c5f19f2346c1a68033046a0364689806905c2194c3718ecf06520f34697853919ba02f60ea80bc80cf001c2fa8cf919f6043c740404398ae31646268769189d00fe0218c57007e3132027c0df068603dc2fb85f506aa155403385f7041a419c003862b009e03a40ee81e524bd03a6098816901e617842ef853f07ae032a027c5f722ca083400385e10bbe17e43158c9d1f32457429f804f03be42841eb80e90801019e2fa85f700ce1554291820d049a001c0a18c9d028a322c0de8c8c828717d42fb85550a46083412680070c56050c63e81bd02f231ea0a1c5f50bee155429183550bc6050c83a8c991926003c5468ec6828717dc8b2820d049a001c315813f088e05e40078cdd037a33e207bc0670bee17d462c8c5705c20d548b2855518be148c0788c47028a31140078447027d03c62fb9165041a001c2fc862b089a003c1958c450dd23e648ae8683009e222c0d18c4880cf019c67f80df80a2001c2fb85f90c5608341608f8f06420e9c0274067800e17dc2fa85f919de315401a855506860d542918d011a0e019c00082331fda194c371915f088e498a033c00719de036479491b91a15017e4f782ff13c1010e01a80331981001e43a8007042a0b6c021828f0bee17842fa85f90c5608ac0f28ebd228e148c2a4853b0aea017c03380df01ee050c4208adb15d22ae41008039080a220417b82d902de1ef492a8931033a08ec0ca87150eba16fc2e183c30b36036c75f8f890ca632c410780f0832b1c2c7df819505ae32b20cec5f50d4a392c96c8b1482df438c11b414383f609ca07bc043051e17dc2fa85f917f207f43e38bd1187607ec30782ab080a13bc11b8ef50ce9037e2fa85f7000e451c115854900ce30a42fb862b0bc207942ba85f5184a2bfc2fc804317ce052416782d11522261434d80a317160fac0c78c2c80cf017c1478007042a010c2fc8f6b0c5617848a381e50aea043c30d87791dea08dc3b9870b0bee009411585490bea019c0fe8be5177a0ae4719406780be0a3c003821500863dac31585e1228e07942ba810f0c361de477a8237047600cc0338ebd003e17dc012822b0a92089c0e9862d203a0f9c06d8f630caa1a640a183510772039c153824d01ee08140b382d11f92261a02fc62b0bc2001c8a381e50aea08ac2a48043051e17d42fc80d724c6017c7b585f7004a45b450985971419017e2fc80430bee) (ReplayFast.packedGroup 6 0x32a037c5e30bbe016c231801b006201bc00385f50bf20d3493181f119e208cc6608ebd19a901be1a68d1280b70d0c00d405981b20a72018cc6100b2311c02d8c5f0896003c6228c5502aa00c202dcc6100b2311c0e0801b06820d2c62c8c5708a60f2c7ab86e90d063eb40ae8c4480b3315463081510296317c018c4dd1895006e00d8031009e001c31585cf0b7201643bb805b192e326c64c834706a2324c648881f0cba1b5c26f881b236e321c64a839107ba3e84632405b80b605440a68d091a0a137c656405b8062349c683814b1969016600d8031188e3d2c62f4051809e16e40038cf718a61db467a401b8262177c2f1907f0062013c003862b0b9e164c2fb801b03de419c106916505823ca4126806700a2016402d806f00e217d470d8ae880e3001c31585cf0b5217842ef85e50bea178c74092650b56039453b406f8bea17dc5f380070c5a18ac2f18bf5214a361c1af823d08ae129413e81830146203a02dc5930bee009475d8be880b317d40188007009e16e42fb85f91a52318467d8d1d19be0a141df82330636193c4fa89fd13ca14a43844051800e013c31585cf0bee006c1608067041a093479480310b2616e42fa85f900a234a46308cfb1a3a337c14283bf04660c6c32780590a4a016c73d89ee80b317dc2fc86010c361dcc39b8a7913e20e1c509405180b20704229805080cf0f8478e4051809e16e40038d1919e6316466b805107820a1411981e8803700c402780070c56173c2c985f70bea006c033806d0a7208b4114827b00de1ef40ab912d08a633cc11a8c5880df332c2298cc280cf001c31585cf0b2617d42fc854900b6019c4f7809909da39ec4f085f50a92001c2fb862b0b9e18b4513806f1a5a332c1a887bd1e8a039413d406f8bea133404a8a0680cf001c31585cf0b26009402dc5f70bea28449018a128037013c2a485f50062001c2fb85f900b627d44fe89b913ca2a0c168870911f2275c167801b1349016e003804f00b200c431585cf00da08b4114827b00aa0d4402d8c4d198e332c65e8cbb198633043bb81c1078244e43738dae80b717dc0394055800e0bea018c04f0bbe17d42fc85e308de00c409884670a92498c02a822b00d9015623785df0bc600c409884670bf217d402780070a9200e42fb862b0b9e08341608fd106ba04447988f4f0146033a028c00700a900c6018805080ab1ddc0708c5280a3013c003862b0b9e17dc64b8d2900a2320c0078447089234642a483e106763b941608cc680a30514682403188de014402784db19361524684800719f616e40a28c85045600c470b8cde80a3317c62e84db18c1013e02a804f000e32a4291805100b6019c6298ce319a21ddc76281d880cf016c0288ca90a46015402780070bee18ac037820d24be074c033877700e2336c7628dba80e3001c3bb862b000e17dc106925f03a6005c13e82c122ca148c03886531d9e36ec05e406780a218ac00385f700de083492f81d304fa016c06b8ca90a4601540278c5d189e16ec6dd8c630d4614dc37680da80b70144654852300aa013c00385f70c5601b4106827d00ce030462e8c4f18aa314402d80e901da316429b8339068e318c62f85bb011103b617b8c5d01c20c8c1df8edf06ba1b9c0a881632272311c0dc8c4a81d3315c6d683510742316462f8c5b05ca03c4623814b01bf138462540c18c56001c2fb820d24be074c00b827d058245943bb823319b602f66678283049a148c2fb85f50bf202f466a881f0ca6197435586e30dae090476f855719ae14dc19c834719c233742dd8765021e2f44614908717f102f62fb85f9067e0e847988cd719b2028c78c812f0dda02f463d406780a218ac00385f700aa01b4106925f03a6005c13e82c122ca32a4291804f0bf233dc6298ce319a21ddc0338cf106c20e847988cf501463c6409786ed18fa02f632e902c80cf00d414485f7041a09347b24051809e001c2fb8067041a077c783824d1f1e014405e8cf718a631bc85e8cf0817b02f403381df1f1e01442fb820d049a3c1c02a804f018208cc66d8c6d217a3352060c007009e019c783825703be3e3c028802d0bee08341268ca90bea31746218c571f020e44333874d0dae31643b2853718c502f60338f07009e077c7c78051005a17dc106824d1952015400385f501ae02f412b80c118ba310c62b85bb1f020e44631874d0a6e3162060c0c119b60a140ca40c18a4616ec0608cd51a2e0c6c29b8d0c8183148c81f86530caa1b8c3308edf1f0231dc29b8c70817b001c67b8c5318de33c4060903e80cf001c0378cbd00aa33440ea8c530066013c3bb8cf70bea01b406b8ca90a4617e4033824d1efe089410186530caa1b8c767869904464354401828d09ee0aac29b89ef19e635b476f874f0c1e10141748dc680df015403680d71952148c02780070c5601bc05e8c5d189e16ec6e08c630d46019c29b86ed0502036e62c88831dbe3cd205ecca900aa01b406b806f0a46013c003862b0eee02f466d85bb19c2019c29b828119ae3dfc32986e31e323b7c66c83a119a902f6654805500da035c03780330a46370476786531fd901be2918055009e313465c8cc7063616ec6618537199901b6036806f189a08cc65c406f846a48a2036c00718a632f41188cd080cf32a429185f70bea019c02a804f000e035c0368c53197a)) (q (ReplayFast.packedGroup 6 0x2bca019c03b0066010e0078181008e010c00392f1009647cc5c0404b808e010c00781810f0a1de4325927d07d648cc2a28c08808f29a40034043800e29a4007854f000e02dc0c08c110f0a1de43a087c520862d1a01dc693001e06042fe8043180618743b88e4b0076003c2fe87ff180100ee00781811146001c2c1824714aa433c5ff803b24d2064a021c8a31402003c0c085fd000e362c5d684770c3e1de43a0803f18022d0c821854917fd00fe0028585222900ee28780050052003c0c08007004a09245ff9121180615f47af816a806b11dc10b403384a2001a007caf5006630140c48181001e2e0c0198c051692182401a8c130076305c1f587da80772bd45a482ab211600cc602800f1706001c28e8bb522b61cd436682bd0a921c5a01ac181000e422c0198c05001e22bc2c182470056096460b82a124bd00ce0198545013100ce0c0908b000e29a42a78c17001e2e0c1f58c1324861d7c3998a07250a2d22018c5010afe3d440b582ed06f200640b8852e805f0fcc1b7401b8b2616740f1400f800a1204003c00f05a21eb400d8aed0b1a153c0038011040100b67fb8200800f003c168801b15da153c579802d000e2bd2016c0090a862abc4dd819b15dd006e00782d1022a046457a400f801e25ec00d854b12e9006e49d88fb0586067a007c7ad022a25cc2c6854f001e25dc008c5450b01003e08a89730a9e25e4003d1f303010016017801b08de00b400280070bee17842ef85f50c56178c0088159001e173c1a4855508d214fc0f88ed11e6d00be002814f0021006e0168005000e18ac7c1802d003634bc0038cf9000a17dc2f085df0bea18ac1a483591a4e16ec0fe855501ae14fc7688cc903ca07dc0fd827b151d00b6008800502be00b4002807510ea368a00dc01b002100b60028359002200140b28db1196a349a00dc165000900460028007027a0b72007c359000b006c002804f000e18ac00785cf07aa0ffc7918456801f006c002804f0a9218b42f285e307c602347738f4306fa210c0164005803645140278035001e006c00283d507fe3c8a002c0050036013c003862b0b9e0d741f1848309b1003e01a834d0c5a17dc2fc862b007e013c2a4801b000e18ac1a685cf07c616dc02780070c560d342e78593007600c40368005003612f42dc801119e6335c6618285006620bc126800e8023001c027834d0aae006c01a862b0b9e004401d87770bc200bc0218095033100be018806d0036011c01782e5009500be017803318d5012e1e280691f26194c22386d924ae123c1b44047806201b402785b9000e33d466c8cc518e60a14019825d105d010e003804f069a155c00d80350c56173c008803100da00ec2fb85f900960c8416f90b124e2111c24780431a4204dc6624043878a4154110403b806a020c002804f0b7217dc2f085f90c56316462d83c505ca00ec2ab85730b5603341ff8c5d0e020e241c6838b1886315c0258f0706a20c8409d81a31fb500ee02785490036001c315803b069a02342e7403f85823c1c1da8f308077013c00280310a92316c00d8c57007601b4021808d18c500ee027800518b2001c62985f70bea3c1c1068c431e9e0934069803b1f160e3c02686630e9a311436f8c5d01920d5462f40358036013c2f085490c5615e4046801b0106013c003862b0b9e0ffc0234031809e1524115400f8bee17d40284005800a0d1c62f834318ba003c06f402d87020b32007c04f000e18ac1a185cf0a92006c2f0808d1c7e0742002c3430036013c2dc80070c56173c2a48347067e00146898d27006a003c66480550eda0164691400f800e33e402785490b7217dc1069057049a4b0c66e400580ae111c003804f067e18ac2e785f70bf2003c0028031005a00d401f8f4f190208348b2806f22b900c60028057088e003c003804f067e15243bb862b0b9e17dc2fc806b0ca619f4018820d22ca415c126805b00ce4574037804d1e9d01be04380a3012e16ac8e54067809e16e40038c7d19063fc463d4031800a013c003862b0b9e152400d803100b3023402780070c56173c2c9801b097a17dc2fa857104f601463de8a7902ad00c60028057088e003c027833f0062006c3168c791912222c64f90c3094219e48f1400580ae111c19f803100b2001c3bb80510e06195c035804f000a00fa02cc007009e152431585cf00360f7c2f0822d0af2433485f4051800e013c3bb85b90bee0144106824d000a016c02c804f0b72001c67b881b19e9016e02785b9000e016a002c62b0c5a0ebc00780070bee00b400280351e9e33c46888cd51a1e32446408b0f077a0a141048cae80b733c49618cd480b34b0c66c881b19b501460038777007e01b402c805100b601b4034865b0d7e194c33e804f0b7232546628cd911163dbc65182c919d10166003803f00da013c2dc8cf119aa0a1402c4057800e013c19f83470a921ddc31585cf0bee17d42fc806704522194160803f00da01a432e86d724c6015a02dc0070eee01b4034865d0dae013c2dc80511036336c663825b2585015e02785b91a26349c40d8d228063006c02780070c56117c1a185cf1136019a00dc01b06aa178c2ef805b08c6006c02783f707fe00c402b800700de17140388d2d19f2346c69783cf01b20a1c0398c9908a607040b08f5680e718b42f19027034901c62fc85f510f2) (ReplayFast.packedGroup 6 0x153c71387711c961de43258741001602cc02180d7038a493492183e701b7130400383b1062a4b5a06bd1f3204a041a059c0110a9e389c3b88e4b0b6208ac05f800b04020b444a08991131226540c584771c3208744b584831c29028e00582510166499c95691732542028c8f99320805b00b42c840bf817e09446a740bf9c4e1de432587410022002c2a7848501ae02fc97880db21fa2f2c8748bc481b72dbc8748b70817f002c06b84851c4e1de43a080be81af2ccc59691f3165d02fe6f090e91f2102f687e927d251d02ce2a7801081471654981402da2e647cc950401da122004600e80110365007600e8011004a159a00ec011003a00940b3401d8606004430c91f303fa00948ca401184a2009400e87850ef61cc43b98011005a308c0518007098202cc5dd80591d321b02059c02508ee02cc39740a3805a00743c287711c9600947578807097a09bc5f1402d804a00743c287711c9600440168007096638748f9817f039e032c75780ff23cd00b68c0801d802200946138c2b04da00740038b5520ee1dcc38f802d016601645e0402d804a2e3405f802c803b00945aa854720ee02f42c780a300b22f04496817f17d2007443540bd802200946158b5520ee309c4608185171a02fc0878216805b02f45f4401d81fe0952008c185004a0944126858900da011c28e84b3000e46045aa88c1184e2e345e0860308ee101c30f87730e161c7c8808efd20e249fc07e803d05f2130c0ba86890d1a07ac16a84fd1ca1002e0058dcf01b6163400e854f0021007600e80db0a9e035c005802d138e1f7c23b82d108161884978821713c5007606d854f01ae0164009801d063e27e45b18d5d000d00b600589f0803b036c2a780d70016151402c8013021e18843bc864b003a0fac84e8a1a803b278c005c0db01be007401680810a9e1e1406b87790c96038400590fd01d2490c26d8ff681d327ac02c89dc8017037c06d802d0102153c00540e181b6037c016808101c100b606d80df000e130401680e18a9e29e4005c545001500b600384c122a244ba00ec0db01be163423b8ea9005a1404040801c805b038406d802d08ee3aa43bd87310ef2192c2a780d701d21f5c00189dc81d317f423b8ea90ee2392c06d854f0ffe035a070c0db005a009c23b8ea90ef2192c06f82d101ca1f2c4da800701f6153c100927d01ad00b623b80df01c20b440728007012a0c3c01680d681cb11dc754877b0e621dcc38f870b030d038623b8ea90ee2392c070800709823aba070c0db01be4bc423b8095061e035c7fb88fe81bf037c070800704ea4ada070c0df01b6130407080590a8a27a42a791c101ad038606d80df0b1611dc75487730ef61c2c38f873104c64ada06fc0df08ee0384832800681c3036c01392b501ba23ba06fc0db004e4ad406f88f1136e037490e800701ae13048e0891e81bf036c01392b701ba153c00380d7098215148e0929681bb12cc0bf80d881b7036c0128a1301ba009406f80071f5612f4262826f13e9037e83280dd804a11dc23a89e71d3227d206dc0252545036689a8726816711dc0594005800a001a069c4a5000d033e1378006819b382449840c996ca2d849248b20816b0cd48b540ad987e2a045fa405f83de007c01582d903f6017a015c0ad15fe1f8c01580c916a6001c74c81cd177e101c12880cd00da162405a40cd985a488c6128007185216bc7e08e8b0f1205cc779402b800e03243f08e99177e101c0e68c2d16a61824911802b01120484614911f048e160c358801b036a18cc0a0878906be4642015c7e1097200aa064d11f015a03246128aff000e03343f18c2d117e01b4614889706be2092066d0ad17ce30b498e87250f1e3baa064caff17ce2d4c15580ad000e160c1238c2d0c0e03242c9857706be3f2c27587a48193103475383850f1205cc38f879109d102b657f87e3223e016c25988bf015a05fc7f18835039e0e62056c4150836052406080ac816b309461680c9000a4c542d7900500f100ae5088aff117e2d4c90c86b10b06024412380b50056295404e8227219e0b5c0db40c9897a1314911826f17cd02b66148b8b07d630b4259817f012230940c78be704de3d0425e835f015903062c48004817f111c0608b5511822e3430180c90c361dcc3bc877b0e161c7c325873121fa442c8be8e3b219216642cd84bd037603747b081ed017e2f04343871b099e3a547a4927e819311bc23b8bc10026104c414806081830c040608597225a12f4260800704de25241688ac2818311bc23b8b6d0026104c4148eb2817b001c33788e2816f015c0034005800a437a046c0050a650226002901680eb00142514073800a34f2038c005196501be00281a880db00147af406b800a079a034c0052189019e00285f280b3065c02c405b800a120202cd21b1efa162c2c781b31efa163c3d94057800a3a4a02acb6b20cd01468d69230803b0074003404fa1c246ca025c4b9008f0014318404381ae07f416889431332410c4c5403b8962001a019c091000d00be0bf80078232001a007c5970401001e0078025005e001c7d4803a805f001c4dd803b001e00bc0c0859d000e010c2fe9303146100be0238007859e00cc01d800f008606042fe854f150a18743bc864b000e48cc9024007800e15fc5b583e707d6295c18a8e89005e032a023c03b0a9e))) (q (q (ReplayFast.packedGroup 6 0x1c1c490690a9e0b440848031007e1c8c07d8e428147028c16880250182041c003873504a60182013c54f00560a842c480270226036408783f90e6a173c2a487070b26026477c80a28227147402c811185a202ca087c54f0056009c0fd906920e600fc00f4027804e016402441098e76041c2a7802b0a92026460e82d10171041e2a7802b0a3a009c60e80cd8a920262000c0010199032600080c880570004015405d8002017200dc001003504160008138820300048e940ff800236ca03ec00100f902be00080ae81fb000408440fb800205da04cc001013103e600087bc81ef00043e140f580021022079c0010f6503c600082d881df00047c340ed80023722074c00121810396000884681c700043dd40e1800223b206fc00117f103760008ae881b300045ba40d780022c8206ac00114b903460008aca817f00045be40bb80022e6a05cc001120502ce0008950816300044cb40ad80022ae2054c00115b5028e0008b3081430004513408f800229b2045c001154501fe0008aa680f30004405407180023102037c0011739019e0008bfc80c700045b4406180022f5202ac0011629014e0008a4e80a300045b2404f8002266a024c00113c1011e0008a7a808b000451d4043800226ba01ec001126100d600089c4806300044b7402d80022512013c00113dd00960008960804700045e8401f8002008c0138201004a001c0e68a1f005a0fa45e68407003e153c015823900f1007e0008023003e2e5c61d83eb039a00b41f48bcd187e00948c181850402009c155800700621824389864908e21faa016c001187e00940118027005a001a018c001187e182482487210e4a1bdc3c786331b92151450f802b01c61582016c173015a462474c8bcc803f007c0388022804f00045b04025840200048c58001003e2374259817f004a009c31e86af00a5009e000801f11ba009c08e88350486108a013c001003e05fc6af84b3039e23741cc4025896605fc0e791351ce2357c21183991069008e00091d71325007e000920e802300045b08b650b2e2da2007c001162a003c0fe400b82fa001a001c415000d0006001801f011a002c003800108de000c01381010c32007c5348b6b0a9e14042bf80230062092475c8e0d1e0a427c02290f9035629f432283e101a1002e00180270202007c53480dc8003008c00f8003004e29a42a78eff0ee61c2c0008e95091e1b1408081ef248a008c005839f00a23a5c555816d1459000601a8023003e000c0138a690a9e3bfc3b9870b005a15fc080850120ae155c005802500023bf41af82f7007a3d440d58a7d1e0e3c1432283bb008a2cec698838f0716004201ac113006a070c021801f0006009c534810101b212dc73a84c10ea1010e01a801f0006009c2bf81a1008d00d600f8003006a023400f848f0006009c53482c9006100d600180270202007c534823f00690006089848f003e000c0138a690a9e00b408081850046002c77e82f7007a389c3b9871f1f463dd40b981bf01fa05d4345808d0062000478381ac800329a411f808d008619942bf905716d606140378eb9039600040d58d670c8a058c69980d5011e3622000c3bb07a20f6487c81630906000406a864704363c32021c045041500d676b81ac805b000c0138101003e29a45b5854f24a214042bf80cb01ea02a45cf80dd0046047c53e4027803e009c001808d0265009e00f8003031a008c21c401f804e00b40128207003e008c00182d1007e261c4bf91211305009e001802d0b06008c013401f8046000c016801f0b06009e2a78580803f000c01a801f00aa07bc01685830046002c0128af915624594013828f23ba091c01f8f0f009215bc6a04035805a000c0128035008620b42084043800600b42809328806b000c0168007006a2dac3ce4035804a24a402c8ad301ca2c02016c0251d66153c950802d00c2008c16782d122422452016c0610046448453f4027843a1aa42a64023804e008c2a28132804f000c0468023004a151475940238006384c12380232052433a011c003003e151400ece130a0e0b043218247210647fc2c1906124be08fc24e8046802335f41198d848007000c008800b0c320c5c02c802703de010c016854f002600d430b8e270ee61b1402782d100c600740114063932a263c06b89988047028471387730d8a016401381ef062e29e405891ad02261224011404f896e087c7cf8505024a1694033402d8022000c92280110a9e00b2021c5450021000e0088545000500d630c8e270ef2192c0fe8201017a022c56240038146004402192f1004e07bc2a78e270ee602fc0058003040200d423b804e806b02fc00880a30a9e389c021818525e2009c0f7800b0006080401a87710d9a499c0318e8f16bd018e05f80110146153c7138043030a4bc401381ef0016000c100803524ce0adc3b9811300fe1d9c08b811b1c4e1dcc3858477085a018c436821080c71de432590fd042e167446f4035985e2e3c46380348007499c00180b908ee46cc08982b700fe3ecc5c88c3724f6018a03fc40700c7018c0034003830a389c3b88e4b0ef2192c0458003249a4b6425e84c1019e01fa001c4771c4e1dec39887790c96234c0018b94811747cc81280bb2139010e30c80110a9e389c3bc864b0e82002c06f80b30086035c0e2927d0115037e30c80110146) (ReplayFast.packedGroup 6 0x8e010800b0046130403f40238016000c0108ed901aa09442be80e90afe00ac04782ff0116029474f40218006002c047825101f600140448ed90afe022c06a80e900560bfc01080470202425c37d870b06be1cac406811a8043002c12880050afe00ac001808f1db2035417f80fb011203a40178053012a001c08b807f097a0d7c1c992fb0de9000e005825100f200840028ed9000500860058251011a002c6c580e9096e02ac0e681291d32291c0d78047204e05a40b9846f06d5000e0178003025a12dc0178011047e47bc940401580160302008c0ff0222045a005c05b000201240158023003e13bc00a80fb005e017c0e7809709ce002c08d8117097a100c2f887f9059a08f47d8800d05560042005c015005e03ec0e78023003e017c1af8087239646948ec80cb0132043c1ed809b001617a42f6802121b214fa011c033002b005401184e91ffe021c03040238002007c02d806300be014405d83630982012401584ef0c12008c2ed90a70e4a1e3c81b406380b6017c00a8063003e165c024802b09de13049248067017e3a6406c840700de08f48cf406f898216e416682a90ff218240644067a49216e4206860701ee1e2410987671daa2352031c5b9002a160c7ff808500c317bc0954015800205cc02f80490056003400a801f09de016c00f84c10192182415580232492165c7e083850f1202fc38f8e9920920362011c0bb06c63ddc03d840701be3a6401140158002016c02f84c10b0605ec041804900561ac403b812b03de026458585ed03921edc3c4801501de40f202fc00100c603ec038805b00de017c07080490056073c867801f012e019c04d8003210e018204dc0fb039e025c08b926f000d025e04a809b000d018e02d806f025e01240158097003e13bc1b18063001a0aac04e8e9900c203d420391f50df21bdc386843122b5027608f806701fa38c204bc07700bd01c602d805f009200bc03882470a0e160c02b91ff0af2025c03282c121fd01c6017817300b601bc09780490056007c0388e99023e019c8a58fc480e301bc03080f50239017e083809d01f600bc04c804900560e240008071025e017c00f80ed01421f441af812301e9027606b801f0002017e024802b00b601bc2c1809909da0384038812f00be1d7439b85151a9203d202fc24700be160c2de910b0b260a3c04e8ec281af035c083c05b00dd035e0248363000202862ab802b013213b4038812f01da1e82024c049024d026e084887c80930394534854f003e4bc4050804901ae01bc260809a8143041c03880a11fd6018a097c3eb00e1049e07d87a2823700bc07d811a818f0314063856c824b0b3c0fe40af815e02e2091c003022d04861e88064823f130425f8066823b101c2724007894e001a08dc4a9000d045e2558006822b12b4003411386ea001a088c37d000d043e1bb80068213134400340ff8842001a07dc4b3000d02f62578006812b106c003407b8c0e1e9203bce13024500f6280803c809b2dac03b4015809a005202bce13219d00f62bf8126801b003404a400f87d643f473c832f0eb900360068007019e0152006c00d00ae0342006c389001a015404c80ff0056003c07884f0801f034402a85b901fe00ac01e801f001e13bc00980dd0c0e1dd4003800d00f61d6c05e400d81a2043c2dc81090026037402a80fb05ee0ecc237800c81f7015407f802b0b72042400980dd0c0e00f407d801e821f015407f802b01a202a401e801f07d60c92006c3eb001904262c981db001d03fe2a781fd0a8a03fc068858d0b72160400f8035013213d402a859d026a02b2083c36323b1040e2628e7881ff00040fe805501fe3fa400340cf819e00f400f40cf81fe033c0548407098200ac27780ad0c123f043a58789047a1c7c3b38ff924f103fe01e801f015a13047e0878b0e6600d4073d28501cb151404c40cfa4920164068403d807a025600081fc807b02b402a8035007a02468768098807b160c1238055003602b4304850721060d7c01e921e807f1edc04c403d80aa1c7c072803f000e468c06e803d1d324634054403d8e3e1bbc072803f000e091c01e8fe502e606447ff8faf0bde1e04068403f882200fa040cea70c66037425e84c1019d01d608388a8807f00fc87f858304fe0244454810701fe039c04a828f010200ac12385830a0e0264081837b0aee164c1eb83e10b7e17543ae875b08de48447258e1f00c100fe048803f0b0616e404282471f96420c1be8109250e3cfc049856f21d614d403a403f83de0204015850701321edc01f41098b060214083d1ff20c103fe08880d081ef02ec03784c51d4e4b6407b859303b6007a03dce4b0e5201ea07dc4ef0a2a42ac39a835f1c96401c69b40c181fe023a051c0d1059e035204acf0f0ce1017e15982fc807f015401bc2d1009d0006000801f011241a42a785848003000404a8001054216241fc85cf0a9e00ac2c985490132001c01f80a31cfa02b2000c001244a0fdc1ff90690195009e0158d8700be3bb2000c5570a9243342a482a10a9e00ac2c98589013246ac3a187a70f1a00dc2968105004e00040608007221a42a403740018a9e00ac1508589250e08f46c382d1000100fe066854f00560a842c4803f0141028e01384070a9e00ac15085890a92026411c8063007f13048894027804e028c910851d0026)) (q (ReplayFast.packedGroup 5 0x4e015801f0016000403e804f01c6001c0f7803f03de025401584ef001600b430485170e6a392c31984bd2599004600580b920860392003c001005200cc2aa800b001a00a400880b70bde01d401780010066004c87585eb0be201a400c80070c5e359413d80930596032c2ec8114800f002c000800d005217ac2f780b700ea00bc01985f100d200640098007004e032a009c02b003e17bc2f585f100020a3c83080690032009c05e80130b2e16fc168875d004607cc05c402781a617642aa4019a34a472c6c74011805217bc00c906123fe004200cc019005217c4006800b005e009c05b80070196029c087803504f1001e45480012056007c2f785eb0be20b1c08b800706be472c25e900500e60262013c62f00760b14458401180320004014800d005e00cc05b801f056617ac2f8800b20c2043c008862f017a22c4009823d0b2e009a008c0d30022155201ac2cb022d00ce2f782b105664b8a014c001001a002c009800d006600d400f800b0052151401582d10172365c37b825f0c1200b2014c01f0b2e002c04c8605005200dc015858d213a16fc1f3828f04f608f493082d10e8e1e3493e863301b602ca01bc10b013100d60008247009a1e0c14f80570aa900ce006802f801600da014c75b1c961ffa011c02505fe02ca00bc02101e50056000800e80270b44058400980260054004800e802b002400980eb01e500460348266801311f4004400f801e03ca002c00b001e00142bf8250800b003c6bc800300ba005c00181250006001416780d0800b003c00880051a920054203800300461d743ad871f1c960b3c02a80ad214e18245e180808047109c00140178a9e003a008c00b04a1003e00182cf00b60044005800f096e0ea2008c05b001e00ac001803901ba03c40548e730e1e1cec8478034801f002c12881cd001e00bc07d8011047e06c489b8d56801f002c12880230066185428381cd1d32003c0f2805b0906089c00b802900d60c8429c857b00ca127c09080c5013e02d40a78040801f002c12880230066000c02d85071b56164c07c802b059e028c02a81fd0982003a019c6150a0e15f403688cf117a16a400281e5021a019406391c28047073400180990aaa38ac011800b045603e41068dc309063774270926b1bb5008e167810480430b3c001c023019a002c011854f0056000c0478021080e014c02282390085008e019800b0046012c07440338016008c019804b01a900ce005807f004200cc015854f0116011c26084e301c9011e005854f0116000c05240338016008403f84c10006023c203805305fe3a7c0228033011615240218239013100ce001800b0149) (q (ReplayFast.packedGroup 4 0x164009800d000a001c00480fd001e000400a81db0b26000c1688031009e02cc1f581028003004400980010016005c322912f0029002e00980070012004401e800a802f00440098001002e1ff42d840178022004c00383170a0a00542808b6b13a2005c2448650802f004c0088007002a071c0618265062e005c21b835d02a6056416e40178026001c0088501062e14145b589d11ed90056009800b8002003400182d10015004e00280f2802300542aa4007800a03cc006802100220b440168013009e02bc00385450121001e003801700220b4400585830042013c123801b005a18240098025015e0244283908306be00748bd8112800f005c00882d10016160c010804f048e006c07180071152130414786388027005c01082d1005a038c008800b009e004c14f80b9219e0242009c0170022002c2c18021009e091c00d802d0c1222a40f784fa8023000c007c0010a9e003a001c1fd05a20b3c00180b08017002c000807d009e007c016801100623a9c3c487370426004c01591610046492400c80b300b20092011c00b01c6001c0f7907280273a9c3c5873301ce02e2008c00b009e00b4304800100fa007c00986350f161ccc0084019912e1304203855d0031004e00f800b00120094016804f005613bc00984c1080e00667e091fd019d) (ReplayFast.packedGroup 0 0x119000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30997 : (runProg 6 (evenMask 217) (s30997,get4 s30997 0) p30997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h76 h84 h90 h93 h95 h96 h100 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u96 (R u95 (R u93 Z1580 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1581 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1582 93) 95) 96)
  have u127 := (R u96 (R u95 (R u93 Z1583 93) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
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
  have good : Claims4 f s30997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4239,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z885,(R Z5166 u84 84),Z885,Z885⟩,⟨(R Z2080 u112 112),Z5824,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3021 57),(R Z7592 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4579,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),Z5287,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2276 100),Z6138,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3425⟩,⟨⟨(R u1 Z402 1),(R Z4918 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1730,(R (R Z5407 u90 90) u127 127),Z1730,Z1730⟩,⟨(R u121 Z2538 121),(R Z6542 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩,⟨⟨(R u93 Z644 93),Z5043,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1920,Z5728,Z1920,Z1920⟩,⟨(R u126 Z2806 126),(R Z6982 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4279 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5189 u84 84) u127 127),Z935,Z935⟩,⟨(R u121 Z2126 121),(R Z5856 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7691 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,Z4627,Z292,Z292⟩,⟨(R u96 Z1223 96),(R Z5309 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2336,Z6246,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u76 Z467 76),(R Z4941 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1763,(R Z5462 u91 91),Z1763,Z1763⟩,⟨Z2611,Z6654,Z2611,Z2611⟩,Z3737⟩,⟨⟨Z682,(R Z5062 u84 84),Z682,Z682⟩,⟨Z1957,Z5755,Z1957,Z1957⟩,⟨Z2836,Z7160,Z2836,Z2836⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4305 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5212 u91 91),Z1046,Z1046⟩,⟨Z2186,(R Z5872 u127 127),Z2186,Z2186⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R Z4689 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5365 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2404 48),Z6370,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3551⟩,⟨⟨(R u76 Z573 76),(R Z4962 u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u100 Z1849 100),(R (R Z5480 u91 91) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2693 116),Z6802,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3784⟩,⟨⟨(R u7 Z723 7),(R (R Z5084 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z5778 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7392,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4364 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1093 30),Z5268,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2234,Z6018,Z2234,Z2234⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z4719 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1663 1),(R Z5384 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2472 48),Z6446,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3641⟩,⟨⟨(R u76 Z590 76),Z5019,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1876,(R Z5504 u91 91),Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6858,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3829⟩,⟨⟨(R u65 Z845 65),(R Z5146 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),Z5802,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z7506,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5171 u84 84) u127 127),Z909,Z909⟩,⟨(R u57 Z2091 57),Z5828,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3031 57),Z7613,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4586 u127 127),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5291 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6178,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R Z4922 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1735 u36 36),(R (R Z5411 u90 90) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6558 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨Z654,Z5047,Z654,Z654⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨(R u126 Z2813 126),(R Z6995 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4290 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5193 u90 90) u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2145,Z5860,Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z7717,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z296,Z4639,Z296,Z296⟩,⟨Z1235,(R (R Z5316 u90 90) u91 91),Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z6302,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3512⟩,⟨⟨(R u76 Z479 76),(R Z4946 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1788 u36 36),(R Z5467 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2633,Z6678,Z2633,Z2633⟩,Z3756⟩,⟨⟨Z693,(R Z5067 u84 84),Z693,Z693⟩,⟨Z1965,Z5759,Z1965,Z1965⟩,⟨Z2852,(R Z7217 u28 28),Z2852,Z2852⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4309 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1067 93),(R Z5217 u91 91),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,Z3333⟩,⟨⟨(R u71 Z329 71),Z4695,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z5370 u90 90),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u48 Z2409 48),Z6386,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3569⟩,⟨⟨(R u76 Z577 76),Z5006,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5486 u91 91),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6815,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3801⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5093 u84 84) u91 91),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u7 Z1993 7),(R Z5782 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2916 116),Z7422,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4531,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1106,Z5273,Z1106,Z1106⟩,⟨Z2239,Z6042,Z2239,Z2239⟩,Z3382⟩,⟨⟨(R u71 Z364 71),(R Z4730 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1675 1),(R Z5388 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6470,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3647⟩,⟨⟨(R u76 Z594 76),Z5024,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1897,(R (R Z5508 u91 91) u127 127),Z1897,Z1897⟩,⟨Z2746,Z6878,Z2746,Z2746⟩,Z3837⟩,⟨⟨(R u65 Z853 65),(R Z5152 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u48 Z2038 48),(R Z5806 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2956 121),(R Z7528 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4251 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2102 57),Z5832,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7626,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,Z4602,Z270,Z270⟩,⟨Z1189,Z5301,Z1189,Z1189⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z436,Z4929,Z436,Z436⟩,⟨Z1746,(R Z5415 u90 90),Z1746,Z1746⟩,⟨Z2556,Z6610,Z2556,Z2556⟩,Z3713⟩,⟨⟨(R u30 Z660 30),Z5051,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨Z2821,Z7024,Z2821,Z2821⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4295 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5200 u90 90),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7743 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4646 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5321 u90 90) u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2382 126),Z6322,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨Z493,(R Z4950 u90 90),Z493,Z493⟩,⟨(R u100 Z1793 100),(R Z5471 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2640 116),Z6723,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3762⟩,⟨⟨(R Z702 u94 94),(R (R Z5072 u84 84) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1972,Z5764,Z1972,Z1972⟩,⟨(R (R Z2873 u87 87) u127 127),Z7224,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4334 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1078 30),(R (R Z5221 u91 91) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,Z3341⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5374 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2438,Z6406,Z2438,Z2438⟩,Z3575⟩,⟨⟨(R u76 Z582 76),Z5010,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5496 u91 91),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6829 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3808⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R (R Z5100 u84 84) u91 91),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u71 Z2007 71),Z5786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7475,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4546,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1114,Z5277,Z1114,Z1114⟩,⟨(R u48 Z2243 48),Z6074,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3388⟩,⟨⟨(R u71 Z368 71),(R (R Z4905 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1703 65),(R Z5393 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6502,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨(R u76 Z598 76),(R Z5028 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1902,Z5713,Z1902,Z1902⟩,⟨Z2761,Z6925,Z2761,Z2761⟩,Z3858⟩,⟨⟨Z866,(R (R Z5156 u84 84) u127 127),Z866,Z866⟩,⟨(R Z2053 u36 36),(R Z5810 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),Z7558,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4272 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5185 u84 84),Z922,Z922⟩,⟨(R u121 Z2119 121),(R Z5836 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7637,Z3071,Z3071⟩⟩,⟨⟨Z288,Z4610,Z288,Z288⟩,⟨Z1205,Z5305,Z1205,Z1205⟩,⟨(R (R Z2320 u46 46) u61 61),Z6218,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z459,Z4934,Z459,Z459⟩,⟨(R u100 Z1753 100),(R Z5455 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6634,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u30 Z669 30),(R Z5055 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5749 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2828,(R Z7085 u28 28),Z2828,Z2828⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4300 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5205 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2177,(R Z5868 u127 127),Z2177,Z2177⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7763 u28 28),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4679,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1305 30),(R (R Z5325 u90 90) u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2394 126),Z6350,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨(R Z514 u12 12),(R Z4957 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u100 Z1799 100),(R Z5476 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2646 116),Z6759,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3778⟩,⟨⟨(R u7 Z710 7),(R (R Z5079 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1976,Z5774,Z1976,Z1976⟩,⟨Z2878,(R Z7322 u28 28),Z2878,Z2878⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4355 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),Z5262,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u7 Z340 7),Z4711,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5379 u90 90),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6426,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3620⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5500 u91 91),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2731,(R Z6843 u28 28),Z2731,Z2731⟩,Z3824⟩,⟨⟨(R u1 Z823 1),(R Z5140 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),Z5791,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7494,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4556,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5282,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6114,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3413⟩,⟨⟨Z387,(R Z4912 u84 84),Z387,Z387⟩,⟨Z1717,(R Z5403 u90 90),Z1717,Z1717⟩,⟨(R u57 Z2522 57),Z6518,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3674⟩,⟨⟨(R Z623 u29 29),Z5033,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1909,Z5719,Z1909,Z1909⟩,⟨(R Z2770 u125 125),Z6956,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3862⟩,⟨⟨Z877,(R Z5161 u84 84),Z877,Z877⟩,⟨(R u100 Z2068 100),Z5814,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7584,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5168 u84 84),Z887,Z887⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7593 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5288,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6150,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3427⟩,⟨⟨Z410,(R Z4919 u84 84),Z410,Z410⟩,⟨Z1731,(R Z5408 u90 90),Z1731,Z1731⟩,⟨(R u121 Z2541 121),(R Z6546 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R Z647 u79 79),Z5044,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1921,Z5730,Z1921,Z1921⟩,⟨(R u126 Z2807 126),Z6986,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4283 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5190 u84 84),Z940,Z940⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3105 116),(R Z7692 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z293,Z4628,Z293,Z293⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2339,Z6270,Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u76 Z470 76),(R Z4942 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1765,(R (R Z5463 u91 91) u127 127),Z1765,Z1765⟩,⟨Z2613,Z6658,Z2613,Z2613⟩,Z3738⟩,⟨⟨Z683,(R Z5063 u84 84),Z683,Z683⟩,⟨Z1959,Z5756,Z1959,Z1959⟩,⟨Z2840,Z7167,Z2840,Z2840⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),(R Z5213 u91 91),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u71 Z319 71),(R Z4691 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5367 u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u48 Z2405 48),Z6374,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3563⟩,⟨⟨(R u76 Z574 76),(R Z4963 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5482 u91 91),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2694 116),(R Z6808 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3786⟩,⟨⟨Z758,(R (R Z5085 u84 84) u90 90),Z758,Z758⟩,⟨(R u7 Z1987 7),Z5779,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7398,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4365 u91 91) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u54 54),Z5269,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2236,Z6026,Z2236,Z2236⟩,Z3375⟩,⟨⟨(R u71 Z361 71),Z4722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1666 1),(R Z5385 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6450,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3642⟩,⟨⟨(R u76 Z591 76),(R Z5020 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1879,(R (R Z5505 u91 91) u127 127),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6866,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R Z5147 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),Z5803,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R Z7512 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z5829,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),Z7614,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,Z4590,Z267,Z267⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),Z6182,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446⟩,⟨⟨(R u65 Z424 65),Z4926,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1740 100),(R Z5412 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u30 Z655 30),Z5048,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u126 Z2815 126),(R Z6996 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4291 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5197 u90 90),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2151,(R Z5861 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z7719,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z297,Z4642,Z297,Z297⟩,⟨(R u57 Z1239 57),(R (R Z5317 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),Z6306,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩,⟨⟨(R u76 Z481 76),(R Z4947 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1789 u36 36),(R Z5468 u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2634 u52 52),Z6686,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3759⟩,⟨⟨Z696,(R Z5068 u84 84),Z696,Z696⟩,⟨Z1966,(R Z5760 u127 127),Z1966,Z1966⟩,⟨Z2854,Z7220,Z2854,Z2854⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4310 u90 90) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u87 87),(R Z5218 u91 91),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,Z3335⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4699,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u93 Z1490 93),(R Z5371 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u48 Z2411 48),Z6390,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3570⟩,⟨⟨(R u76 Z578 76),Z5007,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u100 Z1855 100),(R (R Z5487 u91 91) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6817,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3803⟩,⟨⟨(R u76 Z795 76),(R (R Z5096 u84 84) u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1995 7),Z5783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2917 116),Z7428,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4535,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1108,Z5274,Z1108,Z1108⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,Z3384⟩,⟨⟨(R u71 Z365 71),(R Z4731 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1689 65),(R (R Z5389 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6482,Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u76 Z595 76),Z5025,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1898,Z5708,Z1898,Z1898⟩,⟨Z2749,Z6880,Z2749,Z2749⟩,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z5153 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u48 Z2044 48),Z5807,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2957 121),Z7542,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4255 u90 90) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5182 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z5833,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7627,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z285,Z4603,Z285,Z285⟩,⟨Z1195,(R Z5302 u127 127),Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),Z6206,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R u100 Z1749 100),(R (R Z5416 u90 90) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6614,Z2560,Z2560⟩,Z3716⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R (R Z1945 u46 46) u54 54),Z5745,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z7031,Z2825,Z2825⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4296 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5202 u90 90),Z976,Z976⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5865 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4647 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5322 u90 90) u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),Z6330,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3528⟩,⟨⟨Z505,(R (R Z4951 u90 90) u127 127),Z505,Z505⟩,⟨(R u100 Z1794 100),(R (R Z5472 u91 91) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2643 116),Z6725,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3763⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1973,Z5765,Z1973,Z1973⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7254 u28 28),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4108⟩⟩,⟨⟨⟨Z87,(R Z4347 u91 91),Z87,Z87⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u7 Z337 7),(R Z4705 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6410 u28 28),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3579⟩,⟨⟨(R u76 Z583 76),(R Z5011 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5497 u91 91),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6835,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3809⟩,⟨⟨Z811,(R (R (R Z5101 u84 84) u91 91) u127 127),Z811,Z811⟩,⟨(R u71 Z2010 71),(R Z5787 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7476,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4553,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1115,Z5279,Z1115,Z1115⟩,⟨Z2245,Z6078,Z2245,Z2245⟩,Z3390⟩,⟨⟨(R u71 Z369 71),(R (R Z4906 u84 84) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1704 65),(R Z5394 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z6506,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3665⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1903,Z5714,Z1903,Z1903⟩,⟨(R Z2766 u125 125),Z6931,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3859⟩,⟨⟨Z868,(R Z5157 u84 84),Z868,Z868⟩,⟨(R u100 Z2057 100),Z5811,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7563,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4274 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R (R Z5186 u84 84) u127 127),Z924,Z924⟩,⟨(R u121 Z2121 121),(R Z5837 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7673,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z289,Z4614,Z289,Z289⟩,⟨(R Z1206 u32 32),(R Z5306 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2325,Z6222,Z2325,Z2325⟩,Z3495⟩,⟨⟨Z460,Z4935,Z460,Z460⟩,⟨(R u100 Z1754 100),(R Z5458 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3729⟩,⟨⟨(R Z674 u46 46),(R Z5056 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1951,Z5750,Z1951,Z1951⟩,⟨Z2829,(R Z7097 u28 28),Z2829,Z2829⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4301 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5206 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2180,Z5869,Z2180,Z2180⟩,⟨Z3317,Z7827,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z315 7),Z4683,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5326 u90 90) u91 91) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2396 u112 112),Z6354,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3546⟩,⟨⟨(R Z515 u12 12),(R Z4958 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1817,(R Z5477 u91 91),Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z6761,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),(R (R Z5080 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨Z2888,Z7329,Z2888,Z2888⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4360 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1087 30),Z5264,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,Z3357⟩,⟨⟨(R u7 Z341 7),Z4715,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5380 u90 90),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u48 Z2459 48),Z6430,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3632⟩,⟨⟨(R u76 Z587 76),Z5016,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5501 u91 91),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2735,(R Z6845 u28 28),Z2735,Z2735⟩,Z3826⟩,⟨⟨(R u1 Z827 1),(R Z5142 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),Z5793,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7496,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4567,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5283,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2270 100),Z6118,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1718,(R Z5404 u90 90),Z1718,Z1718⟩,⟨(R u57 Z2524 57),Z6522,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3675⟩,⟨⟨(R u93 Z631 93),Z5034,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1911,Z5720,Z1911,Z1911⟩,⟨(R Z2771 u125 125),(R Z6961 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3863⟩,⟨⟨Z879,(R Z5162 u84 84),Z879,Z879⟩,⟨(R u100 Z2069 100),(R Z5815 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,(R Z7589 u28 28),Z3018,Z3018⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4245,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,(R Z5169 u84 84),Z889,Z889⟩,⟨(R u57 Z2086 57),Z5826,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z7594 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4583,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5289,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2278 76),Z6158,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3441⟩,⟨⟨(R u65 Z415 65),(R (R Z4920 u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1732,(R Z5409 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2542 121),(R Z6550 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3694⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1922,(R Z5731 u127 127),Z1922,Z1922⟩,⟨(R u126 Z2809 126),Z6987,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4284 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5191 u84 84) u127 127),Z941,Z941⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u116 Z3106 116),(R Z7693 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z294,Z4631,Z294,Z294⟩,⟨(R u96 Z1228 96),(R Z5311 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2342 u125 125),Z6294,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3508⟩,⟨⟨Z473,(R Z4943 u90 90),Z473,Z473⟩,⟨Z1779,(R Z5464 u91 91),Z1779,Z1779⟩,⟨Z2629,Z6670,Z2629,Z2629⟩,Z3739⟩,⟨⟨Z685,(R Z5064 u84 84),Z685,Z685⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨Z2848,Z7202,Z2848,Z2848⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4307 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5214 u91 91),Z1056,Z1056⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,Z3326⟩,⟨⟨(R u71 Z322 71),(R Z4692 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5368 u90 90),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u48 Z2407 48),Z6378,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3564⟩,⟨⟨(R u76 Z575 76),(R Z4964 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u100 Z1851 100),(R Z5483 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6813,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3787⟩,⟨⟨(R u48 Z762 48),(R (R Z5086 u84 84) u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2910 116),(R Z7413 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4366 u91 91) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z2237,Z6034,Z2237,Z2237⟩,Z3376⟩,⟨⟨(R u71 Z362 71),Z4723,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1672 1),(R Z5386 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6462,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3644⟩,⟨⟨(R u76 Z592 76),Z5021,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1893,(R Z5506 u91 91),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6869,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2024,Z5804,Z2024,Z2024⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4249 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5179 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7619,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4598,Z268,Z268⟩,⟨(R u7 Z1148 7),Z5299,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6190,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3447⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 Z1741 100),(R Z5413 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨Z1928,(R Z5742 u127 127),Z1928,Z1928⟩,⟨(R u126 Z2816 126),(R Z6998 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4292 u90 90),Z35,Z35⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5198 u90 90),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7727,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z298,Z4643,Z298,Z298⟩,⟨(R u57 Z1250 57),(R (R Z5318 u90 90) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2347 u125 125),(R Z6310 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩,⟨⟨Z484,(R Z4948 u90 90),Z484,Z484⟩,⟨(R Z1790 u36 36),(R Z5469 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2635 u52 52),Z6690,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩,⟨⟨(R Z699 u94 94),(R Z5070 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1968,Z5762,Z1968,Z1968⟩,⟨Z2857,Z7222,Z2857,Z2857⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4311 u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5219 u91 91),Z1076,Z1076⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,Z3337⟩,⟨⟨Z334,Z4702,Z334,Z334⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5372 u90 90) u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2413,Z6398,Z2413,Z2413⟩,Z3572⟩,⟨⟨(R u76 Z579 76),Z5008,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5494 u91 91),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2703 116),(R Z6819 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3805⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R (R Z5097 u84 84) u91 91),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2923 116),(R Z7449 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4129 u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4537,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1109,Z5275,Z1109,Z1109⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u71 Z366 71),(R Z4732 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1692 65),(R Z5391 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6490,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u76 Z596 76),Z5026,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1899,Z5711,Z1899,Z1899⟩,⟨Z2755,Z6919,Z2755,Z2755⟩,Z3840⟩,⟨⟨Z859,(R Z5154 u84 84),Z859,Z859⟩,⟨(R u48 Z2045 48),Z5808,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2961 121),Z7543,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4269 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5183 u84 84),Z917,Z917⟩,⟨(R u121 Z2115 121),(R Z5834 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7629,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z286,Z4606,Z286,Z286⟩,⟨Z1201,Z5303,Z1201,Z1201⟩,⟨(R (R Z2318 u46 46) u61 61),Z6210,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z447,Z4932,Z447,Z447⟩,⟨(R u100 Z1750 100),(R (R Z5417 u90 90) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6618,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R u30 Z664 30),(R Z5053 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5746 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,Z7050,Z2826,Z2826⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4298 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5203 u90 90),Z982,Z982⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7754 u28 28),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4675,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1293 30),(R (R Z5323 u90 90) u91 91),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2391 126),Z6334,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3530⟩,⟨⟨Z509,(R Z4955 u91 91),Z509,Z509⟩,⟨(R u100 Z1796 100),(R Z5473 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2644 116),Z6726,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3775⟩,⟨⟨(R Z704 u94 94),(R (R Z5077 u84 84) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1974,Z5766,Z1974,Z1974⟩,⟨(R (R Z2876 u87 87) u127 127),Z7275,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4111⟩⟩,⟨⟨⟨Z88,(R Z4352 u91 91),Z88,Z88⟩,⟨(R u30 Z1081 30),Z5259,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2209,(R Z5990 u28 28),Z2209,Z2209⟩,Z3352⟩,⟨⟨(R u7 Z338 7),(R Z4706 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),(R Z5377 u90 90),(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6418,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3603⟩,⟨⟨(R u76 Z584 76),Z5012,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5498 u91 91) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6841 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3821⟩,⟨⟨(R u1 Z814 1),(R Z5138 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2012 71),(R Z5788 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4554,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1118,Z5280,Z1118,Z1118⟩,⟨(R u48 Z2248 48),Z6082,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3403⟩,⟨⟨(R u71 Z370 71),(R Z4910 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6510,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨(R Z620 u29 29),Z5031,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨(R Z2767 u125 125),Z6947,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3860⟩,⟨⟨Z873,(R Z5159 u84 84),Z873,Z873⟩,⟨Z2059,Z5812,Z2059,Z2059⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4275 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z5187 u84 84),Z926,Z926⟩,⟨(R u121 Z2123 121),Z5854,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7674,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,Z4616,Z290,Z290⟩,⟨(R Z1207 u32 32),Z5307,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,Z3498⟩,⟨⟨(R Z461 u12 12),(R Z4936 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1755,(R Z5460 u91 91),Z1755,Z1755⟩,⟨(R u116 Z2598 116),Z6642,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3733⟩,⟨⟨Z679,(R (R Z5057 u84 84) u90 90),Z679,Z679⟩,⟨Z1952,(R Z5752 u127 127),Z1952,Z1952⟩,⟨Z2830,(R Z7134 u28 28),Z2830,Z2830⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4303 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5207 u90 90) u127 127),Z1023,Z1023⟩,⟨Z2183,(R Z5870 u127 127),Z2183,Z2183⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z316 7),Z4686,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5363 u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u76 Z523 76),(R Z4960 u91 91),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u100 Z1845 100),(R Z5478 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2658,Z6780,Z2658,Z2658⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R (R Z5082 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1981 7),Z5776,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7337,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4117 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4362 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,Z3359⟩,⟨⟨(R u7 Z342 7),Z4716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5381 u90 90) u127 127),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u48 Z2461 48),Z6434,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3633⟩,⟨⟨(R u76 Z588 76),Z5017,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 Z1866 100),(R (R Z5502 u91 91) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2738,(R Z6847 u28 28),Z2738,Z2738⟩,Z3827⟩,⟨⟨(R u65 Z840 65),(R Z5144 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),Z5794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7497,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4571,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5284 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2271,Z6126,Z2271,Z2271⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R Z4915 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1720,(R Z5405 u90 90),Z1720,Z1720⟩,⟨(R u57 Z2525 57),Z6530,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3677⟩,⟨⟨Z632,(R Z5035 u127 127),Z632,Z632⟩,⟨Z1914,Z5723,Z1914,Z1914⟩,⟨(R u126 Z2800 126),Z6966,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3864⟩,⟨⟨Z882,(R Z5163 u84 84),Z882,Z882⟩,⟨Z2072,(R Z5816 u127 127),Z2072,Z2072⟩,⟨(R u57 Z3019 57),(R Z7590 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5170 u84 84),Z897,Z897⟩,⟨(R u57 Z2089 57),(R Z5827 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z7596 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6174,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R Z4921 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1734 u36 36),(R Z5410 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2544 121),(R Z6554 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨Z653,(R Z5046 u127 127),Z653,Z653⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R u126 Z2812 126),(R Z6993 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4289 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5192 u84 84) u127 127),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2140,(R Z5859 u127 127),Z2140,Z2140⟩,⟨(R u116 Z3117 116),(R Z7696 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z295,Z4635,Z295,Z295⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5312 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2344 u125 125),Z6298,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3509⟩,⟨⟨(R u76 Z477 76),(R Z4944 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1787 u36 36),(R Z5465 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6674,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z689,(R Z5065 u84 84),Z689,Z689⟩,⟨Z1963,Z5758,Z1963,Z1963⟩,⟨Z2849,Z7210,Z2849,Z2849⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),(R Z5216 u91 91),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,Z3327⟩,⟨⟨(R u71 Z326 71),Z4693,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R Z5369 u90 90),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u48 Z2408 48),Z6382,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3568⟩,⟨⟨(R u76 Z576 76),(R (R Z4965 u91 91) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5485 u91 91),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2697 116),Z6814,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3789⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2911 116),Z7419,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4367 u91 91) u127 127),Z141,Z141⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z2238,Z6038,Z2238,Z2238⟩,Z3380⟩,⟨⟨(R u71 Z363 71),(R Z4727 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1674 1),(R Z5387 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6466,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3645⟩,⟨⟨(R u76 Z593 76),Z5023,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1894,(R (R Z5507 u91 91) u127 127),Z1894,Z1894⟩,⟨(R Z2745 u61 61),Z6870,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3835⟩,⟨⟨(R u65 Z851 65),(R Z5151 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7527 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4250 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5180 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),(R Z5831 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7623,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,Z4601,Z269,Z269⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2295,(R Z6194 u28 28),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u65 Z431 65),Z4928,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,(R (R Z5414 u90 90) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6606,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨(R u30 Z658 30),(R Z5050 u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7023,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5199 u90 90),Z971,Z971⟩,⟨(R (R Z2159 u46 46) u58 58),Z5863,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7742 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1251 57),(R (R Z5319 u90 90) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2380 126),Z6318,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R Z491 u90 90),(R Z4949 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1792 100),(R Z5470 u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2638 u52 52),Z6698,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3761⟩,⟨⟨(R Z701 u94 94),(R Z5071 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1971,Z5763,Z1971,Z1971⟩,⟨Z2863,Z7223,Z2863,Z2863⟩,Z4105⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4312 u90 90) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5220 u91 91),Z1077,Z1077⟩,⟨Z2200,Z5978,Z2200,Z2200⟩,Z3339⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2427,Z6402,Z2427,Z2427⟩,Z3574⟩,⟨⟨(R u76 Z580 76),Z5009,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u100 Z1857 100),(R Z5495 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6823,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3806⟩,⟨⟨(R u96 Z798 96),(R (R Z5099 u84 84) u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u7 Z1997 7),(R Z5785 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u128 128),(R Z7450 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4539,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1112,(R Z5276 u127 127),Z1112,Z1112⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u71 Z367 71),(R Z4904 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z6494 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u76 Z597 76),Z5027,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1900,Z5712,Z1900,Z1900⟩,⟨Z2758,Z6920,Z2758,Z2758⟩,Z3854⟩,⟨⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨(R u48 Z2050 48),Z5809,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2962 121),Z7557,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4271 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z5184 u84 84),Z919,Z919⟩,⟨(R u121 Z2117 121),Z5835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7633 u28 28),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z287,Z4607,Z287,Z287⟩,⟨(R Z1203 u32 32),Z5304,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6214,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z450,Z4933,Z450,Z450⟩,⟨(R u100 Z1752 100),(R Z5454 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6626,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R u30 Z666 30),Z5054,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5748,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,Z7082,Z2827,Z2827⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4299 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5204 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2175,(R Z5867 u127 127),Z2175,Z2175⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7759 u28 28),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4677,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1294 30),(R (R Z5324 u90 90) u91 91),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2393 126),Z6338,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨Z512,(R Z4956 u91 91),Z512,Z512⟩,⟨(R u100 Z1797 100),(R Z5475 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2645 116),Z6744,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3776⟩,⟨⟨(R u7 Z707 7),(R (R Z5078 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1975,(R Z5767 u127 127),Z1975,Z1975⟩,⟨(R (R Z2877 u87 87) u127 127),Z7287,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4353 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5260,Z1082,Z1082⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,Z3353⟩,⟨⟨(R u7 Z339 7),(R Z4707 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5378 u90 90),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6422,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3613⟩,⟨⟨(R u76 Z585 76),Z5013,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u100 Z1862 100),(R Z5499 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2719,(R Z6842 u28 28),Z2719,Z2719⟩,Z3823⟩,⟨⟨(R u1 Z817 1),(R Z5139 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2013 71),Z5790,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7493,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4173 u84 84)⟩⟩,⟨⟨⟨Z194,Z4555,Z194,Z194⟩,⟨Z1121,Z5281,Z1121,Z1121⟩,⟨(R u48 Z2254 48),Z6098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3412⟩,⟨⟨Z386,(R Z4911 u84 84),Z386,Z386⟩,⟨Z1712,(R (R Z5396 u90 90) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6514,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3672⟩,⟨⟨Z621,Z5032,Z621,Z621⟩,⟨Z1908,(R Z5716 u127 127),Z1908,Z1908⟩,⟨(R Z2769 u125 125),Z6953,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3861⟩,⟨⟨Z875,(R Z5160 u84 84),Z875,Z875⟩,⟨(R u100 Z2062 100),(R Z5813 u127 127),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4278 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5188 u84 84),Z932,Z932⟩,⟨(R u121 Z2125 121),Z5855,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7675,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R Z4618 u127 127),Z291,Z291⟩,⟨(R u96 Z1222 96),Z5308,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,Z3501⟩,⟨⟨(R Z462 u12 12),(R (R Z4937 u90 90) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1758,(R Z5461 u91 91),Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6650,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3735⟩,⟨⟨Z680,(R (R Z5058 u84 84) u91 91),Z680,Z680⟩,⟨Z1955,Z5753,Z1955,Z1955⟩,⟨Z2833,Z7155,Z2833,Z2833⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4304 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u29 29),(R Z5211 u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2185,(R Z5871 u127 127),Z2185,Z2185⟩,⟨Z3319,Z7837,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5364 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u48 Z2402 48),(R Z6362 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3550⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4961 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5479 u91 91),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩,Z3783⟩,⟨⟨(R u7 Z720 7),(R (R Z5083 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7338,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4363 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5267 u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R Z4717 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1659,(R Z5382 u90 90),Z1659,Z1659⟩,⟨(R u48 Z2463 48),Z6438,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3635⟩,⟨⟨(R u76 Z589 76),Z5018,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1871,(R Z5503 u91 91),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6857,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3828⟩,⟨⟨(R u65 Z843 65),(R Z5145 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R Z5795 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z7498,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4185 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4575,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),Z5286,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2272 76),(R Z6130 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R Z4917 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R u93 Z635 93),Z5042,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1919,Z5727,Z1919,Z1919⟩,⟨(R u126 Z2803 126),Z6976,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩,⟨⟨Z884,(R (R Z5164 u84 84) u127 127),Z884,Z884⟩,⟨(R u100 Z2075 100),Z5823,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3020 57),(R Z7591 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30997 ok30997)
