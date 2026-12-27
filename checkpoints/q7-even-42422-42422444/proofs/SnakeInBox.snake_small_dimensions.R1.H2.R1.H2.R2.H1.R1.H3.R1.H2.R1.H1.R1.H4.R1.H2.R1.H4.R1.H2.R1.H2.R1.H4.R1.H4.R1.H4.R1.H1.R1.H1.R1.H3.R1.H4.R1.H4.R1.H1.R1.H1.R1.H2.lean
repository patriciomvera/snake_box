import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s39570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 8781532965983954173972) (lf 90117)) (node (lf 3422871587) (lf 1026919680415924276) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276715) (lf 900819985864507420) (lf 105015911276715) (lf 105015911276715)) (node (lf 745501) (lf 8486511200076538052698) (lf 745501) (lf 745501))) (node (node (lf 13490069641) (lf 3227975) (lf 6272640667264605274138) (lf 13490069641)) (node (lf 11879620745) (lf 1080969473014235200) (lf 11879620745) (lf 11879620745)) (node (lf 13356277955) (lf 7084360466799689891884) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 6125012661583527231496) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812127763) (lf 3375481) (lf 1044943976207532068) (lf 1812127763)) (node (lf 3288719399) (lf 1080992560946429963) (lf 3288719399) (lf 3288719399)) (node (lf 128106595147913) (lf 9150548929844295155764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1044943974328483848) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868947) (lf 109960491499548) (lf 108863999901766) (lf 120409073868947)) (node (lf 103916265447603) (lf 1035933477612863552) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470404365078690807826) (lf 8265123232001670463546) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023639) (lf 127555697999884) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204359) (lf 3162407) (lf 693636811892932630) (lf 1204359)) (node (lf 55528894275589) (lf 1008906378532012039) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356211759) (lf 1053944574500093980) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 9150612004428334268512) (lf 14967070935) (lf 14967070935))) (node (node (lf 11611021453) (lf 3178841) (lf 8191210137324945391642) (lf 11611021453)) (node (lf 58827831877675) (lf 1008923970718318603) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495683) (lf 8043645201829859950636) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394278) (lf 8191075019440519381000) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10268876947) (lf 136348502523915) (lf 855775194571587622) (lf 10268876947)) (node (lf 12819226791) (lf 125354526933020) (lf 12819226791) (lf 12819226791)) (node (lf 129207314768067) (lf 9150666023434607001652) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194287) (lf 7305577262904345001996) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302559) (lf 131950724382748) (lf 8191246189211708604484) (lf 1302559)) (node (lf 65424633159703) (lf 1080981568514555990) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8043681241621995257920) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 675621313871790100) (lf 1941693) (lf 1941693)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 7305703369191469744150) (lf 2483134469)) (node (lf 125906229502117) (lf 963872580610506763) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325111) (lf 1035937872303685660) (lf 12819325111) (lf 12819325111)) (node (lf 6778806339) (lf 828739306377019400) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695889) (lf 3375461) (lf 765699903489130528) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1035947767908483083) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47833655337027) (lf 8412724198492798189612) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712081641) (lf 1044926382142177288) (lf 16712081641) (lf 16712081641))) (node (node (lf 118209782161559) (lf 117657945825366) (lf 882806693443436586) (lf 118209782161559)) (node (lf 132504104607919) (lf 1116987275789402156) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731143) (lf 8855401025763917086774) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 7305604284502109274124) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12819095707) (lf 963864887586111532) (lf 127558247759960) (lf 12819095707)) (node (lf 9076653869361651925158) (lf 1053968766843306086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8634112159970596012096) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3506491) (lf 999881586957287446) (lf 73735)) (node (lf 12282355879) (lf 1080966172666970123) (lf 12282355879) (lf 12282355879)) (node (lf 106115557171377) (lf 1117012562409111580) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848542276) (lf 666607517547266056) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 3288473609) (lf 3285391) (lf 7305658340891777351716) (lf 3288473609)) (node (lf 97318390292621) (lf 1117015861950873696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 9150422829054728552500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 129207851638955) (lf 891813890416492552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 101715094446217) (lf 94567060045852) (lf 7305793455477668479024) (lf 101715094446217)) (node (lf 12550840499) (lf 1008906382290452534) (lf 12550840499) (lf 12550840499)) (node (lf 16175079631) (lf 9150611981338590085174) (lf 16175079631) (lf 16175079631)) (node (lf 1859795) (lf 8781388846397831544844) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954585) (lf 819754097288069172) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711622837) (lf 1080958476085461020) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7231889370199221420052) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 1044943975133790228) (lf 155659)) (node (lf 15235063971) (lf 1080962875676033076) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844155546) (lf 1026920777309929500) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 8486529214475047567450) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 106507) (lf 3408201) (lf 6494019610548032061466) (lf 106507)) (node (lf 15637717129) (lf 963880280748900424) (lf 15637717129) (lf 15637717129)) (node (lf 13624729795) (lf 8486313016404165951532) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7231817306008113594376) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3473785) (lf 7453250308979743342630) (lf 12013707411)) (node (lf 4228243499) (lf 1117021359777448042) (lf 4228243499) (lf 4228243499)) (node (lf 15638012041) (lf 8634058110177997701172) (lf 15638012041) (lf 15638012041)) (node (lf 62129856897071) (lf 127552476348424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981886983751221386) (lf 119852807454731) (lf 122058139484248) (lf 981886983751221386)) (node (lf 103916265447589) (lf 963880281621315656) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 8855419042361449857082) (lf 1728659) (lf 1728659)) (node (lf 16577650871) (lf 7453376395475658784780) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3309863) (lf 7305631311597431685142) (lf 1335435)) (node (lf 11611185315) (lf 1026920777309929483) (lf 11611185315) (lf 11611185315)) (node (lf 11732417495893935505438) (lf 963875879145439260) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967038111) (lf 9150666047623862812768) (lf 14967038111) (lf 14967038111))) (node (node (lf 253969) (lf 3440987) (lf 1044943975536443418) (lf 253969)) (node (lf 90068884478223274941366282) (lf 1026938372113596502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369543875) (lf 8043744281021662281772) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147957909) (lf 94568200896523) (lf 891803991590617126) (lf 12147957909)) (node (lf 1450033) (lf 136349643374620) (lf 1450033) (lf 1450033)) (node (lf 1663117) (lf 8633913996089433210934) (lf 1663117) (lf 1663117)) (node (lf 16040943823) (lf 1044916486805815308) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375612447) (lf 136348770959388) (lf 999906875724726340) (lf 6375612447)) (node (lf 105015777091763) (lf 1035947771264024666) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 9150548936441364922432) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577716415) (lf 6125012668180596998164) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 909828289865531414) (lf 9463472261)) (node (lf 1368103) (lf 1008908577555300359) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 981902372551442460) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 630578720528236552) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302663) (lf 3506533) (lf 8191147090228696973344) (lf 1302663)) (node (lf 8633913991695749628042) (lf 1080983766665396314) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 56630687948871) (lf 8486529189186280128556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 7305676339897124077576) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 119856969113690) (lf 127555698245674) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 900818891721736244) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827023) (lf 8486484158687564480566) (lf 1827023) (lf 1827023)) (node (lf 16175145137) (lf 6272613637970259607564) (lf 16175145137) (lf 16175145137))) (node (node (lf 14966841503) (lf 1008900880973791243) (lf 14966841503) (lf 14966841503)) (node (lf 9076653868811560468630) (lf 1117024659184746608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 8634040106774604464200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 3350935) (lf 6125039693076896153626) (lf 1122439)) (node (lf 8486322024707295297670) (lf 900825487650652224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 1080987063388209180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848296484) (lf 5903633718300100444168) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11879456909) (lf 3408241) (lf 765702102512386084) (lf 11879456909)) (node (lf 103915728511141) (lf 1035953267949748324) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 127555697967112) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 828746454143238280) (lf 98959536390155) (lf 8191246178216592326704) (lf 828746454143238280)) (node (lf 12282388643) (lf 1080963976328511542) (lf 12282388643) (lf 12282388643)) (node (lf 1974497) (lf 9150639002936354357302) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 123708011454617) (lf 864790093561856052) (lf 123708011454617) (lf 123708011454617)) (node (lf 16711622809) (lf 864790088797028380) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 8412724221582542372950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7305703368091958116372) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 999880487445659668) (lf 548883)) (node (lf 12013887651) (lf 837769595309211702) (lf 12013887651) (lf 12013887651)) (node (lf 12685107381) (lf 1116992771199516700) (lf 12685107381) (lf 12685107381)) (node (lf 12913148743045081579550) (lf 8634112174264247173210) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155211) (lf 3162443) (lf 1044928582373425178) (lf 1155211)) (node (lf 15637880969) (lf 1026930675263766600) (lf 15637880969) (lf 15637880969)) (node (lf 15235375299) (lf 8043600165833586163756) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1044919785072312328) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3219847) (lf 855785095410728998) (lf 14161207443)) (node (lf 7449600047) (lf 98966247473180) (lf 7449600047) (lf 7449600047)) (node (lf 12175328513094792527882) (lf 8486511179185817124916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503521126143666798638) (lf 5903624713299868942348) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214830107) (lf 125351036682251) (lf 130857454469230) (lf 2214830107)) (node (lf 846777897163571364) (lf 1035937875659374664) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569923) (lf 8634085135074296856634) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 909804096448970764) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1597603) (lf 3244331) (lf 7305649325995941199894) (lf 1597603)) (node (lf 125906229436579) (lf 1053942375476805643) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 1035933474257109020) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 9150666050922397696102) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647179) (lf 3162463) (lf 7453223284083444187168) (lf 647179)) (node (lf 129204361732267) (lf 1053959969877868630) (lf 129204361732267) (lf 129204361732267)) (node (lf 15369576645) (lf 8855401020266358947884) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803303) (lf 738665111585325064) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 47832447049751) (lf 100065759780918) (lf 999890383050309670) (lf 47832447049751)) (node (lf 62125695672337) (lf 900814493675225132) (lf 62125695672337) (lf 62125695672337)) (node (lf 1613965) (lf 8633941017687197483062) (lf 1613965) (lf 1613965)) (node (lf 8855513644349823500462) (lf 7305586270103599759372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228112407) (lf 819749693805658123) (lf 1044946177512521798) (lf 4228112407)) (node (lf 105015777091735) (lf 1026943870544150624) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 8634058116775067467840) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510599358) (lf 7305604288900155785236) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 855766398478565398) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1026922976333217803) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223028272) (lf 1053959967663112220) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 5903624711100845686792) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 3424615) (lf 7305766425083811184672) (lf 1695903)) (node (lf 24741897609229) (lf 1026943869403299936) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768226848774) (lf 7896026217641687826484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545428901930) (lf 7010555456314998652936) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 88520954929301) (lf 125354526933003) (lf 1044943976610185258) (lf 88520954929301)) (node (lf 132504104607889) (lf 1026919681288339508) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714443) (lf 8412724203990356328502) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7453205258689818394636) (lf 974899) (lf 974899))) (node (node (lf 53330676293661) (lf 1053936879865249836) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526455) (lf 864785690750451740) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 8855419050058031251528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3473729) (lf 7010483408616565243930) (lf 1122313)) (node (lf 15637733541) (lf 981890277923356683) (lf 15637733541) (lf 15637733541)) (node (lf 869298094524989600) (lf 1080989262411497500) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1062977070778040484) (lf 7231799291609604079624) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1187977) (lf 3539313) (lf 1044931881579446308) (lf 1187977)) (node (lf 6936768500368374268044) (lf 1080989264223535204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1477229061188665412) (lf 8855301945472603127860) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1941739) (lf 855758701897170952) (lf 1941739) (lf 1941739))) (node (node (lf 50031738724379) (lf 100059182235659) (lf 127555160703024) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 1026922979823222842) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101141137) (lf 9150449853951027707962) (lf 15101141137) (lf 15101141137)) (node (lf 7986798679) (lf 7453250294686092181516) (lf 7986798679) (lf 7986798679))) (node (node (lf 1008911880453079192) (lf 981883680853491719) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1414164371814629418) (lf 1008905279020367900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 8486529212276024311894) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 8781442893991406600212) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 828747003898052630) (lf 1138821)) (node (lf 29140078338083) (lf 963870384875814966) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685058221) (lf 981886979388424220) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 9150666044325327929434) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3342667) (lf 1044931880908357658) (lf 1155085)) (node (lf 1044936279761125512) (lf 1117002667811340360) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55530236715013) (lf 8043618180232095678508) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805726941351) (lf 7231844327605877866504) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 94567060045835) (lf 101166210547750) (lf 1220629)) (node (lf 16040468655) (lf 109961363914780) (lf 16040468655) (lf 16040468655)) (node (lf 15772278987) (lf 8486529193584326639668) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 6493920523659648335884) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143888187405) (lf 126453166161948) (lf 1044943977952362558) (lf 18143888187405)) (node (lf 846777897163456660) (lf 981902376712224854) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1720468) (lf 8855464078357723643962) (lf 1720468) (lf 1720468)) (node (lf 136905708339384) (lf 6124994653782087483412) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 12148056197) (lf 1080963975456096310) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 963880277192015900) (lf 12953575599) (lf 12953575599)) (node (lf 15101313184) (lf 5903588682303826657288) (lf 15101313184) (lf 15101313184))) (node (node (lf 1187979) (lf 3342687) (lf 7305658338692754096160) (lf 1187979)) (node (lf 102816082649251) (lf 1008926169741606923) (lf 102816082649251) (lf 102816082649251)) (node (lf 1613957) (lf 8486484153190006341676) (lf 1613957) (lf 1613957)) (node (lf 15638257865) (lf 828753600028393480) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546408279781031942) (lf 102264783069242) (lf 7305703380186586021930) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 1026915283241828396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 8043744286519220420662) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 6272586616372495335436) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805829783) (lf 900814492534374444) (lf 1044957172628963398) (lf 10805829783)) (node (lf 105015642841239) (lf 1117015863091724384) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 8486511185782886891584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 6125039689778361270292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 882787996242837526) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1053944576446644282) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691421873) (lf 1026940568519524380) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 828743704423596040) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 3441003) (lf 891800693055733792) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1035951066443415563) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 127008023060679) (lf 9150404814656219037748) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407546245291) (lf 792708307113869320) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 101715631349911) (lf 128653062135914) (lf 891813893100847152) (lf 101715631349911)) (node (lf 3959857203) (lf 1116991673835913268) (lf 3959857203) (lf 3959857203)) (node (lf 1695945) (lf 9150593966940080570422) (lf 1695945) (lf 1695945)) (node (lf 1666396739890462770) (lf 7010501415318493364236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87046201075363972919820304) (lf 1080958477897957420) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614297241) (lf 1008900880973791260) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882121) (lf 8855446071655795523656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 747678907909849108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989885118226438) (lf 3227973) (lf 6493992588950267789338) (lf 1188989885118226438)) (node (lf 12416508041) (lf 1026926277217255488) (lf 12416508041) (lf 12416508041)) (node (lf 5570601027) (lf 1080992560946429980) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1204243) (lf 3473779) (lf 7305766427282834440228) (lf 1204243)) (node (lf 8707709974640019669132) (lf 1053968763756265483) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 8043744285419708792884) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177901) (lf 8191237149027105013768) (lf 16175177901) (lf 16175177901))) (node (node (lf 85232590831888008332066826) (lf 102258473926667) (lf 127556101013566) (lf 85232590831888008332066826)) (node (lf 169328347856932) (lf 963875883574804544) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 792710506137124876) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 1008905281637974068) (lf 1335331) (lf 1335331)) (node (lf 11584834533905444192282) (lf 1080962874132037660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060489179290) (lf 9150621006130030886998) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 1071957876316946452) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 7453376399873705295892) (lf 155653)) (node (lf 11208532131) (lf 1035926879402246196) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 963870381587218460) (lf 105015911211163) (lf 105015911211163)) (node (lf 794653) (lf 8634085152666482901082) (lf 794653) (lf 794653))) (node (node (lf 13490135177) (lf 3260743) (lf 828753601236353050) (lf 13490135177)) (node (lf 15637815461) (lf 1116998268757737479) (lf 15637815461) (lf 15637815461)) (node (lf 13624713411) (lf 8043591158634331406380) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 6272586614173472079880) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5570256915) (lf 3408249) (lf 999889283538681892) (lf 5570256915)) (node (lf 4228259887) (lf 1080992562758418538) (lf 4228259887) (lf 4228259887)) (node (lf 15638012101) (lf 8265123228703135580212) (lf 15638012101) (lf 15638012101)) (node (lf 62129856929895) (lf 909801897425715208) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 837756402512576650) (lf 117656804573212) (lf 999907981276201030) (lf 837756402512576650)) (node (lf 101716973740197) (lf 1053947876122378304) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761491) (lf 8412697184591615311930) (lf 1761491) (lf 1761491)) (node (lf 2023607) (lf 7305766414088694906892) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335431) (lf 3211559) (lf 8191048005539336503318) (lf 1335431)) (node (lf 10773132750418740527108) (lf 1008906381149601846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356211743) (lf 1080966172666970140) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 9150621011627589025888) (lf 14967070927) (lf 14967070927))) (node (node (lf 11610988677) (lf 3227993) (lf 882790195266093082) (lf 11610988677)) (node (lf 58827831894059) (lf 1008923973604081750) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490495683) (lf 8633941012189639344172) (lf 13490495683) (lf 13490495683)) (node (lf 8781695141208057757862) (lf 1044923083607244808) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147925139) (lf 10201653276) (lf 7305793449980110340134) (lf 12147925139)) (node (lf 16040452263) (lf 126454038577180) (lf 16040452263) (lf 16040452263)) (node (lf 8634058124478159274122) (lf 8043618185729653817398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 7453151215494289850380) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214846491) (lf 136347495137287) (lf 1044943978355015748) (lf 2214846491)) (node (lf 11437512784544503578662) (lf 1117010365533585494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106587207) (lf 8265042170506912530496) (lf 48934106587207) (lf 48934106587207)) (node (lf 1933500) (lf 8191029990041315360788) (lf 1933500) (lf 1933500)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 792716003695263766) (lf 2483200005)) (node (lf 125905692565637) (lf 981886979388424199) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325103) (lf 1053952271081603100) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 7231754255613330292744) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302667) (lf 3391845) (lf 8191120068630932701216) (lf 1302667)) (node (lf 8633859947400709554314) (lf 1035947770391609434) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 8486511174787770613804) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145161) (lf 6494019600652427411464) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782145171) (lf 117657945858134) (lf 891813892698193962) (lf 118209782145171)) (node (lf 12953460909) (lf 819754098428919860) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 9150548930943806783542) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 7453178237092054122508) (lf 16175194289) (lf 16175194289))) (node (node (lf 14966579355) (lf 981879282806915083) (lf 130857453863000) (lf 14966579355)) (node (lf 9076653869361651925142) (lf 1080990364607578214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 9150620994035402981440) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7453205263087864905748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3244351) (lf 127553415872534) (lf 188423)) (node (lf 15503646887) (lf 1080966174479351866) (lf 15503646887) (lf 15503646887)) (node (lf 106115557171361) (lf 1026943867054456860) (lf 106115557171361) (lf 106115557171361)) (node (lf 195719848542244) (lf 8191020976244990836744) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288604689) (lf 3309935) (lf 747687704002871332) (lf 3288604689)) (node (lf 103915460059301) (lf 1117015860944044043) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489772093574) (lf 7379562419573154644020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986469458690250) (lf 909828288926007304) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6789122479188201341064) (lf 94560953008139) (lf 882802289893998640) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 1026920780799967286) (lf 12148170915) (lf 12148170915)) (node (lf 1843401) (lf 8634112154473037873206) (lf 1843401) (lf 1843401)) (node (lf 1859763) (lf 6272640659568023879692) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454623) (lf 819754091852234763) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526425) (lf 1116987273641295900) (lf 12953526425) (lf 12953526425)) (node (lf 6376087627) (lf 8634058128869695373398) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 8781541973183208931348) (lf 286731)) (node (lf 11476983971) (lf 1080962874132037643) (lf 11476983971) (lf 11476983971)) (node (lf 846779546229620890) (lf 1035927976698888220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105784551419033653416149022) (lf 8634103167064992415834) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 221195) (lf 3424585) (lf 828755800259641370) (lf 221195)) (node (lf 12416589961) (lf 981894679258415176) (lf 12416589961) (lf 12416589961)) (node (lf 14161600707) (lf 9150395803058917769260) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7305604282303086018568) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3506553) (lf 828759099599880230) (lf 14161191059)) (node (lf 7449468971) (lf 1117024658043895920) (lf 7449468971) (lf 7449468971)) (node (lf 1044945627757707400) (lf 8855419039062914973748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076833871) (lf 1071931485487562760) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 8043618172539877081226) (lf 119856096296988) (lf 15570763864) (lf 8043618172539877081226)) (node (lf 103916265447573) (lf 981894680130830408) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 9150566947541339553850) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 891789697939456012) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3326247) (lf 720658409657204758) (lf 1597579)) (node (lf 12148056227) (lf 1026920779927552054) (lf 12148056227) (lf 12148056227)) (node (lf 11732417495893667069982) (lf 981890277923356700) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265145767599913156766) (lf 9150621013826612281444) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 647185) (lf 3473755) (lf 127553684307994) (lf 647185)) (node (lf 90068884532267570048622602) (lf 1035945571099918422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15369543875) (lf 8265105209906579554348) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 7231862342004387381256) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12147925125) (lf 94568201674796) (lf 1044943976341749798) (lf 12147925125)) (node (lf 62126769446959) (lf 810742501127651372) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906463941) (lf 9150422830154240180278) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 8781316788803793485836) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080595991) (lf 810742499986800684) (lf 127556502880324) (lf 2080595991)) (node (lf 101717107957927) (lf 1053962169773539418) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 8265123235300205346880) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040845503) (lf 6272586620770541846548) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 101165136805910) (lf 10000343173)) (node (lf 30239724199971) (lf 1008908580172857402) (lf 30239724199971) (lf 30239724199971)) (node (lf 7084410014100092207262) (lf 1008923970718318620) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 1044912088490803208) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433735) (lf 3539301) (lf 891813892027105312) (lf 1433735)) (node (lf 1417261) (lf 1117012563415990362) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 8855464070661142249516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 765686709349597192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7896026202252887867526) (lf 123155503964256) (lf 7305793452179133595690) (lf 7896026202252887867526)) (node (lf 12953460881) (lf 963869286505037876) (lf 12953460881) (lf 12953460881)) (node (lf 1958095) (lf 8634058111277509328950) (lf 1958095) (lf 1958095)) (node (lf 1085498367919587504) (lf 828750301761896460) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1318945) (lf 1008900883859898412) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 810742494416699420) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 8265123239698251857992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3375425) (lf 6272613645666841002010) (lf 1237127)) (node (lf 11879637157) (lf 963875882433953856) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118368) (lf 1117015860944044060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474425541) (lf 6051207670890045292552) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187981) (lf 3441009) (lf 1044928583044513828) (lf 1187981)) (node (lf 97318390243469) (lf 1053967664244621323) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8412580087702768582708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 1071957875511640072) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 828750302635278472) (lf 98965375057948) (lf 1044943977012838448) (lf 828750302635278472)) (node (lf 12282388627) (lf 1116992773347541046) (lf 12282388627) (lf 12282388627)) (node (lf 1843345) (lf 8043645209526441345082) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 747674509863337996) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454609) (lf 900818890580885556) (lf 123708011454609) (lf 123708011454609)) (node (lf 9150449853405433594008) (lf 900818886352863260) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12765570287405265141786) (lf 8486511197877514797142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 7453277320681902964756) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 127553281654804) (lf 548899)) (node (lf 15235113123) (lf 837769590141796363) (lf 15235113123) (lf 15235113123)) (node (lf 12685107373) (lf 864793387331960860) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195735) (lf 9150621008329054142554) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1269899) (lf 3195211) (lf 7305703371390492999706) (lf 1269899)) (node (lf 828759099600830600) (lf 1035937874518523976) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8338874188302428700867) (lf 8264961094718503436332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 6051252706886319079432) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 3416479) (lf 882806693175001126) (lf 12013756563)) (node (lf 11879702699) (lf 100065759117340) (lf 11879702699) (lf 11879702699)) (node (lf 12175328519692063694858) (lf 8634085131775761973300) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13503521126143398363182) (lf 6051198665889813790732) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 15944730714125) (lf 125353654517788) (lf 7305793463174249873470) (lf 15944730714125)) (node (lf 846777897163571348) (lf 1053952274168889416) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569875) (lf 8855446063959214129210) (lf 14698569875) (lf 14698569875)) (node (lf 25233924184) (lf 999876089399148556) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 738672808166719510) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1053942377691824182) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372719) (lf 1053947873035026460) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288929) (lf 5460866824533992112136) (lf 6510288929) (lf 6510288929))) (node (node (lf 647199) (lf 3211615) (lf 738678305724858400) (lf 647199)) (node (lf 102815948431523) (lf 1080981567373705302) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495621) (lf 9150548925446248644652) (lf 13490495621) (lf 13490495621)) (node (lf 16175145191) (lf 1044925282630533128) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256632915856606773254) (lf 100065759117323) (lf 127554489614374) (lf 10256632915856606773254)) (node (lf 62126769446929) (lf 963864888458526764) (lf 62126769446929) (lf 62126769446929)) (node (lf 1941645) (lf 7896107283534492270646) (lf 1941645) (lf 1941645)) (node (lf 1974385) (lf 675616915825278988) (lf 1974385) (lf 1974385))) (node (node (lf 6375596055) (lf 837764097751072812) (lf 999907975236354118) (lf 6375596055)) (node (lf 101717107859607) (lf 1035951069798908000) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 8855419045659984740416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15973728446) (lf 7453178241490100633620) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 8191210135125922136086) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1026922978950807610) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 175926223028256) (lf 1080981565829988380) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 6051198663690790535176) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3457383) (lf 1044939577892519968) (lf 1695919)) (node (lf 26941055082509) (lf 1026943867054456843) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 8043600170231632674868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 7231916385199915925512) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84122774184073) (lf 125354527252580) (lf 1044946175633473578) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 1035926880543096884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966972615) (lf 8486511180285328752694) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 720652912099065868) (lf 811091) (lf 811091))) (node (node (lf 53330676293649) (lf 1053936877918584843) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288719513) (lf 900814488306286620) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 9150566955237920948296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3522881) (lf 7305631313796454940698) (lf 1188959098322862084)) (node (lf 12416589991) (lf 981890281211904064) (lf 12416589991) (lf 12416589991)) (node (lf 1597507) (lf 1117018059967332380) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 7305586267904576503816) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879587985) (lf 3359091) (lf 891813892295540772) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 1117018060974129252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1477229061188665352) (lf 7896107282434980642868) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15906726061) (lf 1044939576281907208) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738740763) (lf 100064886702108) (lf 1071953475720118320) (lf 50031738740763)) (node (lf 1482805) (lf 1053944577587494970) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 8043681238323460374586) (lf 16174882961) (lf 16174882961)) (node (lf 7986798647) (lf 765688908372852748) (lf 7986798647) (lf 7986798647))) (node (node (lf 1008911880453079184) (lf 981883683873701940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1414164371814629402) (lf 1026919677798285340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 8855464093750886432854) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 891813891221798932) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 7010456384819777716246) (lf 1204357)) (node (lf 55528357404707) (lf 963870381587218443) (lf 55528357404707) (lf 55528357404707)) (node (lf 864795044787683500) (lf 1008908577555300380) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025162911) (lf 8486529217773582450784) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 891813891624452122) (lf 80999653353768227677749252)) (node (lf 1044936280432230536) (lf 981902375571374166) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1459221259681833026) (lf 8264979109117012951084) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 131407143297191) (lf 7305631303900850290696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004465171) (lf 117656804573195) (lf 999900283486847014) (lf 29139004465171)) (node (lf 11745452199) (lf 117657945423900) (lf 11745452199) (lf 11745452199)) (node (lf 14698504387) (lf 8855464075059188760628) (lf 14698504387) (lf 14698504387)) (node (lf 132507192090799) (lf 828743704692031500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214830101) (lf 128651921014812) (lf 127556100227134) (lf 2214830101)) (node (lf 1499191) (lf 1008923974476496982) (lf 1499191) (lf 1499191)) (node (lf 14094467220) (lf 9150611983537613340730) (lf 14094467220) (lf 14094467220)) (node (lf 16712122552) (lf 6272568606372032331796) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 747680007421476886) (lf 2483101701)) (node (lf 15369412773) (lf 900822189115768890) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 981894675969933340) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3440993) (lf 747685504979615776) (lf 1187975)) (node (lf 129204361715875) (lf 1008926172627337306) (lf 129204361715875) (lf 129204361715875)) (node (lf 15369543813) (lf 8634058105779951190060) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 7231871349203642138632) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834835) (lf 105563317919808) (lf 792726998811541546) (lf 100615582834835)) (node (lf 11879702701) (lf 1035922482496585772) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 8265105215404137693238) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713584) (lf 6493947545257412608012) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12819112095) (lf 900814488306286603) (lf 1071984267951456326) (lf 12819112095)) (node (lf 105015642742935) (lf 1035953268822163556) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9150593972437638709312) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 6272613642368306118676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 891795195497594902) (lf 13221798021)) (node (lf 11745419427) (lf 1053944574500093963) (lf 11745419427) (lf 11745419427)) (node (lf 106115691389105) (lf 1035947767908483100) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 7231790284410349322248) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731789) (lf 3457387) (lf 1044943975939096608) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1053965467167572064) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 127008023044291) (lf 7084387492795500675124) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 1044931879700398088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101715094462601) (lf 131951596986480) (lf 101166881636400) (lf 101715094462601)) (node (lf 3557187603) (lf 900819991233364022) (lf 3557187603) (lf 3557187603)) (node (lf 1843407) (lf 8486529194683838267446) (lf 1843407) (lf 1843407)) (node (lf 2023651) (lf 7453223273088327909388) (lf 2023651) (lf 2023651))) (node (node (lf 10625756967207516225552) (lf 1116987274648551468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953526453) (lf 1026915279751708700) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 8781397857995132813332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10268778629) (lf 3342661) (lf 828752501724708890) (lf 10268778629)) (node (lf 15637880999) (lf 1026926277485690944) (lf 15637880999) (lf 15637880999)) (node (lf 5033746499) (lf 1117021358502264860) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1044917586049024008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 3506547) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 1117019160485757030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8265105214304626065460) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941733) (lf 1044942874816839688) (lf 1941733) (lf 1941733))) (node (node (lf 85232590957989897410068490) (lf 102263909990428) (lf 891820490707484740) (lf 85232590957989897410068490)) (node (lf 169328347856916) (lf 981890282084319296) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 8412679170193105797178) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1044931879968833548) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 1008905281906409524) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 1116991671687872540) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410617757850) (lf 8855491115348650704982) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 855765298966937620) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 891794095985967124) (lf 286725)) (node (lf 11476967587) (lf 1053941277911760948) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221098) (lf 981884780365135900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 191321466421276) (lf 8855446081551400173658) (lf 191321466421276) (lf 191321466421276))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7453232287984164061210) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 1116998269764829248) (lf 12416491657) (lf 12416491657)) (node (lf 14161584323) (lf 8264952087519248678956) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 6493947543058389352456) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 3424633) (lf 127554355396644) (lf 10134659219)) (node (lf 7449485359) (lf 1117021359509012586) (lf 7449485359) (lf 7449485359)) (node (lf 13490495625) (lf 8412697181293080428596) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 1044946173351772168) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 981871590588432522) (lf 117657073008668) (lf 127556637884486) (lf 981871590588432522)) (node (lf 101716973740181) (lf 1080969473886650432) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794259) (lf 8486484160886587736122) (lf 1794259) (lf 1794259)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3227943) (lf 6272613643467817746454) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1008906378532012043) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 34638576148527) (lf 1116994970222805020) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 8855491120846208843872) (lf 14967070879) (lf 14967070879))) (node (node (lf 774698310208405636) (lf 3342681) (lf 7453376403172240179226) (lf 774698310208405636)) (node (lf 58827831861283) (lf 1026938371845161046) (lf 58827831861283) (lf 58827831861283)) (node (lf 125907571876035) (lf 8043681230626878980140) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 6272631650169745866760) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190661) (lf 10201686044) (lf 882796792335859750) (lf 99516071190661)) (node (lf 16040583343) (lf 128653061865500) (lf 16040583343) (lf 16040583343)) (node (lf 1663173) (lf 8264979114614571089974) (lf 1663173) (lf 1663173)) (node (lf 131407411994831) (lf 666609716570521612) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214846487) (lf 136348502523932) (lf 8781541999571487998020) (lf 2214846487)) (node (lf 11437512784544503578646) (lf 1008926173499752538) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106587159) (lf 8043744292016778559552) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577847519) (lf 8781325800401094754324) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 8191147084731138834454) (lf 4630683653)) (node (lf 125906229436549) (lf 981886979388424203) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 1080973869248479260) (lf 12819325087) (lf 12819325087)) (node (lf 7181459523) (lf 7305541231908302716936) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433739) (lf 3424613) (lf 7305703374689027883040) (lf 1433739)) (node (lf 8633913991695816810634) (lf 1053962166686400523) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 56630151028807) (lf 8634085127377715462188) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016073) (lf 828755799051681800) (lf 16712016073) (lf 16712016073))) (node (node (lf 118209782210711) (lf 119856969080922) (lf 909828291207708714) (lf 118209782210711)) (node (lf 11879686289) (lf 837768496938434612) (lf 11879686289) (lf 11879686289)) (node (lf 1695947) (lf 8265123229802647207990) (lf 1695947) (lf 1695947)) (node (lf 16175177961) (lf 693631314334793740) (lf 16175177961) (lf 16175177961))) (node (node (lf 12819095703) (lf 981879286095626284) (lf 12819095703) (lf 12819095703)) (node (lf 9076626847213796245654) (lf 1080992563630833770) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 8265105225299742343240) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 720657310145576980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3309887) (lf 1071939182068957206) (lf 319495)) (node (lf 127005875298467) (lf 1116994970222805003) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557105825) (lf 1035951066443415580) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603336999258325028) (lf 1044916486537379848) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940489) (lf 3342703) (lf 7305676355290286866468) (lf 9731940489)) (node (lf 95119232770189) (lf 1117015862219309152) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489704943750) (lf 7896071253637961613364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690218) (lf 101164197281800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 720660063086346376) (lf 94567328481308) (lf 7453376415266868084784) (lf 720660063086346376)) (node (lf 12148170899) (lf 1035927980054724662) (lf 12148170899) (lf 12148170899)) (node (lf 1974473) (lf 9150620988537844842550) (lf 1974473) (lf 1974473)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 106113677861009) (lf 837768495797583924) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711688377) (lf 819754091852234780) (lf 16711688377) (lf 16711688377)) (node (lf 6376087579) (lf 8855419057754612645974) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 765693306419363860) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3293467) (lf 909808494495481876) (lf 548875)) (node (lf 12013854883) (lf 1116991672695062580) (lf 12013854883) (lf 12013854883)) (node (lf 855786745484361882) (lf 1053942375476805660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756520478) (lf 8855464095949909688410) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 352267) (lf 3457353) (lf 7010528444612839030810) (lf 352267)) (node (lf 15637881009) (lf 1008916276754251848) (lf 15637881009) (lf 15637881009)) (node (lf 15235342531) (lf 6863008545114027376684) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7453178234893030866952) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 3539321) (lf 7305703377987562766374) (lf 10403111059)) (node (lf 4228243495) (lf 1117024658312331376) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 9150566944242804670516) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 5534689831825006821388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143888236565) (lf 123151744991243) (lf 130854232637528) (lf 18143888236565)) (node (lf 101716973625493) (lf 1008916277895102536) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 8412724206189379584058) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 8191246158425383026700) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1044923084546768918) (lf 1335443)) (node (lf 15369281699) (lf 1035927978913873974) (lf 15369281699) (lf 15369281699)) (node (lf 11732412989545260630046) (lf 1008911876090232860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 8855491123045232099428) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 3490139) (lf 7231862355198526914592) (lf 253963)) (node (lf 90068884532267569981440010) (lf 1035945571368353878) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646789) (lf 8412679162496524402732) (lf 1646789) (lf 1646789)) (node (lf 128108608659657) (lf 7305649318299359805448) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 810731505810817156) (lf 98966248153140) (lf 8781541983078813581350) (lf 810731505810817156)) (node (lf 35737416605713) (lf 819749700382408748) (lf 35737416605713) (lf 35737416605713)) (node (lf 13624713357) (lf 7896071254737473241142) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 5903633720499123699724) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228112411) (lf 810742494416699403) (lf 1071964470836396100) (lf 4228112411)) (node (lf 101717107957911) (lf 1080983767537811546) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 8412697187890150195264) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510730462) (lf 6493947549655459119124) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 127555698081814) (lf 11074084997)) (node (lf 56628540137507) (lf 1008908580441292858) (lf 56628540137507) (lf 56628540137507)) (node (lf 1581121) (lf 1026938369496236060) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695879) (lf 3359079) (lf 101165807894560) (lf 1695879)) (node (lf 26941055131685) (lf 1117012562409111563) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 8855473077860397006892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 1044928581165465608) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7896026205551489900678) (lf 123155503997024) (lf 882798991359115306) (lf 7896026205551489900678)) (node (lf 16174817457) (lf 981883685014552628) (lf 16174817457) (lf 16174817457)) (node (lf 13893198023) (lf 8855419040162426601526) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7010483400919983849484) (lf 974947) (lf 974947))) (node (node (lf 35736342749213) (lf 1026915279751708683) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416639157) (lf 819749693805658140) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 8412697192288196706376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 6272640663966070390804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3408193) (lf 6493974574551758274586) (lf 1368199)) (node (lf 12416508069) (lf 963875882702389312) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305052832) (lf 1035953265466703900) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474179749) (lf 6493929528659879837704) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805715081) (lf 3457393) (lf 7305703376888051138596) (lf 10805715081)) (node (lf 103915728511117) (lf 1080989263955099748) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 8486367063997741006900) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 7231979435594699227144) (lf 16175177963) (lf 16175177963))) (node (node (lf 828750302635262088) (lf 100059182235655) (lf 909823887658270768) (lf 828750302635262088)) (node (lf 12550824099) (lf 981886983549435962) (lf 12550824099) (lf 12550824099)) (node (lf 1974417) (lf 8265006138411358617658) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 828755799320117260) (lf 8121147479) (lf 8121147479))) (node (node (lf 864779649745617040) (lf 963869285364187188) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1531963) (lf 963869282075574300) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 8634085150467459645526) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 792714904183635988) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 1071938082557329428) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 900819990092513334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953559221) (lf 900822184887795740) (lf 12953559221) (lf 12953559221)) (node (lf 15101321435) (lf 8855491117547673960538) (lf 15101321435) (lf 15101321435))) (node (node (lf 1400971) (lf 3244363) (lf 7453277323980437848090) (lf 1400971)) (node (lf 1044936280432230564) (lf 1053952273028038728) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1613893) (lf 8633895976193365557292) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 6493974564656153624584) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 3383707) (lf 891813892429758502) (lf 14161240211)) (node (lf 11879702695) (lf 102264782405660) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385788735498) (lf 8855446060660679245876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 6124985642184786214924) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1946378261) (lf 126452897726492) (lf 882809986475393086) (lf 1946378261)) (node (lf 828761849185206420) (lf 1080973871933161544) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14161584277) (lf 9150593969139103825978) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456441) (lf 127552744783884) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1044925283570057238) (lf 1089541)) (node (lf 11611185285) (lf 1080963975187660854) (lf 11611185285) (lf 11611185285)) (node (lf 106115691372703) (lf 1080969471201902620) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 5534653800828964536328) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647215) (lf 3277151) (lf 8191093047033168429088) (lf 647215)) (node (lf 129204227498147) (lf 1117010364392734806) (lf 129204227498147) (lf 129204227498147)) (node (lf 125907571875973) (lf 8265123224305089069100) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 6272640657369000624136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10256777031044682629126) (lf 100065759813686) (lf 1071947978161979430) (lf 10256777031044682629126)) (node (lf 11215908654132681342992) (lf 981879286968041516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129755929673868) (lf 8043681236124437119030) (lf 129755929673868) (lf 129755929673868)) (node (lf 24696987758) (lf 6051225687487578062860) (lf 24696987758) (lf 24696987758))) (node (node (lf 6375858207) (lf 837764092583575563) (lf 127556637098054) (lf 6375858207)) (node (lf 135802102669479) (lf 1053965468308422752) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9150566950839874437184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135255903944894) (lf 693635712381304852) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 1044939577221431318) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1035930177937129530) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926222913568) (lf 1117010363385823260) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 6124985639985762959368) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 3359083) (lf 7305793446681575456800) (lf 7600842271574581133446)) (node (lf 1351106279510458404) (lf 1026943869671735392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 127007083520195) (lf 8264961099116549947444) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355938164155175485482) (lf 7305703361494888349704) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 101715094462613) (lf 126454038847590) (lf 127554758049834) (lf 101715094462613)) (node (lf 1466419) (lf 1053941279052611636) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 8634085132875273601078) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8191075021639542636556) (lf 811059) (lf 811059))) (node (node (lf 10625612834976808796176) (lf 1053936880133685292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12416639129) (lf 963864884028997660) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348809) (lf 8412724213885960978504) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 7305658332095684329492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 720660608680460314) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 1008911878707740736) (lf 11879637129) (lf 11879637129)) (node (lf 4765294659) (lf 1053968763756265500) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070777794724) (lf 7453160220494521352200) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1319057) (lf 3391859) (lf 101166076330020) (lf 1319057)) (node (lf 8707655931444491223180) (lf 1117018059967332363) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1477229061188648968) (lf 8043681235024925491252) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175177957) (lf 7453367386077380771848) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738707987) (lf 102258473926663) (lf 891817192172601406) (lf 50031738707987)) (node (lf 29140480991253) (lf 1080966175351767098) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079569) (lf 8265042167208377647162) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 1044928581433901068) (lf 7986667575) (lf 7986667575))) (node (node (lf 8265006124671624741008) (lf 981883680853491723) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1414164371814563866) (lf 1035926877187244060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060489244874) (lf 9150611998930776129622) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227925) (lf 101165002588180) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7305604289999667413014) (lf 1335429)) (node (lf 55528894275619) (lf 981884780365135883) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564735) (lf 1026922976333217820) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 8634103170363527299168) (lf 15101321423) (lf 15101321423))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 101165405241370) (lf 9887580933094851559428)) (node (lf 1044936280432214152) (lf 981902375839809622) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1459205866317692932) (lf 8633913990591875072044) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805189808295) (lf 7453205256490795139080) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1243008891726479364) (lf 123154362793995) (lf 127555698212902) (lf 1243008891726479364)) (node (lf 12819226795) (lf 119856968712220) (lf 12819226795) (lf 12819226795)) (node (lf 15772246211) (lf 8855491096656953032756) (lf 15772246211) (lf 15772246211)) (node (lf 16175194343) (lf 7010429357724455305228) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214830093) (lf 128649974218763) (lf 7453376426261984362564) (lf 2214830093)) (node (lf 30239992635415) (lf 1026938372986011734) (lf 30239992635415) (lf 30239992635415)) (node (lf 14094467220) (lf 9150666026733141884986) (lf 14094467220) (lf 14094467220)) (node (lf 136905708339384) (lf 7305586274501646270484) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 8191102048734865047574) (lf 4630585349)) (node (lf 15369281669) (lf 963872580610506759) (lf 15369281669) (lf 15369281669)) (node (lf 105015911309487) (lf 1008916274136809500) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3490145) (lf 1044926383752790048) (lf 1302673)) (node (lf 129205167055019) (lf 1026940568519524363) (lf 129205167055019) (lf 129205167055019)) (node (lf 15369543813) (lf 8855419034664868462636) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 7305658325498614562824) (lf 16712016101) (lf 16712016101))) (node (node (lf 118207768879251) (lf 109961364430920) (lf 1044931881982099498) (lf 118207768879251)) (node (lf 12953460911) (lf 1053936881006100524) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 8412679167994082541622) (lf 7449731147) (lf 7449731147)) (node (lf 24696987696) (lf 828747003226963980) (lf 24696987696) (lf 24696987696))) (node (node (lf 14966595743) (lf 963864887317676076) (lf 999910174259609674) (lf 14966595743)) (node (lf 135802505322647) (lf 1053967667331678308) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 8634103152771341254720) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 6493974571253223391252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 1044943975268007958) (lf 7231862348606289805445)) (node (lf 12282290339) (lf 1053944576715079738) (lf 12282290339) (lf 12282290339)) (node (lf 106115691389089) (lf 1053962166686400540) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3539307) (lf 127554086961184) (lf 3288473613)) (node (lf 97318390292645) (lf 1053965465221333003) (lf 97318390292645) (lf 97318390292645)) (node (lf 7896134315035445444742) (lf 8043618184630142189620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411962027) (lf 855785093397463048) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 88520954912905) (lf 131951597019248) (lf 127555698294832) (lf 88520954912905)) (node (lf 3959873587) (lf 963870386016665654) (lf 3959873587) (lf 3959873587)) (node (lf 1974479) (lf 8634103147273783115830) (lf 1974479) (lf 1974479)) (node (lf 2023635) (lf 738667310608580620) (lf 2023635) (lf 2023635))) (node (node (lf 10625756967207516209168) (lf 1116987273641295883) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115288703129) (lf 1035922479140667420) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054346977352) (lf 8265123247394833252438) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3178765) (lf 6494019607249497178132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004101) (lf 3162439) (lf 7305649328194964455450) (lf 13490004101)) (node (lf 15637733513) (lf 1035933476472012864) (lf 15637733513) (lf 15637733513)) (node (lf 5570617411) (lf 1117024657037197340) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 5903651732698609958920) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812111379) (lf 3539315) (lf 882795692824231972) (lf 1812111379)) (node (lf 1433647) (lf 1117019159478976523) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 8412679166894570913844) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 891787498916200456) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194820755) (lf 105557411463179) (lf 107764488273988) (lf 120407194820755)) (node (lf 1387137825643986964) (lf 1008911879848591424) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151171) (lf 8855401027962940342330) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 891813890684928012) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885984291) (lf 1026919680147488820) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 837769590141796380) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 9150666042126304673878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 8191246162823429537812) (lf 548869)) (node (lf 12013838499) (lf 1053941278180196404) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221082) (lf 1008906378532012060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3342663) (lf 747682206444732442) (lf 1138699)) (node (lf 15637880997) (lf 963880280480464968) (lf 15637880997) (lf 15637880997)) (node (lf 15235326147) (lf 8412526040109193527340) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 828747002958528520) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403094675) (lf 3449251) (lf 828755801064947750) (lf 10403094675)) (node (lf 3154468903) (lf 1117021358502264843) (lf 3154468903) (lf 3154468903)) (node (lf 128106595131529) (lf 8486484157588052852788) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856897103) (lf 999873890375893000) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 981886983952621706) (lf 119855827861532) (lf 111063023157322) (lf 981886983952621706)) (node (lf 99517816152213) (lf 1116998270905679936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 8634058113476532584506) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 882782498684698636) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3260711) (lf 6493974572352735019030) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1008906381418037302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96111964126363120197550110) (lf 900825483422728220) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038159) (lf 9150639026026098540640) (lf 14967038159) (lf 14967038159))) (node (node (lf 139275) (lf 3391835) (lf 891797394520850458) (lf 139275)) (node (lf 90067113590792198824411146) (lf 1026938369496236043) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876933) (lf 94568201642028) (lf 7453376409769309945894) (lf 10268876933)) (node (lf 8781505959783715651750) (lf 131951596797980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1941707) (lf 8412553067204515938358) (lf 1941707) (lf 1941707)) (node (lf 131407411994799) (lf 8191020978444014092300) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4228128799) (lf 136347495137291) (lf 909834882774548548) (lf 4228128799)) (node (lf 11437512780695877238806) (lf 1026940572009267290) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 8265105220901695832128) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577847487) (lf 6051225691885624573972) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 891813891356016662) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 981886982677020730) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 1117002666804314140) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 7453115184498247565320) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695883) (lf 3457381) (lf 792721501253402656) (lf 1695883)) (node (lf 8633913990596238000266) (lf 1080983764853276683) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 56630687899719) (lf 9150593961442522431532) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579048063176) (lf 7231889363602151653384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6715326495144419672198) (lf 119856968712203) (lf 101166478983210) (lf 6715326495144419672198)) (node (lf 16174686381) (lf 864790094702706740) (lf 16174686381) (lf 16174686381)) (node (lf 1695943) (lf 8412697182392592056374) (lf 1695943) (lf 1695943)) (node (lf 16175177905) (lf 8781343810401557757964) (lf 16175177905) (lf 16175177905))) (node (node (lf 14966579351) (lf 1008900883591462956) (lf 14966579351) (lf 14966579351)) (node (lf 9076653869361651826838) (lf 1117021360649863274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 8412679177889687191624) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 8781370836397368541204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3326271) (lf 6051252716781923729434) (lf 581639)) (node (lf 127005875364007) (lf 1116994971498381370) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288670369) (lf 1053965465221333020) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 5682272789415183171592) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805715085) (lf 3375473) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 103915460059277) (lf 1035953265466703883) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646665) (lf 8043645206227906461748) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 999900281473581064) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 828750302635278484) (lf 98965106622492) (lf 891809489148756016) (lf 828750302635278484)) (node (lf 12550856883) (lf 1053942378564239414) (lf 12550856883) (lf 12550856883)) (node (lf 1646737) (lf 8855491097756464660534) (lf 1646737) (lf 1646737)) (node (lf 135255098540210) (lf 7305658327697637818380) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 123705863905425) (lf 837768490630152203) (lf 123705863905425) (lf 123705863905425)) (node (lf 136902151184537) (lf 837768490630152220) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107521051) (lf 9150566962934502342742) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 7231916391796985692180) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 8781559987581718446100) (lf 286739)) (node (lf 15235080355) (lf 1116991671687872523) (lf 15235080355) (lf 15235080355)) (node (lf 12953559227) (lf 1080963973643681820) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393488019486) (lf 9150612001129799385178) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 614411) (lf 3490121) (lf 7453250302382673575962) (lf 614411)) (node (lf 15637815433) (lf 1008916277022687304) (lf 15637815433) (lf 15637815433)) (node (lf 14161633475) (lf 7896026213243641315372) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 693629115311538184) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3187075) (lf 792724799788285990) (lf 12013723795)) (node (lf 7449468967) (lf 94568200896540) (lf 7449468967) (lf 7449468967)) (node (lf 12175256455500754599946) (lf 8412724202890844700724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236557) (lf 123154631229468) (lf 127558248497246) (lf 18143888236557)) (node (lf 103915996881045) (lf 1026930676404617288) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8486511182484352008250) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 1044943974596919308) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597587) (lf 3195179) (lf 828752501456273430) (lf 1597587)) (node (lf 125905692565667) (lf 1053942377423388726) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691405495) (lf 1026926274868150300) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338081) (lf 9150639029324633423974) (lf 6510338081) (lf 6510338081))) (node (node (lf 385035) (lf 3178845) (lf 7305649331493499338784) (lf 385035)) (node (lf 102816082665643) (lf 1053959967663112203) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369576645) (lf 8486466138791496826924) (lf 15369576645) (lf 15369576645)) (node (lf 15638257893) (lf 7453223270889304653832) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 98966248185908) (lf 909818390100131878) (lf 1237015)) (node (lf 62126769446957) (lf 864785696656195628) (lf 62126769446957) (lf 62126769446957)) (node (lf 1941701) (lf 8043645207327418089526) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 828744804203675660) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375596059) (lf 819749699241558060) (lf 909835982286176326) (lf 6375596059)) (node (lf 105015777091751) (lf 1117012564556841050) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 8486484164185122619456) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730430) (lf 7010456383720266088468) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 7305766419586253045782) (lf 13221568645)) (node (lf 56628540203047) (lf 1026922978682372154) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356162593) (lf 1035945568885194780) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 5682263782215928414216) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 3408231) (lf 127555698163744) (lf 1433759)) (node (lf 26941055131661) (lf 1117012563684425818) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 6863008549512073887796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098538) (lf 828759097586614280) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7896026205551422750854) (lf 125354527219812) (lf 891806190613872682) (lf 7896026205551422750854)) (node (lf 16174686353) (lf 1008905282778824756) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 9150566945342316298294) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7305631306099873546252) (lf 974931) (lf 974931))) (node (node (lf 53330676293663) (lf 1035922481624170540) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974297) (lf 837764092583575580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 8486484168583169130568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 6494001592850987663380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3440961) (lf 828750302701420570) (lf 1630343)) (node (lf 11208532105) (lf 981890280943468608) (lf 11208532105) (lf 11208532105)) (node (lf 869299194036617376) (lf 1053967664244621340) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1062977070778040516) (lf 828744803935240200) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11879456905) (lf 3482023) (lf 792723700276658212) (lf 11879456905)) (node (lf 103915460010125) (lf 1080989262411497483) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 8633941016587685855284) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 7305766411889671651336) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269787) (lf 100064618266652) (lf 999895880608448560) (lf 1269787)) (node (lf 12550824083) (lf 1008908581313708090) (lf 12550824083) (lf 12550824083)) (node (lf 16175079625) (lf 8855301948771138011194) (lf 16175079625) (lf 16175079625)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1008894837821472912) (lf 963869282075574283) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576050203) (lf 981883680853491740) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 9150593984532266614870) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 1044931880505704468) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 6272586621870053474326) (lf 1106053)) (node (lf 1351717) (lf 900819985864507403) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 963872580610506780) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 9150639022727563657306) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1663115) (lf 3293515) (lf 792718202718519322) (lf 1663115)) (node (lf 1044931881714614408) (lf 1080973870792310856) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 55530236715075) (lf 9150404810258172526636) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941383) (lf 828750301493461000) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 10201653259) (lf 909828290939273254) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 105563317338140) (lf 12819243183) (lf 12819243183)) (node (lf 14698537163) (lf 9150593965840568942644) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090855) (lf 6272559594774731063308) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1946378253) (lf 126450682527755) (lf 891817185730150462) (lf 1946378253)) (node (lf 846776247694688404) (lf 1117002668952191048) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1720516) (lf 8486529196882861523002) (lf 1720516) (lf 1720516)) (node (lf 16712122600) (lf 5682272796012252938260) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 872488965) (lf 3391789) (lf 828753600967917590) (lf 872488965)) (node (lf 15369347237) (lf 1080963973643681803) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 1116998268757737500) (lf 12953575607) (lf 12953575607)) (node (lf 15101321377) (lf 5682227753418909384712) (lf 15101321377) (lf 15101321377))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 828753601639006240) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 1008926172358901850) (lf 129205167038635) (lf 129205167038635)) (node (lf 1876165) (lf 8412697176895033917484) (lf 1876165) (lf 1876165)) (node (lf 16712016103) (lf 6494001586253917896712) (lf 16712016103) (lf 16712016103))) (node (node (lf 10256777044239291965446) (lf 102264783036474) (lf 828759099868315690) (lf 10256777044239291965446)) (node (lf 11216124826914795126800) (lf 1008900884732313644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 8265042165009354391606) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 6125012663782550487052) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805829787) (lf 837764098019508268) (lf 1071965570348023878) (lf 10805829787)) (node (lf 135802102669463) (lf 1080987066072694880) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 8412724209487914467392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 8191048004439824875540) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 7305793441184017317910) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 1035930175722176523) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115691421881) (lf 1008926169741606940) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 6493920521460625080328) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 3391851) (lf 882793493800976416) (lf 1187857)) (node (lf 1351106279510458380) (lf 1035951068658057312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 127007486189767) (lf 8633895980591412068404) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407546245323) (lf 7453277314084833198088) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 88520954929289) (lf 128653062103146) (lf 882806693846089776) (lf 88520954929289)) (node (lf 3691421747) (lf 1080962876816883764) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987))) (node (node (lf 10625756950164884652048) (lf 1080958476085461003) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16711622839) (lf 981879282806915100) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 8634085142770878251080) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 7453232284685629177876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 6272631660065350516762) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 1008911876090232843) (lf 15637815463) (lf 15637815463)) (node (lf 5033730115) (lf 1117019159478976540) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 675614716802023432) (lf 1892455) (lf 1892455))) (node (node (lf 1450129) (lf 3424627) (lf 127555698196516) (lf 1450129)) (node (lf 8707709976289488486540) (lf 1117018061242564708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 8265042163909842763828) (lf 13490512069) (lf 13490512069)) (node (lf 1974509) (lf 882780299661443080) (lf 1974509) (lf 1974509))) (node (node (lf 85231410240267290920763402) (lf 102263641554972) (lf 104465953390654) (lf 85231410240267290920763402)) (node (lf 1387137825643986964) (lf 1116994972370796602) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1080987069697294480) (lf 8043744288718243676218) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2040055) (lf 7305703363693911605260) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453030032) (lf 981883684142137396) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1414162721943142426) (lf 1053941275965161500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489244826) (lf 8855473100950141190230) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277077) (lf 127555698065428) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 7453178242589612261398) (lf 1597573)) (node (lf 55528894341157) (lf 981884783653765174) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356244535) (lf 1035930175722176540) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 8855464099248444571744) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 127555698114586) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 9150422824656682041388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 720650713075810312) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 126452897726475) (lf 1071957877524906022) (lf 99516071190675)) (node (lf 16040452267) (lf 123155503644700) (lf 16040452267) (lf 16040452267)) (node (lf 15772377291) (lf 9150639001836842729524) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946329101) (lf 128652189450268) (lf 891820484265033796) (lf 1946329101)) (node (lf 34638307581975) (lf 1053959970750283862) (lf 34638307581975) (lf 34638307581975)) (node (lf 1605780) (lf 7896107289032050409536) (lf 1605780) (lf 1605780)) (node (lf 16712007864) (lf 7453160227091591118868) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 7453250300183650320406) (lf 1409392645)) (node (lf 99517413499013) (lf 963872583899070522) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911309471) (lf 1026930672914726940) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433745) (lf 3514795) (lf 7305676353091263610912) (lf 1433745)) (node (lf 129205167022243) (lf 1026940571136852058) (lf 129205167022243) (lf 129205167022243)) (node (lf 1630279) (lf 9150566939844758159404) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 747672310840082440) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985504407) (lf 109961364463688) (lf 855785095679164458) (lf 100615985504407)) (node (lf 16174686383) (lf 1080958478770372652) (lf 16174686383) (lf 16174686383)) (node (lf 6375989319) (lf 8486466144289054965814) (lf 6375989319) (lf 6375989319)) (node (lf 16175194345) (lf 7010456379322219577356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671579287) (lf 963864884028997643) (lf 127556905533514) (lf 10671579287)) (node (lf 7010591510958326464662) (lf 1080989265095950436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 8855464081656258527296) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3473723) (lf 909809594007109654) (lf 1105927)) (node (lf 15503515811) (lf 1080966174210916410) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 1080983764853276700) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 7453151213295266594824) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731785) (lf 3162479) (lf 828753601907441700) (lf 2214731785)) (node (lf 103915728511147) (lf 1080987064931844192) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 882806691161735176) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 101715631349909) (lf 136349643497592) (lf 7305766433879904206896) (lf 101715631349909)) (node (lf 12282405043) (lf 981884784526180406) (lf 12282405043) (lf 12282405043)) (node (lf 15101190345) (lf 8855464076158700388406) (lf 15101190345) (lf 15101190345)) (node (lf 2023603) (lf 1044925282898968588) (lf 2023603) (lf 2023603))) (node (node (lf 106113677910169) (lf 1116987274916986924) (lf 106113677910169) (lf 106113677910169)) (node (lf 12416622745) (lf 1053936877918584860) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248486510664) (lf 8412697199984778100822) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195149) (lf 828755799856988180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268844169) (lf 3211591) (lf 7453223280784909303834) (lf 10268844169)) (node (lf 12416589989) (lf 1053947875249963072) (lf 12416589989) (lf 12416589989)) (node (lf 6644359235) (lf 6715425585324827770924) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 6051225685288554807304) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5570207763) (lf 3252619) (lf 891802892078989348) (lf 5570207763)) (node (lf 3288719403) (lf 1117019160754192486) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 8486466143189543338036) (lf 13490512009) (lf 13490512009)) (node (lf 1941677) (lf 8191246156226359771144) (lf 1941677) (lf 1941677))) (node (node (lf 120409073901723) (lf 105562444922908) (lf 127556503666756) (lf 120409073901723)) (node (lf 169328347742228) (lf 1026926278358106176) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151123) (lf 9150548933142830039098) (lf 5839151123) (lf 5839151123)) (node (lf 2023655) (lf 101164465717260) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 1026919677798285323) (lf 2886000675) (lf 2886000675)) (node (lf 103916399583387) (lf 864791188308672540) (lf 103916399583387) (lf 103916399583387)) (node (lf 794715) (lf 8412724223781565628506) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 7453367392674450538516) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p39570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c06a533581ee4cce2a480d4a53b4a7404f5331867a0352997c33f01a91fde47087f6a65b113c0ea47f98ff2243c3f8811ca657023496d532990fa1f42993c8f110ea21cc22a5325900e21fa991c3d507814c8603684fd0d1e138a98fc8f5119d4a7e94f80b6a6370c1c93852a181ee1f92449c91111251f9604a831301a901de03080b70fca243c3e88077000a49d2440c0b7254204d23f4c0b70fca1fa448788ff0fa2220498d84ca8a47025c291531d80da0c5406a5317835a022c98b531b800e01da98cc39f25014c5e080839f25b54c5601b809ea62718b430753118faa20c23f7c7ef016d4c3e05b87e5121e1f4403b530d80c204d2985c7e5016d49d693a825291eb244c47a8758a58b4b14414530980c24c22213c3ef084d210e3ea884280f3018403c5309807601ca983c0df06024a02982c06125294abe2278338a503018495788b710520944007800525014abe03087d910024aba94fd29f04ad4c0e08081ab011a0fbc1cf817725ee4c063fe8808a50f005405b92870f7520d645b8834a5170254945487991fe21e2443c869110d4bfe432880d916e203294ed29d016d1f9e3f380b6a5fb490422a52fba5ba075297cc7d50fc14bde0808132854f0fbc15352f5811a0a9a42dc91310b54bce4708832a5e320d4962c8b70fc50bae04880e905d64b12920c90510dd229e48988a690b3490442c4905920e24123f6c7ed016d4bbe1ac837a90d711444358858a5db09ac1e052eba4a20de2974c35906f14b9e42c891512021e3a972c54b01a920860728820a4cf02f40619266a5c701ac0e283b1028d4b8605b9287105d20b6487882ca5bf23fc41252dd90261f5647f87d4a59b019496652db80c602dc9508138a5b320fc19c52d7922a216296ac08905a6027a969c37925a349443c752cf905e4aa419b415d80960572966c03900e54b2e1ac9253a4a61e3a3efc9110fbd49ae9358336a593198c93cc75924f22302963c4950b2d4b1602980a4a567023403281ff25660aa4961c82325832444417529fa53e209295fc06525654af60d1818f016e027494ec7e5121e1f72410c091009202923e2cbdd17ea087c63647b9904220a43dc87c50fa2221494e52bb8fd202da94ed29d00ed4ae605b84cd0fd24ade47f8880a56b20a445b8884a56707fc12952b188f616bc26952af80e6000c09952ad81364aae19a87df2553244442052a7812e4a962a280d4a5474a8405b47fd91fe1ff2950c7fd253f23fc3f448478f8a211a94ec00709994a6e0489266a533243c3fc47bd80c61ef294bc0630076037c94ac07324d302dc93487d0a5272384405527da4fa2082948c1ab02654a3e19083c4a51b243c41048079222201a945c205059121f6487887ca51302dc403928792221f9a942c80f03ad1f0605b9269101d061e04981868f7b040405b87e50fce1fa43dc87bd0f82203c40387fd03ae05e43048134a50704140a347ff8ffe23844135281826601cc93fc7f924fb243c3e8527b92221fca93cc91511e549ce04a9272a3f7025c8fd52778f8a20a246bc91311ad49d641480b70f8a1fb2939c31d0589062e049818aa4e307fc128418b821a062a937c6bf0cdd49b619a926b816e20fc934c90f0fc9499e02880a491db0f5c3cc47cb8f9623b2932c4b70cdd498e049818aa4c31c743d748578f120f4c0a0836907851f363e68856a47b48f442c525f841a083c3b343778232085c1bb525d80fe05aa92dc141078949663b5878ca46348c442c525786b249563c8925386f64946481884b9226212a44ec58524911f2648287c910de11423e7c89d0f9e24043c8524f8ee2131c2d9524d86be0e4a925c5850b3149262568596a48f04641bd5245823216623cec6c50f39490e103803290d71f3c43552418f9e21ac229523f88a60e944358853922a214a91dc411247548f648a8848a4770f7c91b523986ae0dea91bc36102520e4a91ac60317b523de47b8758a4671ddc3d75231922a2402358c6b10f2d48be48a889ca45b101c204836d058548ae9148766909b241c426434186a20d0406a5229805a00bc32d522784260c7c1615225863a0b02911c31b058548867c382d322c5487e203840b012a081418e82c2a43b081417182c0a43710c420352198b8616ec08b5217870e04240965215812e15342448522a4270f6c20a8390a4230414096520f8826102a906c553038e170c315520b882e1e8a904c06f09be1e1426e415d80d203b40ae8084a40f220c902c8e10ffd480e26f868d8d0a1a343b3520188220d841c851ff818e03340194207840e08243b351fd80de153426e51fb8a9e148a8fcc55701a947de2a491f5837a18aa8f9c7811bdd47c607681b902ae07ba458c90f116147be05d81f7819207ca0f8c1f7017a07c28f6c7770f3547ae31b85490aed119623280f306a517463bb877f0d8d172e2e8875d0b9547a62e685cb0f0a479e2a3806f09ee120426f51e580d203c42828084a3c7151c27f84dca3c309141188032a3bf0c7c16251dd84160b028edc78f0cc6476648188c39226230a8ebc6ff0f4515c62af857101a947561ec879aa3a704540c251d18ede1e428e7c5870b1200ca8e6c32f0e79472e1ae841f07e14726105831b04d1367e6cf85d70bb2368a6cfcd9f0bb6369a699d1c91a66176c69d51c98bae176469b51c7865e0b528e2c4c709e1) (ReplayFast.packedGroup 6 0x53a9fcc1b1073e04ca983c0e1060e07fc98353f78b16184c2fa53f582da051a9f9c107036e060a9cac4810b864e529ccc6ef27314fc60c18187022a17d2967c2cd03fa4b3a9f7c1b908be07d29adc65926b51a5e34886970ecd4fb62c285faa7d7033c0f653e9862e0d4a9f3c7830f594f96246848b0ecd4796046830907de47929f1d27d04a54bce1cf92f30ffe09429f0c39f01f64c6c3ff8132a7bf151c26f53dd8b06165a9edc71f0f594f660fd930924fa09429ebc35f07214f562a984e4a7a713e426f53d181d24a6a9e7c06b038a03529e6c4610f454f2e3c086190f614f2602b8105071a4f1e0aa812ca78b071c0a353c3831e02729e0c6f10dd14efe22d844aa77b192c33753bb8dda4dde38c86e6906b0c1c0ff808d00ca4aec3f692df106a4dda99fc06b267d4ee601b929c8e8f1d1c3d153b781b24ed601b8072a76717840bd53b18392112a9d7c3ef035a05da9d6c31703924cd29d5c6f70f4547e60e491f8a53f07f4154929f04494ea632886e8a74f160c92453a5820a053a9b1c1c500d64d8a9d1c149005e13729d0c09d0fbe20429cfc037031e4bea9cec4fd053547e619291f8a737154c2e184e2a733192c37453978dda1ba29cac55309b94ad60718199007e4ad294ed29d00e54e4e1ac83f0a56b0b3c95a5391832604729c7c54709b94e361bc884b10da11429c5c7450f454e2631b81f2a70f05640f65385839605929c1c13525321fc29c0c5af02714a1645f9284a6d74dac225537f823a4df63fb87c2a6f71ba43258659048d4de60ff928d105a4dde12882ad07364dd61f6844aa60f0b3c01b9306a6e7081c1235371859602929b7c7c710914db63bb8796a6d70c943d653698a8e13929a3c0d308954d0e3c087ac85eb0714082814685e30bd43d082f0a59f0bfc96782a8a66f014c073931785de029298ac6f10f454c46016810f0726091a457c89f115d4c361f6844d08954c2e3ea8072a60f0aa49888072a5e31bcc17b52b581364bc415447f58fea0472959c487090a1d9a958c07324fe4a42957c7810c321eb2956c85310914a7e40d8830a4eb037402082d324e94a763e987df01390f1e41892df26350efe1df875f078d4a5e95a84cc8f7b06bc3de527581124ab2901c0892539245603292749227019494f491180de480a3dcc0670f71243e0d29296920f01949a342a7811a0a9a47fc303255d23f62a1861091f70c3498b48f98a764ac247bc1a5268523ce037933691df069498648e5834a4c1a471c0892629238618392b280e70184039407580c201d20bbc08b02ed09460328250813f022404f42a9811a0aa20bcc08b02f105ee045817a899f019c26744cd80ce133204dc0890135144604785108997019c26544d380ce134a268c06709a10956032825484b3019412c425780ca095a09cc063027104d60318134826f018c09b413380c604ca287c08f0a1d144e0478512813b022404e42ad811a0ab228ac08f0a290aae04682aa91bf241c47b48d1920e2342445c9071115231648388c4906f244c41b47bf91fe1efa451c8ff1145206e47f881a8feb23fc3fa48bf921e4c2a3dbc90f0f6d224648788de90eb243c448487390ea21ca428c87510a120f643a883c917b22fc45e48ad917e22b244fc8bf113d223e45f888e91b723bc46d48d391de234a446c8ef1119231e47788c68f8f24543e348d5922a2352466c915119921a643488e4917321a445c48a590d2229243dc86910f522de45b88e2903b22dc40e458191c2160245ac8e11169205647088148f7724443dd4877922221da40cc91110311d6647e8758915f23ec3ac489b91f21d623e3c8f30eb1181645786048b03226c2c040158f8e00523e1c7c300291efe3df80148f771eec00a47b78f6e005297dc0df00c24bea98dc06526354a46080806325214d9e1c6805702be04b29aec1a326b94c862a39320a6cb1dec3cd5237882248da913c095244d488e04a9222a44b0254912521780ae485a90ec0952439478e03791e2a3d703d48f5426980da09a2164c09505910b0604a82c08587025416142c5812a0b128eec09523b90b1e04a82c689bf01bc26f414780d6051a0a6c06b0299053e035814e810b01a404240a5812202920a5c06b029505260358148a3a7024c8e94185812606120c1c09303050626049818889c301bc27044e380de138a26ec06f09b91ac63bc86b0a3fb12248fe51c980da47229b1c32525c94d8637d87a2a6bf01ac0dc8159028d4bee97d8072a50706e4035815125054d7604580fd031a05da9adc65700654d663958326a59b00e407092cd0fe71f4c48887f302394d5e16c9355909e20ee477883aa6a714c42cb535181c24b329a7c7a30df60f6c123534d8dfe0bca9a5c1110b314d263bd8796a5530c0c071844f066920be954882ea5ef105c8eb52f3835a01941cf92f6a3ef18dc8fb44e580de1392938c7fd10c52196209840890531c643d9480ba5e6202a412c8b710c9109e1868065035a109c4129270901b20344145347861a06b41f79271085a209641288ff10c522664348898900b243c402534581120374169804101354d0e07d8132a683024c0e19334a67f06e406a533d8d661d2a99dc1530b9d4b8609d8116a3cb4b8415651df812a477a3f5c04f23c9094e0328252816f1fac05b533980824af606d92bca6070194981533781ee)) (q (ReplayFast.packedGroup 6 0x25404995171e72405c844908d073e0b4c840826d20ed3e9e42692e892b30f8c492802707c600641ed812d0596025c04880950052024c7a482a12a323e9c8368959125e4e641238953043e3cd2a8cc3e32a2f3ebc0b88948a0db0b3c168819920da09fc8334fa78122024c78782cf05a23eb413f8fa6aa27240c42592e89e77024404982d1059a3cea956c63f0cc53eae04b80930c2a17e27a4c0951f563d240c781931f753d267d58091012a3c5c0c68f48a0f32b3c7d7c09701264fb27a6c091012a024c79a9077059e41e21f3c0c3004e051c1f383e301864ab40138f4d029d29ce4d48601159d0f9e1f392ad004e030c0a3814f018a112c7a68a7307d226a2341c6830ecd3d369b289a90c0254345674f3f88323d32539c15902aa3cfa1f3cfaf0186009c0a78147255a544c539860107cd541e37f841701220254a8342f78df20bdaa8ac2a107ee1b3c4bfc8db10bd0f9e4b989a9083e0f9c4bf5513804e030ca86814e87cf0f9c9b24a73959e287c20f936507ce29ca7d5c091012a024c79c906b03323eaaa88c3a52a221e3a9bbc097012a4ddaa83c34305ed3d3611982f89e7f02440498f4d1e7d4ab60618027029e4ab4a2e50718ede544a7dfc1e92a153d36a838fbf03263d3279fcf3f20e1544e1d287912a231f34486550fa0ea06647a252ad8186009c0a7950d1f5e051c09792832a221074a8592ad0c02543a956c119143e4ab409489f6aa23009c061814f2a1a54444c593cb0c062aeaa88c0270186053c30093cb2a1f17fc4c7550d812e024c2c585faa94b00dca528074a55b1dbc1ae837b255a0e927d7cfaf12f5521620b9484aa17186431c55098122024c84e8f7f031e43327d7c0c3004e053c04b80930b0617ec3008a469e7f3ebc0cc8f3eaa0f06340c78f1caa0b064c7a955038422084c3b355018ece084c20554ff80ca07ec3db53d389024f4aa7ec53d08f619ec26944d18cf61342a7dc101110153e6a408522a9ef023c29d88bea9eb03740718e38a9e707ec11154f1824a0e62a77c1c10806060aa76c0f329d706ec06a54e981e606f406a54e78aaa138aa72c31305ba538e10282c0a9c3432c8ac917503760c5c22f844aa9bf013404254dda38644cc33d91b4a9b719a4a6cd1d90f1d535e2c685c1091a1d9aa61c06b2985535631f8666a9a752cc06a809308155346a1486cea99f1cdca66c7cb1211532ea2091d0a993160c2e754c7a81a132a80acfe50d964052a62c8990029530e03785caa98315543d654bf86020c147ed54bd8c3207c27b1c2ff06023d8a0bbc1ab020205daa5dc7f50fc152e601b809ca96f1bec33754b5808a0472a59c095063a0352a58c6f10dc91fce27787f300e952be3109262a95b03ec0808f0ea9571d942cc54a98f761f4aa53c073294b1f4c3ef88e29103018c44054a3835605dc9808134a9430b3c0ff92f4a93f016c019549d83fa0b4497a549b8ca652663c38766a92f11dc23a9164905f0bfc19a882f25e9525617f81fd059a0aa2a49c1bf021a053aa48c55309c551e62a69478a54706949518136a91f0704201831d089552362019224a91710bc1b38404a8ef07a4a3b54898c7a198aa43c8cd11814b2631e92c8a90b0d0c238479f87ca1e7aa41c23307210f7609483dd072552062c585f6a8ff041c0c1547d8dda1e8aa3dc3e70f3551e624484dea8ef18e423893ad08d551d63ae8596a8e721441bc5471895a167aa37c361081551b62c2859ca8d71cfc371546987ba0e62a33c58528cb12dc2ce546384760e52a30c7890785517e2c1859aa8bb160c2cc545b896e167aa2cc4af0b3d515e20a87a2a8ab0d7c1ca5453882a0e4aa28c51f0bf5513e25b8672a89b217442692eea8971e240a083c2a893192c37154478a3e17d2a22c78902821732a1fc34d08e150ae2c2859695b312543304ac18c9e19340194a578b0a17d24cbd42b15b2265c5608615288a50fc52b5445a8562b644cb8ac128771854a1d46d1811e023436854438e420352a20d24108a550fea15856915b10b5e19782d6a877147c2fc943b0be9501e2bd85ea94af295ca03875d0bea50faa03c7b10f5a0c94a034afd8dfe2be620987a294af2be452b87b10f5a1544573c3250e61295e3bb8afd0ed21d74573878f1206235c52b85f7287f2b044cbc601132d2b9e42f88db285a5094573543d907a0b62a1dc75d0f62070437887a307fa4fc2a12c4b70b2d295e047808d0da21b4ca1687010eaa2b9c3d986fb0f4650941fe8a56a87310742295437856e1b92a1ac64b0ce150ce15b8404a8630d641fb542f840a0b0aa16c08f011a507aa15c603132d50a648288d8a84f0d0c2345425811602341fb54238a9250862ba80d4a83f18fc369541d8f021ed2a0dc065110a4adc93b92bb0016094a98fc08f0a7a22fa073c09101ce0352850d31f0cfd414e1f7842ca047408c0d59052a047408c80d81b32141408e0d881ad036a408a9c4c0f52711414e0d781ad20a550660de80f52665505e03185af11f2481c09c5415a5321f72a09c1990135504632886e2a81f1334a06d32900e9502e7a8916709de45827a8c4eb09da458a74ed40b1d3a03647a8540b81be036c723540986321d0ca03c54b0e615016049861d0c2a0354a01c021030950062c585f4a7ff06fc0868182a7fb17bc8e9474186a61d0414c52fb889e069c97d53fb87aa) (q (ReplayFast.packedGroup 6 0x7cc7cc8fbd1e323fc47d68037061e4af27ccc06b00be0384180926b066e21043ef88e31e22069478649d1819202ec036806b00be00847e78f991fae3c5407094bf0a7200dc4e882cb082e480c0c181f30356069483449d180da3f6c7eb80cb00460b043738fcd059e1b2c4e84e9d819202ec036806b00be104c20781f31d3a3ee47e78f991fae3c5406f81a5297e023c29c803724064af41678fa907fe3f3274ec06b00be3a747d28ff11f8e403c79580e1060206940478539006e4a5274ec06b00d2017c2a08f9b1d3a3f0c7cf8feb1e46069404480372ab53e6e33d830f0a82032c035805f0046023c23d870f0d921b2c1618f9b1e2e3f747dd803701b20694aadc0730faa556a7a6cf4d09ce033406580c9017601bc03680232ba657648c49119230213ac2bb9599143e45f4399918d0a4a1e8c2a0830f0cf6461c23d93890e1e103c36486cb0592451aaecd5a92baf176c2ea95d595e62ad2ae9d18b2ba313b48c24f4d89ce56a406680bb00de01b4035806900be05ac4af89170bb646048259119219a13ac0d2857701be45f48c587330e7e14948c69187061e19ec7a655cfa7161d1c14d4fcb850e3f2aa5dc199297541ceae7907303263d3aae7c199031a3d02ae6c15f2b2d572e3ab87510b6551962c19464ab931aac3c2957cab8f147c37152a3873e0c3495155c58b0a18aaabbc1fb2aed56263bf9588ab8711ec28754038192500a79dc06d00d23afc02f8f0b2b560c3c79d55b380da01a475f806b1cee1e0c3d2877f0f5256acad98ef095e71e04a644a0d93b6283410f8af2ab83212c1bc55bf8c7a1982846d08d0f2539f671b8e511c66063c7274e379c6e38e40c98e7c9c6f06640c68e36ab7b087c33454bba9760272a07c013000a503aaddc7770f3156e637a866e893f127c43b87d2ab6f105c1a48470ab6b1b0455955b3873e28b2ad8c3e923d9093e98487d1049e22fa9c6c357271956be3bd94c8ab5b51cca4455ab80de01a4785867b1df956a63bb8797019a02ec36286c10aed569e4a5893d0baa2502a64c06f00d6532235ac0cd01761ac435a8576ab4b12b428555a387ca47b2ad0c06f00d601a47838e790b563bfaacfc0cd017615daacec2590ffe04e2acdc7a32b33033405d86f70aed565e06480bb03dd56560379182ab2717fc4a255918f46563e00b80230df61bfc123558d90960deaac5c329052d434e1cf90d2ab1301bc036871d0d4d561e218840f08d9561631587b0ab0701b4035844106ce0f22ac0c39f126155fe4aa893d098e2502abec06f00da192435248af8ee222bc9274a1f819a02ec50f557b80da01ac21b83beaaf3132c0038074aaef0c0448a47b98f72094a91fc1ab035a48faabac7610eca0852ab9c2c905860d9cab8c413080d55be23a84e9099555b662685d718c555ae0fd9569861e094aab3c04901ca0212012c01f004a00ac018859ba39e166aab2c50f093a21e444a5563a3fe137aab0c55509bd557e32886eaaabb1e0c3d7555b860a037495d54af8bde498a44bc431295d1c3e288870f116e225aaacc5e902f510b60da83110859555e0d58101027155562c6955389221d9aa8fc109003a0d8c0964dfb82a205226fbc30704b10cc633d808f0d9607fc48a825311c220ac19888690e1d379625e80570ce535f6a20879298a7314c3b486918c324abc9e5945d2a16547c94183b90b0617242cb91e70d221d9a629c76b0eda1dbc3b48d411bee314c6f286150f621eb420e84410e021c8c6be8dfb0b0a1d443a685f70bea05bc28683f312fe1b32629c76d0c02314aa45c40f29155546035806903d20592aa7c06b0292009c06a554d9206230c330554b881e1e8aaa4c71d2a8f1dfc3d655458b061e243b35369a6d2142aaa1c77d07ae1e6aaa0c63f0cc154fe3c184370f6154f62c585f528f2174aa9dd53b118e198c3a687550f1e49441be553b909e24241be95398ea21e3aa9bc5850c6e17dc9f9924aaa6b06eca59553387ca1e62a98c51f0a6954263249508aa5f0d940918396896b1c0c32186cc894b129425a8032aa5b0f7c0418168a753025c04a93a8aa57441c88b86cb223d54a646288eaaa4f18fc3319473a8e6232aa92c965012202541a1823305e1548e31d91daaa4308cc1cc4a478962142a4b2c96512f6180452353e3a7c601d2523cfaf148d545e041829ca2bb45247c082cf22b9259649a91ed12ca41e683c860113515426356866ea4c31dfc930539f883a1eba8a2c097012617e283dc1a3273d287e39f857692cb24d44b2914512e63ebc50f8171012e024400c80950126422c79e82a105a228cc83d86f128ae4dea8a2c965228a18044b29517228a3ebc55d950903d22522a8fc5830c32546e3c085ccaa133ebc49a83e72a12542c54e85d91292546c54551459f5e262ca8f8935012e025404986f1133e0a8484585e72289547e3b7809701221e8c20a896b0a6a125425b8993043e536aa8ec1e908e1546e041816aa6ef1bb49bb55198dea1e8aa8bc6031f5e541e2ff898aa5b308ec33849659f5e27143008964a11b240c42592ee926b24d4a8383e3125541de331906d918e213a17bc417012202541a482f692730f8c1ed812c926b24d41f189389e9b14f479dc713116e1fb24acd31f25b124d61f182cb07ce0064014895908ce118c49289352a2e3cec9a78f4c926b117423389350122) (ReplayFast.packedGroup 6 0x26ae4d583e907aa276c4d78fcf8ede3f3696892389d8701bc036806b00d2017c76a8eb71db23a547368ed71c7e06942d5808f0a72036c9518ed107fa0fec7428ec31f970c1ca7d45d18a5e16c43d185310ad212dc2e84fc780de01ac0348e491c8a16ac71a45d188fe0a3414384e70ba20e2c010801707d204b22e8c5d11f8e1b1a752c2cf05a63a927e4cab314d60cbc4de4fc78716032c0648021002e008c096841b07aa0bc422582c91f871c8c3d74f9f9f3e56bc3634fa585a23b0a7a6c0691dce5684a61863902be2502490c52f0f45247e16792028cd71e0cac145b19f4a222cad48ae100de01b42d884ed1e9a3ef456b8f9b1f3e2a7c3b6878d1206242446187cb0cd61dfc35487010e3a1cd456f45b180d216c448f8f088b633e9444595a915c211fc0358069123e3c1c73b89210b2a3ef456b8f9f153e16b42d895b30f1a01bc0368903118619ac35487670e460d5456d88f50c7e12dc5684fbd898e1a9a7a6c4eb09ce033405d806d2356449474e8f4d0aed3e967d280cd019201bc48f91b30b2e160cae24fa5911611fcad48ae1019a02ec2738577092a01bc48f918109e246d4444888d2716212c484838b0f1a27e43a8837a923f222cad4891f15c13be6481884b2471247e2ec86a795e62a7a23fc06900de11fc72e900700d61a9c31b900502ca13bc7fe924b280614c40378fb11f82247c79046a7911611fc35384e7019a02ecad48ae10aee1acc56b8ef90bb2517454f4ef9ab522b843b5878d12122404446922f09e212542ce85790b06493c54f447f88fe13b4809847f09da13ac44584e71df2033405d806d0aee287c3878ff91fa23d3633d86b315ad3be6273847f09da5174808806f00da01ac03486371fb23e840b2957f0b321d743b087650d521eac7fd83c92b01247e0c7892288ff517448f806900d639345068e6088fb19ec18792bb256e134c008847f08fa4b6c1d0839d1ca31e3457dc7c7120128362d58940923f01a4731806b1c9a222c48f8e511cc216ac31b8a9e923f01a403593848cd7125431d866b0cc22b42445c0690c5a222c5068e61141a18b4445806f00d2247c77e4a0d8c5a576248fd5a92bae283448f888b00d23ac41438f08941b01a44458ee4923f222cad4891f2bae01a47728e9f2b2e057c74f491f842e222c27380cd017601b403485771df2247c3a18296923f139cacc80cd017615dc10b806d00d23d3414c95a90f4601b403786a300d601a4230838b068e28342ed94dd1e1639dc75f891f14fa150418781a503f6074c48a4a0d842e01bc0358afb141a131c3388ab51f331d843ad85ce9e9b01b410b8069052d3be606680bb09ce222c2bb95a900d2008400b8f4d271604b41c584151dca176c77c4f4d911601ac03481cb02d656a41f18921092a3be42ed879309ea223c4854ef9934a07445424921819a032403485970b0616143158f0709d23be245dc4c504a5222e45d888b1e9a139c49084eb09da3e643c989031216230c42588bd0c6a17fc30182872b3e287c3a48fb91f7a0dfc7d2938a9f7b037c036806b00be00ec7de9125226a40ec2928305034a01cc897931f0fa13ef67dd905920ca14942a0867b20be55ac23d850f1126208a7ddc1fb060200ec06f88e500e60e743e887d306f64a3440c82272b7e094a7dcc06d00d6443c8b19173208643bc2928541061e45b47d6c08f121d3ea618693189f33139cacf8921117656a43598afb098e575274eca1f23592486ad495d712412c1630189a492433d3444588bb1d3a139cad480cd017601bc2bb8a1f0e9246dc8b38fa915f60a1c35d90ff1f3200ec037806d22522484070830f00d6416c06580c9034a2394487895f263201cc1cd870b07c60f7c8cb87d1160a4de4506844b056e453a7d4c06f00da44a43a4916700d6416c3c989031216212c45e863511ca180c1ce938b06f63e961c589669d3b139c06680bb0d6615da45dc4e71d3a22ea7cfc78529913e6e2738e9d819a02ecac48576917722ec74e4f99ab9a436274ed5a92bae01bc8da48bb89d613b48d584ed11163d3445d95cd21b922ee27685311f2a036429291bf0a72023c0369133238201ac831805f1176131c33d92a323861eac8cd48bb8c062652445c88b117613b480949d190960dfa45dc88b0d4f01bc80446a38d4e1d6c351488b9e9a139cad480cd017601bc4e88577143e402c44585db0baa517455a488b9d3a01bc3a48fe901c23e643598afb1f3622ec44584f1092a16742ff858515953e6e490806d00de3f54187806b1f3a18d448785ff0a7a1c2c56590030a3e2c127ccc03b00da01bc7ea830f00d63e7402f8793121622f431a81a50c064c243e887d3263e1f7c801809d0a523c8274ec06f1f9527467a684e709d613b4387c0cd017615dc3a48733143e566403689d11fa640047f385411d3a1c3c7ff85292a963c7c04491ef1f320b4c1438fc88e1f01b47e9867b061e150406680bb0aee1cccacc80cb004611ec38786c90d963f8457c82c29d3b01b47e990010cf60c3c2a087330196008c74e8fff08f61c3c36486cb05923f8274ec06d1fa61d247f380e120020c3c39980cb004614a49c58f1f01123e6c1608fe1059e4afc96288e293a31d2439985250a624e2c74e89d1201a3a740658023011e14e47cd82c11fda3c9480a93071fc93e6e06480bb00be008416584170306)))) (q (q (ReplayFast.packedGroup 6 0x27a44d78f7f05a643d24f4c01700460e3c12349af89ce3e7c177883509d611fc1c589af1f92131c576832f13d229f453c86b7043e54ec5424aed94122bb4725c21f06fe391e836866892332464585c30109da149448f8f7f1ea63e441438539121e3d7248fc0e1006e529a444c4ed09d6032c036806b00be008c3d1852f235241648928f510c6e149c070830121ae469c0d286ff0de214cc29c82c31f0e247c8a6483580de20d444491b493b70c1c95f488985de01bc41a85b108fe391c31b90d901be46044458889233e00f4039806b00de416c31b90d9034a037c03691290196032405d805f0fa21f5c40a81d703b60a348b38301089e465c3d59405236e429c98f818f235e14a47c5488980d601bc41a905b0b6211fc1778e470c6e436403691292302125414384f121fe2224461884b051a3eec8b348358b6211fc1778e470c6e139c037806b00d213bc41a95d322f605ac2b484b71f3e25042ec91ed12bd20d617784ef0b6211fc723863700de01ac58590db20ba468c06f81a513b614bc3d18e4b233220d429291b09c9701ac037905d034a037c0368fa9225520d6036806f2256032c064845708961eac1fd91bb22a214f4365883493b7008400b83d50a5e276c3d14b0b8b6215a417784ef0b6211fc7238637111601bc58590d51c960a34a054e4b80de01ac82b81a501be01b489188e507360e7c8c98e4b089a115c0ed87a3102614cc3ea93b51f09392e037806d22460c0406580c900be008c22587ab234a392c3d185270dfe1bc4299919d05863e1429e914b123f00dc48f4e4b80de008400b838b08260fec0968e391356452c1678f84961716c423f82ef1c8e18dc143852f0a4a14c43d18b0b1c953a5619789269617139c23f89af06520e2c1438021002e04b425b8f9f07d21b1c74a89ab1f921764542cb0b065e2a1274ac0cb0046104c17882c91d231c8ca084e8981c201bc03690e11ece00ec16994a69d0b0a7c8e549af871626ba725c7a307160324037806d00d6392caa5845708c251fc8af910d208243147bb9093073e39b606f80372561392e037828d218a3ddc87680df006e4c243e987df11c6027416582d1031e44e420d83ff2125391e03791b3230613bc8d08e3f8c7238ec4904e3da3124704146916e9c77057c010801713b70e2c09642ef88fe16c47a6806f00d601a431b82ef1dc239bc772816b0c32283247dc06f00d21f0647d8f008ba313a476a42ef8b6211fc7a6863701960324037806d00d601a402f8021002e174417789db1dfa39dc75f8e9f1d623bdc0d280471e120a3476c830101c61f043d1838b098a39242948e391e0604b4165920b0826023c29c83d524da112c2278ef0898b0c040fd82d3098938e605d801701491316901809f098a1f8496f82528f8301b40348ebf060201bc77e80cb00be008c29386ff0de214cc78182c31c9214e43e049db88fe16c47a685d105de032c03780690046276c780828d1daa38e43d186ff0de214cc1618e451d4a249c1ef89aa9c7301a40378f01051a3b540368ebd06023ab40fd838b1c7201a40378f01051a3b5405d8021002e04b40528e4505a626aa71cc38b0f4201b403780691d7a01ac73980cb0192008400b920b082651fc0968e8b07aa4bcc2258eee93b718dc06580c900da01ac0348021002e13a475d8e711d323aac77d81fb0b5606941468ed30602038c4ed87a3071638e4905841328fe04b474483d525e6112c7764e39817601a400b8e3905a602947214e398c3226f24edc06900da3aec1808eab0196017c01185270dfe1bc42998ef50586390c29c8ea50082480a3e0cea524050bbe1c6958f0c6e1e8c4ed8287071a032c06480690042005c011812d0b2e0f543b093fd0cde091c171841305de112c72587c111f713a477d47c180da01ac0348e3a8ba316c423f8f4d0c6e222c064801700461494298852f0ba21e8c1c587c11c7209fc71f8e3d096e091c171841328fe23ea71ec021002e04b247dc06929ea032c064806d00d60f542258e4b11f638ee73b8ebf1d3e39247478ecb1c8e3bc271cc88b08fe16c47a685250a6214bc2e887c10f460e2c2b486370196032405d8021002e38ec71e947f1c7e0d4c16f812d019603241ea844b1c72392e037806d00d601a47398ebd1d3639147458ec91dde391e0c793029c7301b4034805f1d823a8c7828e4b1d663a44779830d1c7138fe0348eda9c7b032c05d841306a63b0a71dc5d100da01a4ac54e39811e14e499c48fb80da01ac0348e7b1d823a8c7828e910b560c040d2808f0a7253ea3e0c6372a9623ec3e089db871a26be010801707c604b247dc0690f46118476d45d18a5e14c429285b108fe3d3431b888b019201bc036806b00d20a1c2e8954b0f821e8c22b846128fe3b4476a8eb71db23a547368ed71c7e3a142d5853901b623ea3e0c44d06521f0420b82fa8f8326bc03494f5019601bc035805f00460b0448c89db1c7238f47568e6b1d263abc0d28e3b0a721f0271ec0412556027a71dc1a503b538e6036806906020bfc75a49db80d253d4037806d00d6017c7228e391c8e38d47b181a50a7249b24d7c0cb00d2008c16582c11d4a38ec1668e3c8ba311fc14384e70a5e14c429285b10ad23d3431b806f00d601a40108017051a1e8c1c585d1082604b425b8ec313563e7c7e48fc705a63ab473585ab1d61) (q (ReplayFast.packedGroup 6 0x181ca61806d00d640ec89a90bb0b5e0a1c182891b121e438a262c0e109d6181ca61806b00be247c815905903520a1c29890331e6600ec262491f8a7e017c0d985af123623ea48cc4eb218e0a1c7dc48fb81c20c0445f88810fa2000c039488b8c0e530c35a806d00d6017c47d85b122e244cc83185250a62038418081b3237e222c7ca48fb8c0e530c35a806f00da01ac02f916720b644a43a380e103660c042928531235e3e2c445d4f7006e20d63e880728d6b139c03784ed2b4e1ad454f89ab0c6240240af90da8d6b17542ec83e915c114ce23e82ef0c0e530c27380cd017601bc03595d30a6615dc50f86b509da411c2d489aa8d6b181ca61806f00da01ac8c0904b223246342d7867b0d662aaa299c47d00de574c23f82ef0c0e530c036806b00d2017c2998ff52302412c88c915b0a7e13ac41a81b30b5e0c04070917d123618e445f82930fba19b499b89e91efe0b2c471453380de574c17786072986032c064806d00d601a427784ed22f63fcc8ac9047222a14bc07081b30b520c04940931912820a4c1cd917502d607a4336844b0f46104c4f4447d88fe0bbc30394c300de01b40358069111611f47678ee11d7239bc772853f0b4e13a418081b31dd23b7c29789ab0ad22acc2988e411232032405d8021002e14cc0f69457025914ce48d805f03d229ac19783332406000c440447d911611fc17786072986139c299847d2b4e057c35a85a71356247a35ac06f00d601a44d7447d89ce181ca61806f00d601a476c8efd1cee14fc0d985af1e12246c034806d1d7e01ac73b806f1dfa033405d857700be4e2c50f8e3b1e1656ac74f8aab01c61ad423e8ab48a67222c23f82ef0c0e530c065806f00d601a400b802314f223ec76c8efd1cee16bc542938b0f461bfc37885331f9226f41618a7d1c912a160348f0911f70bbc303888b14f211fc542892111f52a163038a792716181c53c94c3019601bc0358069002e008c5428ed51ce616a43d186ff0de214cc4de8fc9058629f47224a858c0e29e403485a709d2248476980692986032c00b80230f461bfc3788533137a3f241618e4314fb4d3c7524a799c7618e2445c47f05de181ca6184e700de01b4035806900be395c72e8e591c9a3954730853f036616bc18084e91cca396c297888b14d626ac2b48ab30a620ccc1978e3324060a1c0208e529357139c06680bb0aee2a7c39985db2b6a2ad2445d4c3019a02ec0358069111615dcad3938b08c60592445c7a308c618e223fc06908fe222c72c828d1cc9222e23f888b09da404c1468ff4911701bc7f9828d201111fe177847f0652181c27380cd019602ec037806d00d6222c4d595d30e9215dc31c81cb08ca0b7c20982e905da4fcc53c9047222a43cc8a18f7d213600ec0fd830701b24ac4979839b29c129e6036806b0a7e13b482591191efe451c84e81b30b5e022406c8fca9357181ca6184e7019a02ec037806d00d609fc71d8639051a15dc3a186a3135613b48999063238616bc33d8aaa935701bc3a3852500de01b403591bb220244ac82e90db2362150c1878fac9117181ca6184e7019a02ec037806b00d2222c71d8639051a15dc3a189ab1dfa26be7398e9b0b5218c454f49ab80da01bc3518607298601ac034891f1cee3afcad585af1555247e03485a7153e18c4751488b8c0e530c27380cd019602ec037806b00d23b8473785af1dd21d242bb863908ca260c209953727e628fc54d81711d0d11fe037806908fe222c7708ee509d2248476f491982d62832445c06f106a4604277892122f520d627584ed124245f223fc47f05dd1d1e8d184ef236916c627584ed235511fe30384e70f4611fc31c959888ff1e8c06580bb08ce1d1c198c6ff06a50bbe445847f0b620bbc41a833109d613b406580bb00de01ac0348021002e222429787a3123e2464ae9816b0e9226ac1a98415025926ae0108017083204b248cc0cb019202ec036806b08c209fc146910521ba44cc831803b01be069403987d10fae4a3440a81d712320d4c3a191c30cf655aa48cc41305da51fc7ca818f215522268be828d23550cc623f85b105de20d444484ed09d6032c064806d00d6247c31c833121ae45f482c91251ea2037c0d288e506024c641cd919508ae112c3d583fd07f646b4851914d0a8219ec04588bb83fe2452198c47f0b620bbc41a84ed1112247c31c80cb019201bc036806b1176574c86e913320c645c406f81a511ca0c0498c839b2336115c22587ab07f614948e19155237e150419848bb88fe16c4177883509da222448f806d00d6008400b89192056412c821903b07160a1c1809033117638e479982d3135604b245dc06b09da01b481d81fb01be032402f841328fe408404581a326121f4494688bb117d246623f85b105de20d4276891f1116032448c915b218e0e2c14380df034a43bc98487d10fae20b440a81d703b611344d7841328fe425c0c785311ef126be036910f1c72106c7bc83ed031e425c1ff913b060e527248cc47f0b620bbc41a84ed123e222c03680e11232446485d8287034a438c01d80730fae20540eb81db089a113c89089af08260ff471c9087031e3daa4d7c0cb019201b4a3f844b210e0e6c958491f8c6e38ec8c4491985de20d42768525123214c41658b0b123e023c7c8491985de20d42d8856909da11fc71c8919096e) (ReplayFast.packedGroup 6 0x1b475c806b1cde139c2988e4106621494771853908f6092c74b891f01f64fe409a8edd0b4216bc77391f70b0a17ec53e959a849700fc04480fb034a2acc06d87e10fba1ff43df88bf049604ca48fc15f00d223fc2988e41007e01ac73780fb141a3a5c48f81a5156616843f087fd0269283647f833102be046403580690c6e3b940b494c31dce169c4a0491f80d201ac47f8e6f0662057c08c8163141a3b9247fc8ff01b20cc427584ed1efe14c48be48ff82be00e403988ff123e0cc4276806b20960cc427680690662057c08c806b02d2565c31b94c3231216bc4a0491f8fa24a643e9815f00720cc4276811900da01ac034805f02c6245c866904b2232149447b81a501f6461c29c847b123e1eea585c1b30b5e04d248fc24b117d23fe19884eb09da45f2198c15f00d601bc198904711fe01a408c918102d2565c31b94c31c72460a198c8ff123e057c03783311caa395c8b5806f0a623ddc06c803916161f4c0394b0b81b201bc035904100da443401c80210fbe027404f8287032643b484982d1161644e49ec94ef073e457a72bce5511fe057c48f85311cb603ec07080c900de01b402f8e570a4a44ac8d8830126a21f4494c93f9233211749c48e652371395e72d852501f6038401c806f019201cc3e887d325321f7c1438e8906024fe472b8f831ce611749c44e5780de008c04e809f03264b5416582cf1cae41f4a4690e49ce701bc02f8f8d1f1239960d994f69cb7038401c806f00d601cc82e87d30fbe14c4798809f05a60a1c8184e5985a607ec18092751cb211343f0881b25be53cc128837307360faa72cc2d30135395e037806b206243e407d93f89cab28fc0af44678c022512232c32f08a90cc62328467019602ec37b833088cb0a34233806f0196032405d806d00d600843d181f303da4e242b4846505be104c1ea81830896408c895905d22a24f848cc4e3b81b2395247fc06f11fe432c71d90c500de0a3486d4e5583623ea271dc15f00de01ac47f902901f601b485c891f019200849a883010fa220b494c93f921a238ec72a8f4f20e653bc0c190bf07da528272ac15f123e23fc03790cb00d640a407d806d21724d443e8929927f243443ec88470602038405d8017014a0b2c37f8335089a436c036806f2172395414390ae9cab032c06493d907362be42254e3b80de01ac81480fb00da4b3485c41cd839a0cd2585c06f00420c04186830722be53bc89c4a79a6a20c0493447cf8eda16ce3e785b287fb032c06483fd089523fe064806f00d6008447f81a50346069c80e904f14f201ac0af8069023238ec0b2892291ff2c2c47f8e5389ce566a47fc4e7019a02ec5858577123e057c037806d1ca639543a488ff222a44341438e8891ff1d2439980df0072032c064806f00d6017c03987d10fa61f6494c88050fbe211c5598f311eee23dc47f830106720e6c7c1844d08960ff41f68e569cab394c48f8e5502bd395e9ae8f409cab037c01c806f00e61f4c3ef8ab31f1d394e06680bb09ce2c2c2bb891f02be037c01c80170a6214a403987d10fb2211c98b80bb002e394c1a380a49ca71ccc06f803900de01b4034805f052e1cfc7298e55224e44b4182931e9cab037c05d801706024dc419b4e5380de4594047806f00da01ac886904122c243b407d949729fd2c2e48f815f01be00e45858e3fa616204a585c62d123e057c06f80c900de01b4035802103ae06645858f6720e63cc40c18e3b07fa0ffc7c193e11edd38ee037815f123e2c2c0cc87a30a5e3e142778f8a9c7316a44a04b0b8a6228fe08c859e923f057c48f8a3e956706645594aed811a07fc3dd4ab381b60272542c789079128fe034806f02320324010924b147e06147454a3f80d201bc08c924b150a391405d8017014a1bfc559945d153605c457c8a3e956751744c14aaba8ba2502542c06900de01ac73980fb28063a2c0d59383007e4e4253ec0c9004229e61fe818294d71254a3649af8efe55f248fc15f00d201bc0358e73123e26bc74d80fb0232167c2988e4513d300fc06d94ba935f01a4037806b1ce618dc77f85a91df9247e034806f11163bf248dc4b70cde24663b0859c911717542ec95a915c11ef61cf88e48e8b24243c9470f8736244a299c8b90c1d13160fd825088ff0a848e5447d87423b84277917a874313b42748ede85df1db43c8415f88fe0bbc303806b08fa14cc262815f09d613b41d08fa11c7e41621d0c2ef02be11fc23e8533098a13ac27683a10c0e530c387891f1fd91c3e30394c314f2248435ac91f1ea10e86303806d1fb238fc892415f85de11fc23e8533098a181c037806d02be44a47ea84ef14f22484891415f85de11fc23e8533098a181c037806b02be416c7ce84ef14f2248482b415f85de11fc23e8533098a181c037815f1fd238fca05415f860211f407082ef036611fc29984c50c0e530c940931907420e740af85a912820fa41ef8ab524a627b20afc06f200a465c53c86390f46057c22e852f12761ad43a287468d6b1bfc74a895a898b181ca6184e7019a032c06480bb00de01b403585770d6a222c50f84c5200a459c82d9129236e0384180938b0366150c71d90d911ca4c641cd919708ae112c20983fb07fa38e48a790a71f1602340c787bc898b139c4458a1f0c0e530c35a80cd017615dc275938b0e1e38ec48c84c50a7e))) (q (ReplayFast.packedGroup 6 0xb40c14f0b8eee1ec2783c9050f193c161a282fa9e07071c9fa4eff835a479277ec1052621287e2a88a1e9df706cca0b4ef78612414a77ac2ff25693a3e3b18e8e8a671bcc2994ef381e64fba576c04125a91d1e0328aec8b6316c43a34ef1835e5562268c54109a13bbe18b94ec9ddb0404a514ee7807e504a153c309054d23f60da88fc91f3019c47c489183862242559c03f156537ee0dc8dfa8d231e0434843dd882a0f72771c1bd271123de03188f691c703644714ee1881e486a74bc3611d2d3b7e37794489c7b070c71e4889863a222276ec1c327f93b6e36e92269daf0c6c8ee4ed18d661b0c26f4ec59d7e2942761c67b0f713afe045808d28613af62ab831f01a93aee3af84049d6f087c16c4eb59d6a273437789d29d6b1bf43798aea8f3f1af43cf4eb3a85a087ca1e88dc9d5f0d9c1e04ea98d6e56ea751c4310f5d3a7621b955c9d331074aae4e97882210123f4c7e900020034a634e958f021eba747c407081a104c9134e8ba7ca4f7a744d4290f213a1e3b186a49ceb192c37786709ce71cf4a6687929ce31d941e24e6fa4fe01d2734c03925f5399e1b08411080d399623a84ce9cb705349d2816c9cb30b349544e578aa20c7c36f87308f73503c3dc4df783fe37da72ac7810b1618842e44e538c425202260c4c12a0a41d2720c7890b860f1271ec115295d38e60fd830d04a138d62c285f695f7070ca3f4ab58ece4acc555c65500652a7e240938e94fb1a24ab04a1f8dbe53e2284c0f10a1202124d5c20b2445225e0e08403063a0ec4086814f0896498c2c588970f021722445d3e70895206637886570a3a1b8a101c20304d114ce15b82f28a0f2064411405580aa0292231c04f0a0e02121fed20b03d90cc63b5863d2a9a1e3a16ec63d03ef2bec3c7415f8cf655a202fc06d00d6139c0af833105ba07dc44584ed007213ac81d905920c614c41468f332086036402f8a1f20ca19ec143903325aa4b14ab5405f80d601b40fb833102be0b7444584ed207601a4275905920c60a3482185311e66036429780390232017c83086370f460594815828703324bec81984630a66414472c83d707f9017e035806d111613b481d906309d641641469043060214c479980d90232149482f8539011e017c9a887d1117e06bc92594032041222e0358069023239dc2748e711cf614942988e751c6a222c4d594c31cf2169c0358069019200849258a9b0bd2061473349ab80d601a408c863702ca29f4734488ba8ba222c4d5481b8fc2206c1124a798bee148a506c82304a1260e4118252922f178431548918be20612444c3fb24391fe60d280e311011c4e1cd948e8d6b02240478f68849727b42638a0283ef057c08c806b00d2092c0b28aab02be07dc1988069023201ac1258165122e13ac276806d00be130c35a91251112435c7a880df034a29e235ac3310986131c0af81f700d20464035824b02ca245c27682dd00da017c29886b51ea6437485d80d9051a431c9a883010fa24a3445f813104ad1ad608c85332496500a299c069023201ac0b28923098306640c68f4488c701a408c806b02ca0324010954b030624dc491924b128a05c4a87424b88c6092c31b94c303ee0cc427584ed00da44948d488890d69118e0af824b0c6e18b419881f701f614942988463036614fc2d78b0b0a66200a231c33102be00e427682dd00da47048988f93237a38f4044847b26a21f44a7f82872205092e125815f05ba046403580692b52257c0b28e53019202ec231424b89ce057c16e8119019a032405d806b00d215dc125894b02ca13049c5846388c607ca260c33104963e6c7de8ad684970cc40fb84ed049616c42988f9501b2180c9dc424b819a02ec27385770e66057c0fb833109d613b4036874904963d448928e9d26a20c042a0867b0fa22244389424b866207dc2768793121622f4066815f02320324036805f0a62492ca2e862b0ff213042d784c322623e4c12586348ff3057c0fb8331007213b407d811900d601a454f89410f26059448581cb117a18d458586030ff107de0af81f7066216ac16e8119141a38e455a86372986260c925860115352ad6a2e8a9f0bb60fa455a4e3980de01ac4a085cb0c6e3902506c5ab023201bc035806902ca25042e58e410c26283429894031c7139064a595a90bb6257a71cc0691c6e248a506c9410232517a0fbc15f01f60cc403481f71d3e069450684c30a7204d478187fb0a4a1f7c77b8045156614a47244a0d80d2057c08c806b03ee059448b8e9f05ba0cc42738a0d1e1129f60cc8922941b069403680691d7e03ec06680bb00be0a3476c830101c602dc44088150b5e56845068577143e1ccc79d4a0d8196032405d80690c5a075c0c694051d1d247e3b0859883ef0b74198815f09ce247c0fb84632b3507de05d815f066207dc48fc0fb019201a4010862d0c6e530c78381b30a7e16bc58588031172260c30585e1030a3a3c0c985e91c9214a478148ff8eba1d941e443a1819202ec0f642dd80d223fc19882dd07423b9216ec15f00d201ac47f8e6f01f601b475c833109ce033405d85311c8200fc2928ee30a7211ec48f857705ba1fec9fc8a0d1dba06ac7438a7d2b9d0b76044806d00d23ae4065805f0046224c3ef87bb15da14440fd8ec50d923aa416182cb05ba027c06e8ece941b23fc034805f02be) (q (ReplayFast.packedGroup 6 0x156c06a558d8bae2e72ac5c4950a15560e2538596a4eb49d433155818f0a1d9c555c653155550a632a9428aaff161caa6557da44600caab4c49525f553563c28ab48e8b1d1433150f387a243ca8d2d1a50b3951cea3994d4aab711043c191c2a6af0d5c9ab55598af2469aaa9d1cf2a9b129c2ce5537845608e401955338f0e098c32984d50d4950fe1f1943eaa1f20dc43655098b1a526aa82c6530065540638e954929f74eb43a54745918e1d12a7ac2cd29a13fe67fc94d09ca31dbc72854f3853e1c0436754ed8f1a476495654e18a9218aa333c63b0ccd182e05b88b50c15470e1b391c31d5d4dbe10f83570af61dd49b79086a273087c89c54dd86ae1dd446f54db8d8254caa6cc63d11e94d5e10f9356a9a318fc36754cbaa024702a64c21f2a4d4c9e993873c915722ac2284cc98c863322a63d2330aae3c2a7f0c5591fc152fe360936ca9770fa4add54af8d8a4db2a53d3e509c9528e3b68c8e91571f2c43848a9915222ac48288db0f1e1d3436754a181a60c7ca4cce950c561ecaa4bc77f0f5d5236380841d246552062c6901ca89316343b3479987d21e62a1ec32f0e6d50e635e9532a66f10c499b54058f0a5012a14c25f0d49505e0fe87bf10624bd2a09c7872809416637a9058a81f1bd433a540589b21a92a01c78126052a160a08a84a7fb1924a4c53f9865e1f229fad4d10f1d4d5e9ab8378a7e70924941c3570ede0e8a8f4d28323d1031e05c80c70aed4fbe02f893ca7cf4e0c20253e18c9e08b43394cf38bae33ca9dcc6430e061b3a668c76f0eda33429dac407081202549c153a58126025420451f58aae47d25c4c5d70bb62e229c8c58320394e2e5c685d917354e26060862aa7070db41b78032a6bb1e44696c76f0eda34b299bc409080e02543af9336a0a7414c9815351886211aa802d0050a694d3e2bd8d3aa6731af49b65337886248b4204932f863e1eba98bc76d0ede34ea988c0d30c554c1e2028edb0ecd4c0e21887b0a5fb1e1c13186490d5e1a82923c5790eae491a853c787214d4bee2bc8596a5e71a94350855509b93eee37d8fbaa5d7046492a5247a48e167296ac6b70f314b361b38441080d4b1614f92bf86ce110420252bd8efe2ad2892c03306da2ad2799c40f1e664492803d00706fd4ad68ed89030eaa5702958c21f2a76046495192ab892a167a951c21f29b656f493ac75128e549b637d954aa4a31d842cb4c6798ce44ae301912a98cf380c3008c669a272fdc3018d12a0db087c843906d291149063018c0c9b93175c2ed8dc8a44f180c63d52238f0e487632a8766a4374794703860118d547962ff91dd8c0631828e1c9ab080947062058407063a0b0a8ddd1bb237b2fc43008d02a37717fc8dcc60317dd46de6a885ff1a8d30b661585ff185946ce1b39544a3631e442ce8903023256328d7c5d91bd146b637b954aa3532134462837d22f6199a8d3c4950b39469624a912ea34747643c651a1823248e28cfc585284946763018966a333193c1168670a32f1bd432486ab0cdd46563c28766a3270f5482e518384c60f228bdc495023216728b9cd170c062fea8b6c6f915f145ae5f4860319d1459608c924aa2bf1e1c55a51518b0a016c02b859ca273213484347c98f921e3a89ac367081944bea6c9540a25b087c64a512b8bfe3172728c3571ca14176131905ca24f00b4161512588623aea886c4c70bb24432891c17f088a17dc3ae87b0a21b44343c8510f919a2402886c90911a619f2881c1cb2871440631e876b23b543e61ab87730f8d43ce1a68468a1c71e1c1e250e1843e40c681891d0a1b70d5c9758790a1a3162ca2250cb869e4cba85cc1d1169d42be3be86c111d9429e1319322a1471ddc3d6509b8ed61e3a84bc1e90c71424e10f908786ae0de283ec48f2aa541a62a880d4a0bf103c1b3842f080d41763c38eaea0b70ca417944918922196a82cc6490d5619c282bc593030217da829c75f1dc14146220904f8f061ec281dc36729353aee75d87b0a067017c546503186ae4baa814c48f022a47fc29150238a4a15142cb85870b0a148a5c7c5d9171d40862ec878ca03b1e043b350158182148a808d2ef06f60d5c693500f83a22ec2806c7850d51402e3c9890310964bbc1bd83571a5140263aa86d2a00f49443c950058a8a148a801c12125c140065d88fff8bb62e3a7fec1d116493fee1e883be9ff3236446295409fe7041c0964ff1a7e618e26f6c5db0bb237b27f6c41f29953fae02f8a9894d3017c5344fe980be2a527f3c11925dd3f9620e83a29fc3159c06a4fdd8b1a00ca7edd2fd0f213f6646a88e69faf1dbc3c74fd58922148a7e9c4411fa507de321876b03ed3f4e3c187b49f9748c49c94e898aa20c7c7444fc98efe1aa27e3c213040a19c274cc7011d313a2616480310a4512d63b58e8909693ef63b0875b0b913eee25795089f730f0c7d6c1bf021a06127d0c2170ce53e7e07a85769f3b4bac3c94f3388623cca7cdc43f07853e4e2c787669f2349043c74e5589b239527c7ce5b02d53e36a18923d25d13e26263867c9f0f1abc3384f8390a20dea7bec63f11e93be677c91d09eef12ec12186729edf06dc06a4f698d7619c27b3c85b23953d8e02f89ea9ea308dc33a4f4d846e19c27a2c6b90d453cee35d86748417082c18d82c89e671ecc3d8877f1cad3cc605f80bd0592) (ReplayFast.packedGroup 6 0x1a9a3e6d4cd0f1d093e036824f15ae01bc8198ae100be2a3435c86a30f9a2b443b680690e462b6cac5912e8f9b093c56b86af135d093e8198ae110aa292c511894b13f20d5c02f8a8d049e2b4455b81f715b61c1e32586ef095e19ba127d03315c21db45258a23129627e43c7890d10e624243e5835710aa093c48e806d00d24b4c10b821f05320a5c4e387cd06520d1c53a845515be1f24210839f0e6e3b04383890e9297093c4a5885520662b84037806d00d20f7c14c8217047644748c28ad10b5619e43a24ab78af6592c55b4a4b94960f544a54a4b90aa40cc570876d00da01ac034829b077e0ca420e957b0f9229d242ac855144640cc570876d00be2a3435f8ad12072292c4fc503d86b21f1a81cc06d00d60f341af87830789292e8198ae10f1e240c461863d0cc21254480866b149639de4258359248e1f1a42ad03315c21db40358069129621541f183df0f1e27e4481835710960dec08c91ef02c9215642a903315c21db4036806905260ca48198ae100be1e3c54689090d861f2c39e8ade90ab40cc570876d042e017c3c78a8d12061afc461948915a11f361f1894a8b4752248ec9258849f40cc570806f00d6093c4a5876d208e0f541ef8a2313f20d5c2d1811924961f342bd8ab68b47252c035806f208e0f7c4fc83d514460d5c819925315c1093e8198ae10eda21544a583d507be288c4fc8357049e168c3e6811924a51f36819805f151a2b84037806d0b3251643ae876115a20b7456b86b90d49093e42a894b07be27e41ea8a2306ae0f8c53a903300be2a343e68ae10eda247403580691cee436c8389255084604640b2906303961ae47ed8ad701c213241274855929601ac0348169023205ac3e6903315c21db4037806d025227e48f7957b14460d5c91c805f2096212454685a30f8e18ec33c8ad70d721dfc35247cd80da01ac81b894b00d601bc036903920662b843b685a1019a03241ea83df144627e41ab83a710aa1f34425890d06f61e4408c85a7249618ac81e5033a6da1b1481943a386ba107c1d1564d8df20d243a55433882650caa1bc6f3286d592e258942aac2f1bb4b0b55338d7254ca7bbc6ff1eed3a2636f8e88a89f1beca274533882614ca576c0dd15d954c637895309dcf036c77346718dfa19c2b05c4112c1537ee0828dfaa3ab1df48ea424f80ca093a91fc1a3247d1d0618c8740a6f30c1c9bc52ff8f1257f41e2944925fd4a5e33d929702bd53ee0d29608a907209c3eb8073000a094aa21c65309b944b63bb87ad064a3c2a6b4c04b0109359e20c94829ac71dfc39787ae8d57552438e92610d5653ea606d50124c128ce5198c0d0c71357638087349a9710648eb4d3188321e8a694c0f525c9335e11992009467335c60687b103761eb41928a33145e2d9c0f392e499af34a466b875d0b3204a45b34c0d9a963032694c7771ad21d743bf8d631a62359c694909b1206212c3ad924506fe44b410b8d5d1ed31bd47b44d29a2da1be469487a30832335c92292ef10a2243484d4d318eee35a4a218d310ed21d740e5878f12062434425887308ca325437f87a315f210646948cd7248a4bbaa20d4410f1d352e30a8d4aa88707a45b3471f8e3e510ab24c5170be9352e3008d4aac8f0c64a745645887610e406a5351881e4d42b21c69103d218e42a4861f029e05ac03f80d508720cf423752d98c924b62b20c6e51dae1aa2b1fc091012e14d2b1ec093012e17eab1dc5b11e1158e60a185cf2c061732b1bc3c304da0f22b1ac5e92b8557deaf895f6ac6704ec1e25631883e1142b17c78704c64bcab16c94d0bb624fab15c7630eb60f0ab14c25d04291a6634c87668ce3193c11786709f8f3f1c164562786d6498ab12c58d092551263c49448ac470d7ca4d5621876e1d9ab0fc71b0dc90b5615082d4ac3b43dc7c082d1229153562c194d4ac370b34228561989560092b0bc7170dc93e4e3c28f92a277024c04a840aa1df451c8ad82cf1efd120e04b8482a1d307242034f739ee644ec7bc82d121dd3dce87482cd05a63dca874cf5d059e43a2b0ac64305421b4ab09c3130589584615083f0ac1f06fc0a4560d840a0b1ab05c361072521a60df810d028d219e0e092628907120c01947118e2221a4433560981f604d29a7d34f1a89581e18e82c8abf357e46455605878a0f040e28148a5ff01ac0194ef781fa4ebc97f8ef6ac07154c26f5601a1ba3c248b8906311ca44caaffc7872be21d9a9c5c0fb034a22025c4cb89271557f61e295fb82221d9aafccce10542347aafbc7891f2557d61b18365006557c61b495f0abe7071c0b54163827a058aaf8c36b006557be8aa919b07de42aa47dc06511f557b6a97839706c600caaf5c7890b1e0dac3b3525b8f12496aaf4c141077d579e3b283c08fd3019c3f455e58212042c3b355e386d60f02af0c35906ae3492aefc10f0b9d3bfe0ff8efeabbb1bcc90555db8c7e087c8ed87512a4d57662bc9244abaf149c3d155d58eca165aae9c5cf278a1722ae7c05f137144b61bd837f06ae44b2ae6c25d0789571624084e0ab8318fc36655bd92161e4aa11d54924c2110ca1155b588825572ad9d537072156be24a8330ab5715ec3e34f898e063e22ad3c431279556863608796a443488487e54d78ece173ca6b868527bd567e93c9488ab3318743d9532f88864cbc20255978ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x72c31c91751c9a397427b8b189c9f072c870945d09ce2a7c06d809d033a11343168e4f0346076440887df1cbe52e472e4e5f889a036c0ce862d013a51740e5902f1c9e068c0ec88111126398472f91751c99397e73185250a7e58d472f4e61889a036c0ce862d013a51748988e4e9c9b398472685ab163545d6a2e81c70b3216240a451318346076440887df2971393e2738a9f1c9e3ec42768fb49f4706a40d28fa2a25317840c2466d8cda016a421d50324490cd64218334a1c318e476e859888c3118449050db8b561772864c4f7153d415608293c6a09300dc03a502fa8ba05b431c81650b320f4c0e38111029d406e1ae83f2a033070c0c14f2f838e053204ec0f1013920be046808b1e711f960fe82cd105d0dc61838982825f00c401783712565027603481cb0fd618e41f1809d012651dc20793ff15f6432204ec7eb025e0f8c3f2945d02a614c479787eb089a18b480c81a303b620443ef88070fca1494a2e8153025e0f8c0c7809d000605e42f39048a0331fac3f2945d02a604bc1f190188fcb072c3f5812f07c618e42a4850500d21134316905504ea0a3c1a1833d0502406c298839b0a5e129c292954b0fca25940a980d50342076c40887df1e5e40bc80c818f206b010404e501b83961fac09783e30c721414034844d0c5a0a3c81a81db094e14940d381a30fca054c870901aa0ab0f8c03490e108dd40d640992df03961fac1f186390a0a01a414782810a62129c29290db0fca054c87090351c7241523f2c6390a92059c2cc81c70eba1d8408887e527824bcc0a794091d39436e40887df1eca40dc55981531fa104be0e587eb025e432409083e30c7201a4870846f08d609d41a1840f1ff6436a870c5490a5e552c90596450f563a744b250db92ca590a864c3e302cd1e763be83d70f390bae17582e104294316086960ea0cb012c908454d8a9a12242725061a8361334823c00d2067004c48a502796f2074458d4a758dea29d249dc6ef12753e1e3248f869e9b150c38a43a780c601941d349838e8e260a799c2f12ace0a4a770c6150bed3b060aa8ea1820a052a73cc1c502992b865708b058e9a49d2570d2b50f1d016e02d824695bf10441cb4adb8ca6136c3524ad78eca1d7c2e64ad18e6a54a43304ab7a39e165a546c1df086a11ba525c415149529d61a686bb0e95297e42892e894b3163c2e74a55881e102423681b71a51293e1e5924c94970f2c9eb4a3580b6120a517c621280128b62928596944706dc04980f5254928260db81830042039a153d371054d17062e085bb2a05280e030930e93fb06cc2d4960893d714fcab749e181e201a40e493329367025418d80d4935f14e423d84ca933713dc9ca4995858a0b0410986e28fe700e43f9497783664e024b7c47509d2127247bcab3282a23da4b0d0c9218a16bc813494b8dde1afca1a49458de61afc3258f4c9277192c372492d87a655ea3fbc7190e950e761ce886c8b6b1c6437244b5928256a4127893b0b6a24b41ab877512be12d43fb493b8bae257a3fbd593049d1fc637c920a8cd7038403a45b5849e033406485b50c5656a4498866b125a257c3f889368b6b093c2da860900be24b4498893d128a19ac49b87f1295e257a3f8c5d70eda459492b4635823251b22dac05f049e032405d806b00d256a44af892d1262175c3b682ef2a7e19ac481890103ea24ec49b884b245e18d492b92e90c0616d4021811d0fe21fdc94c87d700ea3a8447b8e78923b1944a1b46798c06093a125c777049e092c48585d70f0219e2485cb05049d092e3ae824b2b5249247f548bd883e16e2125c783049518d648588bd03a618d22dac0fb0afe16d2125c24f0c06259c12787690c06243c125806b00d247bc4b7816506ae4baa487c24f0c06248a44fc54103f64a5a25ad2eb24950e7642d85b8849726bc487824f019a03244a5839d0c56092c48e875f1dc21da43bf87911206235c3ae85fb0a1a147c905860312ee26544cd961512c1092e1ce87a9135e092c3bf8783121e252c06480cd0c561e843b4875f0eba032c064802100461bdc37886ff058610140c185fb0a1a14ac25a8357236112d65168a35096a28ba1cec769135e093c125877f0f06243c4a587911206216c3ae889f130e17d42fb891d0a1a1bdc0b7839d0f6610742dc8a551422297c25a8a590de61bbc4d990e1149d261e2ff8603130d252e12785d70cf1227e064802120a6061442ac75d0bea552c37b8f328cf3017c4a58a868b730d641f945ad8c0625ba1cec0cd01961b5c398424b849e26bc487875d13da175c3bf8a030496181c30489f30bea17dc48e850d0dee282425a851f1409092e4d7824f121e27b42eb806f00da0e74894890f0efe092c4f5890f13da26bc12785d70efe280c1ce80cd019201b4898862b2856125442a439d8f0627843bf8a0313da175c3b4806b0b7219e43c689010b5a0e7483045ad8efe280c33c878313c21da444f839d8b5a0e743e3489f8f4a1dfc501867b00d641922dcc78313c21da44fe87a9144616e444f95bc944701bc1cf892d07c645d24fed59507c624b24fcc0df03aa271e96e8074935f1ddc02f8a9912971d74924491d81920084aa58182921f243c3bd93a71fd5243e3c2805f121e4e9c549490f8eba165c9d3849500be12dc1988a9090ab12c419889fc8d4f0f8c0b5424f849e) (q (ReplayFast.packedGroup 6 0x4a8a4a6c2630e46194494b83be91ab2e3446a89030f262534465885113052536330849522bd2356461884b0cc245ec9774103820625345a7410391aa2cdc66b8102929b040c8708bb1129a4bae31f8b6120de1dbc1ab92dd9206240489787c71096412624a9246820743845d8863f16de040c5a7904916c241bc3b792d392062404952d12f24a3125473b5049a1c22ec43bf904904c64a94aa0849524a24ad61e083c5038a57f4aa28148a54b550424a95d4a54724144c152978efe1a8435487b50d72170c2a981c7274549d620b8437284d41260818b4f16de232c46388511212260e977878f02321db4a2e8b9a8207235459b810316c20d7c6b3410391aa2cdc20c8b6f21c22ec431f8efd0cee49d446395410cc6085c02383910206482c5be410386ba1dbc20f878f12062404486885b11ea214c43991cb203611e41d1904905fe07fc0818982a4eb1dbc937c9090f1d4966218846891ab235424a9258a4cb515c5be5259963e4956300942b17492536220905c91ab43845d895411182235431f894d16de0a84369850d163e18045d292118b0a16648f7c5fb15f617d24a6d0e1176225341278b1f0c022e942c2942b0b32129c25c9383257a048c9518b4e9dfb1bfc59b90e117621bc48f78b6f163e3bf424a8bb5129a093c8768bb9254644bc3008b4f0eda2e941b08b9b0b161664095812329a947be77e84950dfe2cdc3788bb521c22ec43bf82a123de43b45dc51efa25e55047fc875111821c0496b91d98f5e10741f84efd8dfe2cdc6068bb721c22ec43bf90ed17723bf49588b4f079a0f6c5b08b7d0ede46c6197878f121224343e588730e6e45d622890e58e024e7a77ed0e1176243b45dc86ff166e3bf49588b4e9dfb1bfc3d090e10efe253412790e504c64f5c1af9175078a0f0411c81c51dfa0522872d0ed177243845d886f1176a18fc3d08b610ede4394aea8390a2eb098c3d08e7f06be49341158239078a0414a8292fea2bf23b42cb51318566483a892c7230d3d43b635b936ca1d31ae414c4c0d8dee093c4a686b31819439610b91daa1c31abc32490918df6499283dc7231d3941be7eb8b60a0930d7c1b08b612c622dba81ac11928b9400eafb80328d571bd43554fc58aae591a476c4e70b062e223bec77d11d93f063c086290f613ede2ab854f28213ed60e190e89f631dfc39186a09f4b57c48af4335866a4c227d1c58506ce06048014a8d951a10dcaae846f03ca1c7a7cbc5830f1205042e74f4ba1464eb49194f018b0651742cb805920a93b7e2c194449d9b5174761c0590b2d39ee37982b7081210143b1811311221ba2336c6512c2d118673d84610cd93a9e41187df15d919d637d86749d4b041c08585f69cff0f349eb4d29812a0c7c6944e7b833219b2735c6ef24dd398e28d84929cc31d74af34e5f811a022c8484adb8f0a50a456d80329cbb1504761449f807a11dc24f8e4f81b201d2723c7310aae1ec271fc31f05912ad62a384e292f71aec73a486ba396107c4354921ac8a1ec240ec0f50c71206e1e8846e8fc71f8c79048139e4a3ed40c78fc48fc73f040c78fb08cdb3d2c0c68f3c8ccf07fc2a0929688c3064c83741dd8f9a1cf20ecc04105a6206c5764155903a1f8a04ec1cb01b602740ce81d902aa113431681dd10221f7c292892108c214bcaa590351026016408c94572416199c353812d162a2c3c588802d06b225ec1be937b0cda212459292d7054250c483d8ecc92f702647b9897b1d4e13b4876497b859e3a9427690e48ccf14bc90594570396036c04e819d03b20554226862d03ba20443ef85252a9640d44098059092a25ec1f1812d162a2c4401692e905820b1c427831f1dbe1b8c4638667164125ee0b5846f025a00b491248a3805a04b2409d54b0232125425b9457279a05ac58a8b1116420d64723837c8b8300dc04d446188c2036c0ce844d0c5a077401b8e3e88c3072c0ce80db02aa027423086a7124911860e581d90c72228c54f86130c3616848f384810a924824037844d0c5a067406d81dd10221f7c40987fd02aa165404e897b08c203e408485c1034a04d22e0d4d71cf511860e58a9f09021524904806f00b2036c0198461034a3972230c48100de01640198a9f23ce15249048ab50b82081ca8f8e6b02d611847274e5d8b4204d40018101013617041038e8305a239fa726c101026925ee02c8107224a498a490c0db02aa072c04e86a7033a2c64451c44d0c5a067406d81dd10261f540aa809d09ce140c27b90490c5a11340ee88131146139c73d8f0921b63c0239cd5e5025905560e581d90c72067406d809d089a18b40ee88110fbe1ce4082805902aa4f141e5812c8e7318e40e3810500d6016408c892108d611bc20a8417081e0ca40968e4d1cba1c0418c933512d625ec4d083590e7223a4425903506f93976237846b081e071c0358e5d02820f9c19e93349cbb55747c74e4d838e01ac2a483410e8655744b24921820a016449084151c9a04b2727c041268a3e9404d4e4d8c72071ca8584371f1d27e6a8182c0938f070420193f083b3036c0ce81d9007e18b422693a103b907660e580db013a40bca2e819d1c9e393401b89f903b2068c0d48fa3218a3eda0ecc0db013a06740e5902f1c9e393401b844d0c5a271c0ec49f9889a39740e5917521c23e5c0d189f89cbb06944fc4e4da8ba) (ReplayFast.packedGroup 6 0xedc1d68f1524fa3c849f29689a71e5a1e27e8f28a4fb02ac05a853709da14e42a08f231e56025c06a831f1e2e07fc128927d00f15a1678d83b31e29527e959949ead07071c0a45681acc63ca2b3fc2cd1e2d278629f89e11e4d59f62d58f24acf70c0c78e4337859a0cdab3cc3b31e3559de2d38f24aceb529c7905673875e3c6a45dc0650fde245444c80130a2920d604688ba84af095c489928d000220d2b38c67b0a824adc96f84cd0026057ab37c2cd11c1278629c8f23012e2782b36c5251e3d59ae2f89214acd30a1478d5667836a06b479385f11e1d4f8e000800b27c54c6698c8f0caaf309b478d54bd84f63c6a284c1c5281a051c00d8f2509da38cc2848f28a81b3c6c44bc15b106338cc333c4ed1e4913460d084d11e224d7c0ac810d029a3c3c0d781ad1e4e3c7422e94bc89a306840d181a9034e3c3c7938f1d10d2524c0ad85a10b8638cc7928f2109da134495b87d52af11346a4985c3112e3c5c434883109a23c54190826d04e60f8c7898f19089607f416683ed25e91346a4985c3112e3c5c790886902b638cc79284ed0b4213443d58f2a89a3199c2688007281959960af8f20acc70a4478d531382b63c6a980c67b08ea150426946878b42170c7688f270aee150c0da931282ef555c98081768d071a1c341566189f229f2b2fc6f9068e5022b2dd09b221e596ab2ec2030539596e31e8680acb3037c0ea50bd882642f2b2bc5c70ecd5186af89460acab162ca234145828a1e242e6565387de0ab2b28c0e3259d529630e93daa41f0364a5250d38022132a85ed20f038210120f0c1e10c7140b681690d32179593e08981829ad303c46b4564baa6e0e528cac5832329416682c8269052d576e06280b90532576c14d53fb82da4fec0b25647879e51529cbc097012a4e5ab21c097012a024c20687650bf558c6150832f10d54b6637d92d89e931becb1849a1934253547a44f3fa3a248c48e548138122025479f44c18982204ab1ad63513261bd4b1856359f5e180c3008569157558c625b963eac2f085c7c3561589624f72b07cabf0c02264a978c091012a4bc2afbc49527b9579e3b086e8abb708cc1a955d5953a18044c255bd881e44eaa92d46f2a49557e04b80952abd56a63b09248ab2b105c2078964ab2715ec87c557b812a024c1b3920ea0e755eca8247e3a0e61f8aac5c6f52a95541649a9504aaf710c41a18964aadf0314061896508953a1e3af8e86aa0f541c4c75529812a024c2209134aa3f063c0eb46a58f0e1a92a82d4d7284e2592a6bc0950126535aa13c417284d1a9613186a50ec60f02432c0950126219249ac09501260f4449a94d7881e1022a37c09501261044a37532591f24c9477854d593b22c0c1508a62a24b1dfc3289124923312dc48c944ea43b1dfc90e4f83aa8244bc46587511f0553363b69476a97300bc2c890198bf640642fa5477a3465502a1bd4371b0251163018c18a86f18042ff8c1a985b30b430186011b554ed620993b505664f9a9dac03303024ed2a1ac095012e4e62a0ac64f045e513aa04c41904660bcaa00c62126854fd61ad811b06f54f5e35c91fca5f34be447153cd8a321b8a9e3c2f712c94e8e2a885f4840307ec1008378a7431dbc9689086a73f1d541bc538190fa22829b8c10317654c3e99489aea5ff0adca455279a4f21982979c63d21f14bae0d89608a5cf1dbca2052d38c4e4f6a951c7210e9525be022896ea0df1e1c1e4505386b23f2e15083f69ecf1bcc77ec6510dc9335e88e904d073e45e2606c6430e064fd2476c1bd036e414a46ac8cd1091123e32887230dc9040e8768bb902063bf46068bb721c22ec43bf8cd7176a1944391941125462cdc4768b7d11aa10643d787ad07d60ea41d78fb70ece3ec4354848f0b761ae426e48ed976a1c8c8708bb1181a2edc08190ed17723bf432886e5053e4a8c59b891d16de1dfc1e883db0f5e2d3c20e8fcb20dd235666b8bb50e4643845d88c0d176e040c8768bb91dfa1944372829f25462cdc48e8b6f089a23541e692d316c23d9c43648d599ae2ed439190e1176230345db810321da2ee432892a3166e24745b78b4f07d6098c7d886b9171a4b9c48187930f1e23b43a688d4a5cf335c5da872321c22ec46068bb7020643b45dc8efd0ca21b9414f92a3166e24745b783591096216c97783f7032a2c7a969c3cd04662d8482d876f25cd4a8e9588b4f079a0f6c5b08b7d252f1dbc932c78f23b324248bdc7cb2399416e20f91cb08a20a7c82d515f909e40d41bd4cd7a1c22ec48768bb90206335c1e883db25d62d3a66bd0e1176243b45dc81031dfa1dfc66b83cd169e576c59b8b4f0c7e2be45b78ea90eda2e6c5a78f010b06173c26c88d49d5318fc969878e99af2df45dc8b6107d61dbc3c787a312061064208885b166e11fc5b74983839218aa081c1031d522ee24a6c5fd27fe174a2f6c48f0bda148a081c103176a25345a7898316c219443bf835f0ece3bf439194110f5e1eb42248fb70bda55143154983929a2d3c77e8103176a1c8c32886e5181a2edc932876f053e1e3c481883710b6472c5b782b724022cdc10b91c6929b040c5da87230ca23bf4372829f21c22ec43bf894d16c241bc1ab92b112062cdc42d82b723b22dba4a6c103176a1c8c3288efd0dca0a7c8708bb125622cdc15b8b6f129a10749c9885d109a))) (q (ReplayFast.packedGroup 6 0x56c0868f0f035a1a6478a810f0222009c0108a1f01aa21143ea9293083a03e40168eff0d3a3c5c1f785e702f53bfe03286c90f4a1d9c36e8efea5cb001c0ad810d1e1e022c18781ad0d323c54032802f021e04440138021143e035442287ef11321f54949841d01f200b479392e51e4617a477883ef1e2e1a7436e86c90ece145423d8f210b8e5aa2972cf0f14f24ade03286c90dbe3bfe77f8f16908b2114793853f0a763c8479188fdad5253e4b2b4845904e3c8442285391e4521162b692b6904f170cb5447d5805e043c08880070fae043478781ad01160c3c34c8f1500ca056c05b80270042287c29b80d511fa3c9c4228827083a00b407a93351e223c6422783390e661f5479085391e464adc33b89db1e2e1b7c34e52b78e6240ce36d8f4d8f4a1d9a47ec53f1e421f5634b968f2ac1056e0108027143e035c9724007821a3c3c34c8f150042009c50f8f2b000e035c06a85470a9215147908f271e4617a4b3b815a8e1f1b2434e8f1682b753f4b5a88fc800f3cac0868f0f035a1a6478a806501160c3cb5096a525764adc00385a102b63c8433d903309a5056e0178021004e287c7f093de800f0434787808b061e06b434c8f1500ca5a943f688b7005e001c793815b0cf65a24790415b861e3d34364967a800f5a9401793d51e423c6c34c8f150cf601940868f0f01160c3c0d692bb0faa4adc3878f2f02b6225c0038e328e1f1a6478a867b021a3c3c045830f035a1c3ab52c10f021a150c2a0853d1e4e3c8479192190a995a863bf96a0acf7043478781ad083a1a6478a810f061e00b4b3d56a18cee3cac0868f0f035a107434c8f150222043c187802d0ece1944b3dc69d1e2e20d4b39c10f021a00bc0108027143e150c2a08f271e423f8490c938e8d3b0b24ab882c28d3359e4088810f005a09a434c8f210d2b1a5434e87668d330444087802d04d20434787830f0d325a84719967b2ce606bcb48c5491e4d59ee07096aeace71a4cb508e331e561504033808b25411a66b5880270042287c06a80d70222043c01682690d263cac2a08067021a3c3c045830f0d324a8694a803b2d191a660138021143e03540d1834f81ea3c42187c2fd069e1a64795802d061e4a843918268a5430c3cb558f19060659ca34cc699061d1a6e3789410869f0c3c1a78f2b0d330c14b57434f8a960c3c17e8021004e00b450f80d50d320b2478b82ff1e325a441a787308d33009c17e8021143e0354187802f003600b49c1869b0d2609a4398834f088259ec78c46938d261a6234dc02f004e008400d938307da0c3c17e80f9005a04442c981151e1a148c7878f23254219dc34d8f2113564c94b4949abaae226ac20652a184d21104ab99134861f008478a830f1e56287c2a592a0ad3f22d430854f98aa21b6ca7c486389fa4e3a215cf11034a0e6c06b80b91e32287c78d83af1e3a5a94227842b10c61f5413696acac430dac0889620acc70c64972565381be01d225fc701097e5a7435154ad89020092347c68f1e514a463d58f1c9cdf49dc6fb44cd9e3e4f4c794400780ea001c2664a1f9e52287cb318e32943f52f478a806503423ca450f8f1d037607140e081c91e223c3478794ad1e4e037c0458e6f2ca63c84948969f240a23bc78d85a1051a2a7c78c8f1f060200f494a569f9e52287c78e81c91e4e071478681c1295a06ec78880df1cde594c79092911e1e022ca5e8f1500ca06843eb93091e265a7c05b52918a8614ec79592911e455a7ea5e8f1506025b02b29ca1f1e3a0704787808b03763c4406f81c91e4e071478694ad1e5252f478a81a10a7e16bc58588fb240a3c643eb93092d8d39be273850309fa3c7c790803d1cde2c2a50fcf29143e5a7a948c48914f9287e9488f0d03723c4406f81c71e4e06842278a1f03b618c47924a1fa5223c340dc8f1101be06fc787808b038e3c9ca5e8f15061a01940d08811101e205496088bf2906594c29f86771e56287c7905291a97a3c541cf830d1e525b149488f1101be1ef49ec96c2ad8f0a0c78956c5900249dca5e8f15073e3ca40d08fa91c720384b61cf132d830a0c78c56bf8e8615dab5ed50305915aee32886df0d41594e05580b5297a3c540d085431e4e071c0e493191e394ece164852307da4eca50fc0ab016a52f478a81a101a2181c29d8f230912153498c81bf1e1e53e450f86c91e2e07fcb2956b981c25ada948c1b9036e4a447865673ace63c72732ce651e3d5adeb408e32ad6b22d444156b384f63c52b58d6a11c655abeb558f18a97b52f47945291a5223c3ab56d3091e255aae1398f1a8bdb52c42f656a98aaa1392b53c1c5029d5a9618183111e323cac07b854b263914062808f28ad4709d423756a184f23c6ab4fcf192d3b0a3478d569b87de05ea007c1b100c60e7cace92bb25b64b7c0078258ab3b0024005959cad330bf418a83171e2a3c740ff839f04b21ffcaab56978ca252c2b4ac5af2d271eac79355fb821e57ea986c2ff059a0cd498692f4ad231a2c794568f89ce035c07880791c654efe9df8f1aad1b3c6c1368f12acd359a47895301a9fa4c04b36d66d1e4522164418885240a49dc09a968b801e094a9fdc06901de0352989c1a7060622fa93ed27d02b23c6a950c301060e3c649508f16a4fb050409d813f24fa03c49fd527d828204fc035839b1e4a4c4c719816d0766) (q (ReplayFast.packedGroup 6 0x57c79594bd1e2a001c78681ab035e3c8418780f9005e034c192831f1e3a3c5c1cf83ef027a13340bd85390bc23c8c395852282bf52f478a80071e1a06ac0d78f21061e19ec2a0815f08b63c64b5c8555073e094478e445b82be06bc79094bd1e2a19ec0038f0d06263c5cb3e969882bf06bc79094bd1e2a19ec0038f0d01f200840138a1f0a12057c06b96b90a02035478c839f0a92151478e8f1b1e4e3c8c22d93752649057e0d78f210a8252f478a80071e1a06ac0458063061e1fb493b855f1e3214540af84d11c65157e0038f0d297a3c5478d81af1e4215040d5830f0116018c3f692770cf609fcab58f128aab06bc7908541000e3c340d5830f011652f478a867b122514260d78f210a8252f478a867b000e3c340d5808b061e0e6c4898501835e3c840038f0d01f200840138a1f01ae03542a485451e4e3bec79144e58a7e5a4a266c1af1e42001c786808b035603e4187967d25b5094618b831d1e323c5cb5c883483eb001c7868021004e287c9d680f71e3a4c741cf8f14835f151c017968728ba13720acc7ff1bed04f640492df03fe0e7c1284007861e03e4017810d021e0444787808b000e04f40d78f2b06320c9418f83231e323c7478b8f152d720fbc03284e502b23c844138f2711fa3c8c778853b2511056600381af1e560c6478c810d1e1e0c9478e831f1e2e0fbcb5c813d01f23c6c79482911c6607d444b815900f23c443e887d7089e201440a81db0bfe05ea0fac007035e3cac1918f15099a0c7c78b80bf06323c6479483251e3a4c6c78d839b021a3c3c1f796b9143e05341438f130fca113422793cb03ea3c42266c007035e3cac1918f1500ca043478783251e3a0c7c78b83ef03fe0c6478c96b9027a034c045830f01f200bc41192df2582201c95d82ad02f614e436484cc89cb001c0d78f2b06463c5418f8f1703fe0c6478c96b9064a3c74069810d1e1e0444087830f0cee1a5c7908eff101a094a0d7c007035e3c6418983151e2e3c54280882309ca19dc4ed44e58a02208c00381af1e320c5478a83131e2e07fcb328007035e3c640868317021e1c04069802f09ca4864a0e4501821a3c3c00381af1e320c5c78e83131e2e0fbc18a8f1503fe04f4069830f01f200bc9608807055a05ec36486cb099b17842918f22835f06bc78a810d1e1e001c1908f1d06363c5c1f780bf143e1334226844f1e224e1c78d44cdad721f94b4641afad7204f400380d3021a3c3c045802f035e3c9c2a184cd1c66145479085090cee140426f4509ad72142228ad6b90cf61426abb9668899b04f4032810d1e1e022c18787ed24ee1334790815f09a3001494a44cd827a0434787808b061e001c0698111021e00bc03b84e712223ca203bc077140619dc01e84cc835f00bc0d785411e42170cb4441afad725adc09e8065021a3c3c045830f2576001c069802f035e3c843339670835f170c27284dd0cee139c03b413d800e034c05f810d1e1e0444087830f005e008401380a9035e06b47938f1d23f25a041908f2b1c663c5409e8f210673199c72e413d8b861452003c0270042287c09e80d5069e0ce47959673021a3c3c0d180070a123c8c19c8f2b004e008450f813d01aa035c34c8f1500ca022c18780f9005e00b405b87ed252622dc41a87151e2e1b249d94007800e3c8409e802f0cee5a1c26f400786723cac0138021143e04f406a80d7000e3c7434c8f15021a3c3c187867b0a821342284c3391e56009c0108a1f027a035406b80071e3a1a6478a810d1e1e0c3c29e85091e4219ec268c0f51e22068c2684509827a0444087802f0a121456272877f0ece1a14794450986723cac29e80270042287c09e80d501ae1a6478a8065021a3c3c045810f061e168490c8f27035e17a4b4f80b689a3022c48990610736142219cc0270042287c09e80d501ae001c78e86991e2a01940868f0f01160444087830f01f200bc01687a70f561d9c79381af09a23c8c29d94f70bd202dc3f687ef107e4a4c45a927711323bc430883ed0b4214541648f17106a4c6c33b839b0e62112c399844d06820ce478c45158d92194428a96a908f63c82268c6db14f112fe1d88f1a827b04f42688f170a6e03040038f1d0d323c540868f0f061e009c2a393630a923c847958f270cf606bc41a413d800e3c7434c8f15021a3c3c088815b1e56151c2a485451e423c9c2fe8f230cf617a4b408e3301c2037c78c8f111e4a169c27684bf1bc2373c09e855f1de5134629b80071e3a0c3c2aa8f1b076213422aac545021a3c3c045830f0a6e1a6478a8065016e4a4c07c802d1e46155416483ed1de25a422aacf230a6e022c18780650fde226436485550bd23c9c2a98f2108f614422aac5370a25001e34c8f1500ca0434787808b021e0c3c07c802d083a06b4003815b0faa4a4c36e85370aaa155c2a887ef1e423c9c79188990bd23bc423d83ef0e1e145236ec7d52526001c0ad810d1e1e06b420e86991e2a022c088810f061e00b442286770d2e3c8477f8f170d3a1b7436486df1e4e3c8c29f85e911753bfe0d6830f01f200bc0ff83ef106a276c0bd85391046178479192c10a461b2415646dd8d3a1b747a64845804e008450f80d50faa4a4c003815b021a3c3c0d6841d0d323c54088810f01f200bc016884525ca3bfc79192b70d3a47ec78b85e12d353bfe017800725ca) (ReplayFast.packedGroup 6 0x3c791808f2d0238cc08983391e42151c03b8f290cee0c4c79244d18226116ca5e8f1506025a0471996b900c2134448a44fd9e3a06c40da81a71e1a3c9c788939b24c247aa266c3392d0e3c82007c3391e421334a5e8a1f06723c8403792a708b60ca428083271e3a151c0898f1506025a0471996b9000e19dc00784e709b213f49f1831b029e01dc3c396672d764852007cf2b1e52140478e83391e4247f4089845b2d7252f478a83010b42003c78684890a8e5a047199483116a1a1a280c3391e42151c03796811c66116ca5e8f15143e52cc78b8f2909fa51e433b852513b63c7c946803d0fa219ac2778f24899b5a1ca3c411386723c840898f2b0a7a3c8ca2e968723f9044e2808f2708b652f478a83012d725a0471984cd06363c7419c8f2100de044c8fc450188b652f478a83012d725a0471984cd06363c7419c8f2100de287c2a1853b1e563c8c19292a6899b0ce47908007143e140426681488a030ce47908007143e49f40a784cd8b863c9c2a184cc89cb19ec2664339867213361288f2a86735a04719845b297a3c5418096b906710cde17f833688b706bc78c442b87aa11ba19ac26d1e261f6442387d1105a0cd478e845b1e1a0ecc215445b8fa220b419a8f1d04da3c4c3ec8847253203040d8842b07360ed41d581370b4216acb3a442ba3923c5c07a8e591e210cd605f826d1e26035c50f83af04d247240fc930d1e2d0c6e78681b126310c4e27684ef1e423c7c2a393d2861f192c33942519e363ca4b598f29035e3c6478d82511e225ae439f8a1f00ca0c0414882871c663c4c0fd8f2527b24c241cd87d10fae20b4946881504a60c4c18786771e3a1eac9868f271e2e04f472b8f2286275ae41928f1d061f069c227863303b5094679280f52d721cfc2a5830f06363c5c3e8882d06263c54191825086375a04719854b00f213bc2768f1f1e421a249e94313800e287c94689db263619dc1cd935f1e1a0e7c78e832508ba1cc43649378861f5a0471980f50e7e152c50f8095063e34a499f806f00be3c347908f250b5601e499489af1e46395c145c6770a4a3992128ca1f00da1a2c4d982710e623c5c78986c9292907d62409660835f5a74794417ba9de3c3a0acd2631e1d04f60d494f6827303dcb3140b59c6602d494880ab016601b47d48f14816b044c50f80b506324cd2089c0070052006401580971e463ca429c8f210d1213f4ab140b59e2238cc78c81130a6e287c06a81391e2a1eac2158f1d089e38cc05580b52af23ca4789868b066a4724b3f41398f7a4a42089c323064a3c543de8f1c800f00bc0d78f21027a3c3c0898115000e14dc2a0853f0a723cac7938f230be240cc2914007827a3c3c0038f0d061e03e40108027143e056479384cd027205ec795845b0aae035407a93411e221fe478c417b835e3c840bd8f150cf60564793813904a213340038f0d061e0084013815f034a50647884139899a05ec78a81af1e42001c786830f02720a2c795867b001e3c7418e8f1713b620ac44393008273034c266817b1e2a056479381af1e42001c78680f901525ae478c81f506320c4c09c8f2b1e2e200433d8e6e851713340bd8f15000e3c3418780f9064a0c7c78e8f1703620e7c995417b800e3c340d78f212cfa0a2c18a8f192d72001c78683211e3a06c418d8f17011a0c3c0bd44cd835e3c84003967d1e190a2e0ac8f2704a206bc79080071e1a00840138a1f2832152478880d5034a03c4719967d035e3c840038f0d061e03e444087e9011e13acb3642518042009c50f80d7266505660ac815ba97a3c520acc1591e22133478c81af1e42056c795867b000e3c341878f1b04a2037c1454251836616bc0af4159899a3c640d78f2102b63cac33d8159000e3c3450f84e504a214041cd839f277e3c720acc1af1e42001c78680f906260c5c78b8f1d073e05644bb44e582b63cac2668f19035e3c840038f0d01f20fb427283171e3a0e7c216927112ed13960d78f2102b63cac33d80071e1a06cc2d7813d1e1e0c3c0108a231e46221447c415b899a3c640038f0d036606bc79085af061e03e418c815b1102116e09e8f0f005e00b4046808f1e2e116c791428b851638ca266d6b904a3001c78681b3035e3c842d7813d1e1e0c3c017802d02be19ec7958251011a023c78b8f23063e116e2a886df059206042914251800e3c3418781b3035e3c842d7817b81f222020afd41b208e134a09ec13d02be3cac0108027143e0c640bd80f701a905ee0af854b1e5504f60af8f2b0a963c64b5c80071e1a06ac187808b00c609443f788b90fce4b04a5e8f1502f63c6c1cf8f1d073604f40af8f2b0f563c9c22d8f17297a3c540ff81af1e42001c78685af02be3cac0d5830f005e287c30885e10bd23c8c29186c90dae0ab41f6844b08ae1e8a22dc1af1e42001c786815f1e563c640bd94bd1e2a0e7c78e87ab1e4e16bcb5c81ab061e022c03182510fde22e401786110bc217a479186df0a4509460038f0d297a3c540bd839f1e3a057c79581af09ca3c820bdcf19027a52f478a81af1e42001c7868021004e287c0bd8f1d04a214dc4f080d501ea38cc4728f1084a33c640bd8f1d2d72057c79580071e1a06ac04581af1e420c3c07c969525b505ee09e96b9297a3c5426680071e1a00840138a1f0a6e035407880f51c661ef4788413dad72)))) (q (q (ReplayFast.packedGroup 6 0x377413192b11a06133c5d243f383ce1dbc6a2876d1bba11046c085131a060fcc436884b097d0fce0f384a50ede351474e8dab088236043a8841d0aaa0fcc229819118ad15560f384a50ede351474e8dab0a26340c2208d81083a217442d884d10da4bbc229819b18ad14de14f83f083cf1db425292af0a6e33e43b78d390ed21ebc3d6861f079a2e6454e8a9b0c3a111c06a807f03ce04a40b64537894a4abc3b68b99094a4abc3b6876f1a721da43d787ad0c3e2a7454d861d088e03540f3807f07aa14dc08c816c8a6f1dbc3b684a5255e34e41ea87690f5a187c54e8a9b0c3a1ebc22380d500fe10dc6d2876b1bc24bf46ef8263083a1d441bd884b10da11441948293042e54ea28ac4d90a13098c7a244cf86be0f3c92d44cda2f245241f7909e897f40d497744a58e02133425f872f0e5a1c7425284cf1c06142455d876f1a8a1db46ee824f0ea21d34224843701aa36ac28a8329065e32d40598dff0142144c6819527042e0bc414f86cf11b6457a28ac76f1a8a10dc6d5841d11561cda284c4cd097e1c7425284cf1c061dbc6a287010e9a142428a873711d2235c367829f1d2e36041508d4b196914563b48513196a14041978daa8a2710641198e7e8a1312fc38e84a5099e1c0468187350eda37743a887cb22bd140620a835f14960f2c976846889fb160c2e444d1886e4f2a267c691099e1cb4397876d0ede34e454d8a9d1b4a10dca9f861f01aa13440f584e581ee11ba268c76d0ede0f4469c44cf8e5e1c043b6876f0ed21cd44788873099e1344881950a89a334e454d8a9d0892565a267c7b12796187c54d8a9d2b2d12fe3b6876b097d13363b6876b0e4612fe70086911bc112966298e0488b700bc00f812c876f025c036832320d1003e0078f7b1ebe0b347ba43ad8386498a1bbc3672c4d0d3e259805c86931d743b283c28673131c8a14335869211a218dc63d15a10c4ea529420855b1254a3b428b86b2087c82982a11d6e064c1be42578b065092129d35506f109463818734847f1d5431d84b7289e0ddc2ce41db8dfa19ca0d7c6ef057e12949de417b901605e20adc0330cb20afc0a741598256454403b414f8a3e4f0209ec23f02560e5a09bd553006504ce29a811381d6029205ac7630eb60f02059c6fd046e3e1a03cc32529d5004e0838184801f003c89e82d121e1003e16982cf21d5001e18c874306a5001620a8a4e8007056c78d800306023c641468f288007003c07a80052d0201e47918f11016a3c840098f0d1c66001c78a80030fa24a64946968723fa51e42d086772d1623ba03cc0131e1a5a0429e853b00f1000e78880071e2a004c78696811c66003c00280b51e42035c03981132d0e000c78f91e7153e19dc2d09483240a23ba003d68d2d0238cc0d78f190166003c06b80bf143e4c243e887d9105a211c0998f171cb2001c78e41338166001405a8f210d1e4722059c005073604cc78a80b300263c3400780d72d024a047194133873602d479080b300263c3400780d72d0238ccabc8f1326121f4494c81370b424c8479440b580263c3400796810a8214fc07a80799e5602d4793407786c22b7a002c0790009001e0fe930c800b01dc0028f15000e003c06b96811c6601849504007800e0234045817b1e2d001603b80131e1a003c06b96811c6604cc22680050fae04f440a8f11034a596430181da800b003c06b96811c6601cc03c8001000904f622e8f1a826701dc099800500f3003c0098f0d034a0d3a002c1af1e32004c786800f01ae0304b408e3300c222fc95d929511f61f4496f80050b4201e412984e7098e19dc2718f208267004c786800f01ae5a04719808d011602b478b8f0f0e264a02089d6811c6600f400780d72d0201cc719407780263c7400780d72d0238cca5e831b1e2900d6099927f2611004e00780f700ee004c79085bf0b8e3c9408987d11e52003c06b80bb01725a04719800700f24c2403983131e2600d426d9242822722c403b80131e42170c7938f251e32044c78a83012d0238cc2d0800f01ae018407a8f11035218c409e8f230c1e18342a196870bc23caca3c87232429004e78c81131e2a0c0403b85a1029e1f4443e928d02b213941298013099d0566b408830829f5a04719800f01ae3c9427680788227001c50f81132cf2051a089c077001e02fc0a081131e4216fc2e3925f0d1e09a2089c00f01ae5a0471981130fa24c24b46411380ee3c642d0800f01ae5a04719887d1e36225c13689af1e4a3c4c791930905160cd203bc007143e053cb4280771e4213940898f1906025a0471980771e42001c50f814f029249f400780d7281a1ee2089c007143e053c08984bf1e39044e0078007143e053c1cd80d72d0238cc0898f15061a4f6478982831e51044e0038a1f2cf2053a03bc007143e053c0a4927d0736003c06b80c12d0238cc07a80f71e2205b478c83b307620edc1d68f151e3a529c18081a70cee095a007c25106723c84b408e3308b65ae40ac867723ce3c7c01e800f26162252007c4cd06723c842a381590cee137c239800f1e463cac50f806f00ee13f4a598f170d96044c2884159801e3c8c79583391e42151c50f806f099a01dc27e94b31e2e1b2ca5e8f1503fe044c22d8301000e276c41192c111260ab41f685130bc205cc0ac4077801e3c8c04784d108b652f478a83012d72) (q (ReplayFast.packedGroup 6 0x339c5f4817119b52b7e3bd85831e0119c63d082370d763cec3388adea4eb263c348901b24ea486a947c1c3030d49f691c923d202d3c069b28f010b99216620f8859202d49d635b93489dbf160c76f44df8f02120481984de9dbf165c7cb92911dbd263e947927d06b240d480d898f0c06494c30083f2931f4a3c81a927d1ffa017c93a83590d224a9c4c78c0724a61dac63284a5163d4a9e947903524fa4bbc428890d1ffa176c3c94ffda0363ff430193a70bfe30ea951cc63254318046ff4ffda51e49f41ac90350d22406c2c1925307e618047fe5293987a18046e552918902580a947c691203610648dd52898d663d7a940d5f100661964aa2497f8e4655744bf8f66873b0e74229527f8232519293ed01b08261a44a1b4adf8a622b7a93ac76f06ba494a938cc110c02353a931c1bb0ff14976669860117c9051630d8144a4b302441784baf975e18045945243962248b63008b4ca457009c09652239b1618046125219982618046b551eb986e18046da51e98c022ffa8d1c7272821457e06295f122bd465e11482350065457e3c4928f28c145460dd8fc0903b20740f68638a287160ca8d513d8322114a891c117155542263b5965aa103180c60e506b9b2a180c612501b8826440a80bc41f20353a0eb27922b03052396844906b2102405c4728e82a21b343c5f981d119d5440e2c586211ca61e049ff85cca1e3028c09650eb83821fe2868c27704160bc2834c77b26ca3c042e7430d861a0c248834f319e620bc278dcf1b176941965db8b8503a22c9a79dc2371e75418635d8237281d411e3af87652d7940ce31394c0821f043cb53502f8ec61d7c3b29503041638fc35050298e4652c27fed249187916ce3b6857b0c1216ca7eec121024e00ca7d2c13b1f493f4e9d2922c9e47068c791407981ea01e238ac3e30e293ee628d94b89cf7104c73d4fb183d240ba7afcf5f24c13d460678f509ccb14e4ae14b5581ee3992405c6ff16a91fce034880a83cf18b40f343bb87761fca09ec4190279001e07b80069f53054c8324f9b87a249d27c8c6511f6139ae3258e6a9c9f00dc72749eb8b4e27aa2dac6ed0b693e1e37793bc9d9b1e04969482f811220ba0dfc5831d99062e0df818a8feb03ec3fa4f7b86d657f277bc76d22190b763b582dc835b06b477b4f5fab1254027a8c43929413d3620793369e8b18948914f2b86d2488a2f9c5f320513ca6b2e829a9e4f015c9214f25a78a50740a54f2381b6547a790c12d00b250aa726c1ab1c99077e0ef846e82c305846b445c1859e170278fc31f0dbe50ba738c75d1ce13c76aa4883124c13c6e7fe8b829e3304a4a2e470986561c2439b4f178e024bf278ac3d114053c4e481885b2035174e2c185d29e231ddca6d4f0f8e3a3a72786c62327b5344e0b785fa8f9b1f34689426584ca085277fc63b0cc13bee0a481052695347e25185969a130984131873097ef1e0c966836708823ee23e6c7cd0c2a34243008bf69a3b533c3c74cef8c92513a5aac4af0d7e3d42422c6bf1089281e1318ffa89fb13643c284fc940b50ac2928a568f9b18e43e68cef03d22d523e6c5690f9a18e440e8a05140e01e468e90a31a3d34765038a05103a18e403c87ad0ed23e4468e40798a9601e268ed1030c711f3668e8f0b0f621ecc68f87690e021f3254dca9b0b2d3bce2c3845b2a993bc625b9196866b105c19a4e6f8ed60cc424a909b120639dc4804e658a965afa72ec7850b9d395e31285f90bea07043ae87b49c67035431187290bf217d49f8875d0ec24c0c7e987b5291e1baa694c7832c09314e328865505912b7e17d82f1082638fa568c52527ed2a7624a84b72a8231ca54dd1e90c7129e62e781052ba5293e15f821486fb0d641be4a23864209a21b8c1ff06e1287e1f091ec8a0310dc2804a03907e1ec24f0c42f06ce512a4edc431107e4c0a4d9c62121a10c3e377830e92ff107429b4977881e4962489c35d11e923f6310965491f71dac3e6c7cd0e6923e610f88c310964e7c33148f1829e1d84a2848ef8a1a295a1ecc3d926c90bbe2eb82ee91771254a6648b9834a075a45bc45b0cb648a400e812c8eb318f43b887589163161428f91ef0b3922ae28f91ee9133192c0a786fb061e54c402982e50225225eb228fc10e3d22163bf861d0e5a1eb2422c4af0ce920fe23584691f8a1eba41ad3e509b920c619093b0905702fc9f548278d6e1df2406c7191d39202e0769534901314fc31885a7099617769c085dc8fff1dfc3d847f9a6d61ec2055c87f0fa6132c05580748fe70714190844a8fdf03f43f947e98172030c0f947e584ba496a3eac2a127711ef60858fdc8f735a8c7fd471583ca4972389c3d504c210ccaf4470f87be04a42cc87650b0e1624b2543f18d9e25fc1f846dd86be588cabe46d7820e06dc0c24699a7ca138234bc7191d291a3e374852d05f11a1e37895c68ce7468c334466b80620b04163831f1031199e28f93ba8c2319640a7460d880638f22fec1c924c1171e37982b708260be22dfc7190f5d0cfe19f92a28abf04fc1b38f9a8aab1064af644cf8972167225fc41528d10f3e20a8a4b00ae293a092c35f079e04941ca44a58b0651747cb8597024e048426d8fa487e70fcc3b581e71c021dbc6a2876d1bba098c08183d52bd10fce0f383f3196a1dac70084a50ede351497e8dff0eda) (ReplayFast.packedGroup 6 0x29a492981190f1e2434439806b00d24e1422a530d8b5a07cc02f8a1507be3d8c986821727414c360f9805f0b5a28541ef8f6306ae1dbc9298a47823224624f9c06f00d2291a4b3c06f00d256922d6c1f307be0fa42d69471023222742b1890b0ede1e3c481884b247227cc4b35043892a50aa7e6c5af2085243e85d839f205502a605480748b5b158c2d6824e874308cc14941f38742158c4878fcd019202ec035806903e605aa4f9c60113e52b2e3008aca9f9b158c1d0ca6923da3fac02f806f00da01ac7e683bf083a4c341d08f97150e1db40e59440a63324143c743a187424c36035806926193f3603580691f9a4c360b593ee9f9b032405d81ed00be2854035806902d204648f68feb0ede04a47e68f62a61716ac88c45d19da6174476c52ed8ed60772735c6f91a6129be2588e6a94d34bb453485ff14dd29a644e8a68a61301bc03693018ca21c8c7e452ed849e158c53452e58d0e1d84a23483d88224eaa145c8c111964b5c41e885105154b7e2c291d293b7103c21893a513b54b6e1f192da94331db43b78a18a5b701a4035816887bb04a4a5583dca5a732ac2ec8ca693f31b8c374831f13f14ae618e9046a56f0d741ac8cd4a54f5234228491b8df6246a382c7050e694a56af285951e4d173e3c084df0b9d4a462248fc0912f225cb228e94a4eb11042df4f6f81263dba8f2c83d05a93d0e044808f1e85460e2098404a2d31e242e78f990eca400a7b8c08d0112023c7b85003a892400a891c5ab0b5245a2834c0670a824ae280dc7671fcf164c2c880329f8b1d848914fb78f6201e431c477d8d7a1df27d2c7a108824afca7987ae9d7b1e3c48188d71a3a0b343674e318e0623ea606c76b1819076e32581da9bfb17645d042a99bfa131c71841ff83fe0c1c1544e858de6196415a86e49d071064a904c6b830a103254eced724e60f024d4c1810b26045a4d1c0951d7925fe0708061060a150494a48e7817a03442bb48dd8cae19647ee48d5aa261e32464d02314ad22be363918a911f1ebc7e287b090df481c726483f97122e5a405d53f086e0f2c41f473d9f6e18aa0edc23703b5182615a86592c5113ce3c186150f610d16442878704c60f5499183c50892111c09d80d5232e0d1403f8292839f0ad410a407380e615a40e7439d8a3e1a6a0e7cc7d073a31cc2798c770c7a10645fd81cf044201cc2098c25131e315463b862d06b2269c2b18c47098e18244608849203618be51f92ee8c131dc446687c70d0215ec2be857f29fe1812279c1cf042e01cc4d289a9131e22143bf862f0c12230c47485630ad61cf439a83290e02551c3d784f30c3e52cc29882f08eb3111c6b1462f8efe0e746398073134a26a43d0863b0c7e31ec39195470f5e1b9430f831d2b2d18260398885073a31cc20c8bfb134a26a42098c25131e31542b1856b0cc2125427987010e5e1cd406a88e911ce187c73b87ff0eea112460844f38efe2214aa387af0c3e165c06a87610eca0c84261c8350d51073e1ce8c7308322fec2098c2506b24ba4ad6884f109231dc46392d7039e198a1cec4b70826309420c8bfb131e31543d080b3046e202c79d8c77289e24641878c4718fa1dc431d811918f64bbc46a8f8883a750943b0944e80e701cc8cf921a80e7486c20b8c37082630940e988dd119631cc2c28073083a107c60887832aba1ec43808625073a31ecae0850d0bf64ffcb2791831d050e764588723203501ce2098073082e30dc612841917f6130c0b7839c89871614a288c7b153a50aa227c5d50af61824457423f9192223c8e241d390a231ac2098c25083247949258fe717f5073e20c8bfb082630941ac8417186e1e8431d863f18f625fc39186e51d0a3042039c98f18aa073c63b877100e621b4425887308322fec2098c2506b226944d481d318c215ec3ac88f518e618ec11f8f77282a473a0e9c98f18aa073c63b877100e621bc468886d109621cc20c8bfb082630941ac89a3134e22748cf8c4718e6131c31e87590d0215f42bf92ef25d20804021937e839f01cc438886d109631ac20c8bfb082630940598c7309e631f431792ef0442073a039cc6b00e602cc279841917f6105c61b8413184a31cc63e8b290c5e085c110906925de04642ff8c610b0a3ee4267859d089e11440e7885f03a5113e4d289a9083a107c60882632be23e9483741d38652113c2dc939302de0a7c2fd852d05e1073e20b8c370232263c62a87cb111a074c0e789a3134e47943198585113a1cf42ce8c470656125427884f509864a52834c41917f631cc2098c25082e30dc63e862f042e213c42487cb25ae47942c2873d0652113c2dc939302de0a7c2fd82f10a5a50aa317c35906f2213c8f288c70f96549c331873518f618ec380868689e726a43d0928880e731dc834921b08322fec2098c2525de22746238c6b0c5e18cc424922f109e105c61b81d31346269c20c8bfb131e3154263924f0afa15fc039919f18e501ce44688c7291213cc10e8221295201ca834c1192496486a80dcc77092a12dcadf8c72931f406c348898f20d2486a338c7a10ce1220606e8880a0d3104c20c9275025d19c61a382370d7625ec338874a9e031804685412fa69204bc9484adf8c0634421ecc6011a0904be1ec877b0b064f748348adf025e3c02948c58328ba4f748348adf08b63c0627c960299b7))) (q (ReplayFast.packedGroup 6 0x508a7c4c0172be93da600b95969ec7005caf84f15802e3f82777c0172a6d38ee00b93829c67005c95e4af3802e54d2565c01729d12a9600b94b29533005ca694a97802e3bba073c01701cd2a5600b94189527005c8fc4a91802e4eb21a0c01706812a1e00b91e081ab005c06a4571802e15c2019c017006529a600b91ce94bf11049e5493d802e1ddc30c893c9477195ca404a1986c20f7c6b34a1594be232a508d23d2125199e00b871926ee147c3338a051cae0ac42b68e32940b1bdc38c851f0cce1a1c4ca875b063a16fa4f9d1fd0d511fde38c861508e21fdc414875d0f0616d4a478ee093db180c5f549e58c7a1dc4acf495b876239e22fcd3f10bf120163c1895a82f30d7480b841f20e248fc2298101032205e44028604938f005c3bf8885124126f63af876306c616fc91285b493730b2471f831d0f5d26963289640930f107c9c6495f8de23a424a0c9412559256e00b84371e29255e9588ca48a031e0c280494f84c63e424a0d1e51195202e00b878310151bae32887230dd524f67db92ae92731dfc7e149318c7a49e2496c7630f561b92491c0510b39247648e840328a12476378851f0f561b9a42ad4470ec22152485c8e92879215628f814f138e17e23fbc6150ec21d6c2fa86db08e1056e00b94510302056a353c6f315f119e622091928c271ddc25a4503802e4d6a25fc615140912d600b86151f563edc238411f823e11aa257c723123911c630a87ac88d7005cad9446787f61b9a22ec017045654dc32b901a87cb110c1d0c72b0f5d093e378954a84971bb43fb41f390aa4c0a065c7af0eb61a1a064c3e308dd02ee28f94470bf2164c0c1406f8d7a52ea036c6210b9901ae391954680bf005c0488033239e560a01ac0e10069008eafd8148802f005c0f983e523da005a010c6431f11005e01189230cf2008c00b89232986184c2334017802e0084011805f025a51c49f7405fa072008c02f895e80d311d424e405f804607cc037834d065228640ee895a8047032c579805f004601bc0f9828d06860a0c0358069097e0322034c11900d101ae03781f30686032c1278af300be008c2ed85d707ba27b44de8a8725621afc55240698496240c42580170176029412781f300da01ac0348129125a286422e83a1086245dc88c8ee5209638ec7bf445da4ae46721d0ca1124722792125c1f3125a255a02fc06f00460a34498890a804707cc1ee805f00de07cc0368069002e008c1a183e3048e0a6202fc06f03e601b4035806907c61a9c22f83bf13e6017c66b8a14819b07a423540cb874224c2037c0cd00de07cc036806907c60a6a037c0cd08ba032c034806d052e01bc285958f004612bc125805a88bb033406581f300da01a414b829b042e0f4402f8feb1ec628548188af312790e861f181f2819b0e8422e81f3019a02ec35f83e30d7624c42bb445d8196008400b845c8743032c0108017074211760968af3096a2504281859e8743032c0f9806d00d2005c01183a112720a4c12384172b210e8696d81f2819711740f9841507b611c431b94c30f4607a400b80bb074202940658023129e14bca158987058626e456589a4937324f487795ce929f158c22ec94f03e61054127959b0a0611724c3c1f30de2515a4a7c1f300da01a41ed829a8497482c0f940c995e601ac034894f02d2092c064494180d207cc7d893ee927b24f42ec8940927307cc01080171271259ea55839288bb50ac4c3416583ee0e5a064c1f3019a0324035806902ca492c22e958492af28643c64955a9560e5a4a7d55103e524de1508ff8874307cc036806906860e82498c1f300d601a40f4816a924f1c0ca1e45cf811e022c80f41f78eca16720f9c1f727de07cc2e781f70d7225522e7c1f700de01a4ad293ee83e7173c9b681f3124d173e0f985cf124f07dc4af45cf8d8a07dc9f741f383ee4fbc0f981f712ce1afc4a741f38c7a426c48188c303e6173a47dc41f2c36472a2e7c1f700de01a49f7895b0d862b6428541f394d207cc84d890d10e6240c42d88c30f1607dca4482170b9e0fac9768329065e23ec381892712ae24c420c85330de6416c49b45cf83ee4fbc53481f30ed6077419783cd0ac607dc02f84b50b9e1bfc7fe87a28b9f249c0fbc1f307aa07da2d6c76b261907de0f9805f0b5a07dc1f48a9883ef07cc2d69309152e017c2d68a15019601a401181f70d76173c11b834720b1173e54b85ad00be28540fb86bb0dea26e42e787f71529173e0fb86bb00d201b414b8217210e2124818805f00de01ac51d8f992b9256e4549864321f215e42e74a3b80be2a1c2eb8569049d26e60f985ad00be285454b81f714d2032c064806f00d60084011832904fe25ec7b482c30ec61d6c4dc886d120611448e8841d083e28ec7cc8c6b0f622a1c30a85d7049d26e62d6805f142a2a5c0fb884b148e48e20fbc3570e661dbc02f806d00d22a443c793a12562240c10b89b910960d1c14b86b315264c740fb8fe8a63b1dbc534878f1206216c9d0821700be1b242998a3b083e472c3e4965125cd07de897904903ed4c363818d1c952f16b40f98a9726130f7c7b14a9780be16b450a876f152e4c34548878f12121f2c3c5806d00d20d5c5708217263a0ca414b86c70e6a1c043c7890310962404037806d26123f247f4863b225e41243e3531d80be16b450a876f06ae) (q (ReplayFast.packedGroup 6 0x4d2e2a388349df70f041e281c51df54d060838188a67f54fc2ab8e9ca66f240c48084ad1ced4cae5db85d7174102060408298a1df050c877531d8c324672986c12300654c263008e0ca597180470441eb83d613961e884e4a387470c626528386ce110482883c90c3e43140a4840d005a55ca6c1c6011b05470e3008dde8dbb1e1c13183d52006049436e515f985e18046d6505d964218045d3500386d658ca6e2d0c507912fde397872d01a9142621b8dc489af10bc1e8905c88bb1e0c220845d17ed020626b953304c61e1c03e80811ec60f041e28447279d135e26b872d0a110fc620e83f09ffb04141e24f5f842e04641be4ea59ef65812737c2632825049611c81249bb73d8c8014dd989b23e5a2c6c58d1ff937561f1951c9ba34684a2e4dcd90a64a0a54dc58315365172064c1e90191329e28f9022988b06449734c438252492a0a7c651029d1c9e19788e08e4b1c9439380d493e727cca084c3faa060b1a600c367038e070c4d583c897a73eb41e44a8f8c4a3c2c0e08e3483c3187c0f0473daa9217f439e4a8b88364eaa4c0c6f71ebd255e31e8e6e8fef1fdc30a88c890170a84a6842ad855a568c61f82ad1016260454589570c06376c97b8ca692af0ab461f880b13022a2c30089571ba6185484b8b9692af180475290970c2a255a545cc4717d61dbc1ab878f2562240c5e9884b24161bcc621863f225e412447a4981901630fc15683dd28ae26043788b190c0618046ed8dd71b961dbc821912e93030ab44c08c450c020ab41ee8b8a93030ab41ee8b18901730fc156880b13024bdc5458603194e376a4c0c9812a7e202c30a8a8b0c02374c4abccf525ee255a545c9811016311c5f58f9b25622f4a4c0cd37188a4c82405c41513022a2c3018d37151e202a545c9810c021054600953f101618545454c01a8ae4af49904981882a26044058c009b8b1e0c1e98a029b47391c3d74c3f855a30fc30186011baa3734622d1691fe1309e3bf89da855b309cad882ac9883311430186011bb212fc6e842ad98820ab46d18dc50c06457c6ed8afd194d457e30084bf1ba633d457e89569b8b368c30186011baa12fc6e64da398820ab46238c3f17d64ac457e8bd29883309c91d82ac984f4cfc1568b19238630567a2861510390ab61568c27182a368a61ec1231873160c7fe4c159fe24c32156c2ad23da0fa460a82ad0eee43b458c91c30b0a492c79095e5020e514445b4c15943e0ab21a2ca690b310ab699b834522be305499b8345055a4d0499586030c0237146e5876d2496046409492cb19ed0ab661e82ad0bfe440c61d42ad987a30e42eb82ac982b4cdc99983459fe218b49848c150c024c746e98a8b07e61e3c481884b188233d495892ef194a04640cd81950b32167c42c87650b0e12549908331068a373a620ca8b0e1d30567f88691182a311c4c08c3918761db42bd878f1206212c9a58beb06b24ac497788f517a6046431f863d0b32167c6218c4109721c8c7428a68a6133fc4984534b93021c3a9a0c6030c02440c6e55337a66e4cfe58c860317194cde7f88b19238718045c54ff18b0a492c77086151fe13a963008b8b249618547528f2088bb11748e14effa98a143a4f6c1292c8d0ab69958c47130230f461c87930eda17fc4818c3b118616147dc82ad0f0627b45f5908d0232133c2ce8f63092a3bfc3b349ed8252591c1af8767042e548a156cc3d18020ab408c812924ae27b2238c70108e14cd601183be9e6711449c98329053e3cca74cd43d1d321142999cc3f0c063752998c5851dc10ab63c9890310b6107c80b8d7d02de064461e85ff18761614a28859d055a310a6d1c6031b4534de60086031a6d4cae60a86031ae94ca6150941e822f045c992c4cf00654c8660086011a694c7660a86011ae5457e8af8ddaa61b309c3008da0a61330fc3008dcc91171ecc0dd888aa60f06e40a641ed818203440f64fa58f063e92313c62701a94bb61ac94c888bf117c44752db886e55bc7d852bd8c2a149c52b52958c3e4a0639887b2a3eb1ec48fa87aea47f085c9558668a47b12548fcd2471ca13f66150870327723f64a1e4fb78eee3edc851495f8a3e257a653ccf72562329a8f2c25f2ae9478636380ef853203bc14a51d185320a5402780ef81de02128e7c29527f60a62261c7610eca130a8cecfb70f590d061a883408e871d0c3d948979d9a225a1a0c3410e3e56627f0c34b1fc1465e76e818506de4c1a8c9c1eb01a945a630a81f29f57552430f8faa9a271434689515f8c06311a00bc0172529166e00b859a9347005c4d14f6f802e3dba877c01722d1406e00b901a9fcf005c7f34fc5802e3f124edc01713b53ede00b8fb6a007005c80148dd802e2372865c01725013c9e00b8f26911f005c4474345802e0d12838c017232d3f7600b8fdca0b3005c8af4079802e01e2501c017140540e600b90ca8e1f005c38744a5802e12920d7c017035d155600b85548f7b005c3de4aab802e2aaa7fec0172b011b7600b86dc8627005c1894897802e225a7fcc017293d28d600b8a348273005c09c4137802e04da7f5c01727693fa600b95fe9583005c5604fe1802e4cc2546c0171519248600b89208d57005c3554f4b802e3d2a55bc017156d2b6e00b8ada9f87005c9f34fb1802e591238fc0170e3d295600b8a548907005c2414fab802e) (ReplayFast.packedGroup 6 0x216ca1b8c671e7e3fb420f901707461c1404682a3054a11440d183331229367e6cf8d330bb2176c6f692d32c6235e2393c3bb02d20ab43bf93852a3e43ac39391e9aa6a47a46975535aa6a55463008b12aa6b079c6488d830f19302660486011a8d1c9e3bf816907764e14156951f0cee1c9a875c5850c2a3b8487587b08e4f12d4a9a8727186654de3008db08e4f1dbc3c6890d10e62404429890310b61c9c6c18c9caa6b12d43b7878d120654d48af863f28ee12542cb857912264862a9ac76f0f1a240c42d951d1b0645d65e786011931360e486887312121f2c1979175287930766c18c1caa3f176425a94a9963618045cc5385a70a0ab2a29c76f23b21e329c2c103270a3ebc2c2951f24954e16616943718ce1e4c481890910b61f2ca8e91cd1e490eee78c83bb0efe0f6ca92841524260d8c1b2839909b652a21ccd30d1dde0e621ddc583077651bc1b093849cc74c34a2e43bb82d20ab434895370d22040ca9a86910206160ca29876306ca490426d8e630776129c7dc9625286e14343c9890311ae507c1508f25979a180c64943bb89b61a443bf876f0f1a51dc4818901092a235c42996250a1a570438086a904920eec2e98621185a0e8ca1b43bb87763c92920c363261a133c7c44d55a4823552a9ec583232a48741ca86532619549e34895272a6f440c63355278d22549ca9acfaf12e630b4a1b94691255549e2c1952328a5045e0c38116aa470d8c1b28385099e553401954538b064e168ca921d2709040e2ed8102953311142218a98a6eb11147da87fe8e4f1dbca8e8f3f083e0e8c3938450a4c7498c3d8416982d2548c1ed878706be098c21b83c0a4271dfc25083db2426514c3b3823926e9548e0b49525095a12842cb4e5d9f723e22250c3db082a1d942c4858708d505a60b48e5d0ac61282a51c29f04293976208946f2a660f349268e7f02463bba250c6b902d210441b0923b1cba51bc25694a30b0a51b425094f3a43a4c32a51cc67185a0d84a37859f0b2e04ac091875d0ec2161c5348eef04be0854350829f0e0253cc8db94d111b2235c48288e90f1e50f4a5154f3a4761dbc3c789031186235c73184fd86c21044a3792ad0c7e085c03b952f02562aac3b38a6904be0854a7986a082d31ae427e808307be04a40b4870f07ce098caed44fd8ac613f2a90cb13144f180c5b0497392e6180c513551f9f7204ac9868f8924395476a3490171fda064458744fd8d7213f4a59924928e21d743b0876502565474115825f042a477c350551d913a49242c3858914d247fc061956f0c561ffa27ec78706be098c1e683c1078a071495a865509fa0524a8dc027270913f628a87ab09f9536e12f94daaa2756345d853d3a7a637a2731cbb10c062c8226acc1d0c063632250c65309aa12842c88e62a9a71dfca69550182de3f2e1ae8fca848b0d4c79442318b3a091411854ff95564ed2750c14b1d4253f62c48598a9f318046a645a58b4a0e92a7bcc0f18f22f8461a847f1845047e1ef8411023e582aa75cf8908d553a630a8a56a9b70acc10a54d38e5e1a82a67c77f096953161ae83f6a98710c43ff4dd59baa4a865f986031a1d3756a4193a728e2227408c8ef9254255b21a1c41706863752950c6032541530608c9470a97b17fc3018c5917e652f46044c6998d2180470254bda8da046477c4ae7a7962b9c95754b98eda1dbc69e4d418eda1dbc6a050f1895a1bfc9249471113a161c2c490f12009347e5348d1f025a00cc251859a9a3f166468f8fdc95b7136456d54b78c524d0a69fc76f0ed6356a693d2e9210e349a4d4c76b1a7d0dbe1b789a8a9671e1426c858314f25172a54c76506ca574a72ec78509b250a48e088691cba3b742e54f3b896e19d2716c4190df2597c119834723920bec14b829507be559a69fc76d0ede34fa6dfc6f9096e3cea6ccc6031aa5357e19f8268846308c45344ccb9c5a357c6658d9928d236faa52c40f0efe10c47a6916926061ebc8cbc1c3232d2a6e30d8a9aa943559c14b549f87d6559c14e548f8b06560c7ee945ca91b180c6db54839812180c6a84e1d9c3a180c637546985423cfa988c1052d0519360679310895319342544313a8361e0c9ea8312a8c343141bbc3770791512e8629636a8932a5423744a9895252daa21c29d075e0a5aa11c783079209846d154218c4254f2a0dc4470e42557225ec4ab097950663018d14a82708ec0e95411896e3e1aa07c5970cea50362c393fb8b124fc29b4d3690b0e165a9f8c23d045a00ca9bfca6926fd4fbe326864f2619376e2548dda897b192425e939e828b160c0a244358c9657aa09fc3d3086a04fc1df53eb8f1258e29f3cb2303a22eca19ac6031b7101e6b26807906694f8e3278fdca7b715b42ae80d4a7b348a4af253d58f06112430f87b0a7a7180c62653cf8c062fca879c603189d10be207842f21e5375e6fd83be916f22dc39c4995932a1b9a6e4cdc91bad4efe2c291eea77b29a43b353b58b0a1d9a9d9d36b00654eb6025859ca73f29a47f4539b888e03529c9c7a10e954e3602882fa887b10f421f80d4a70f431473353858ec2194c2cc930d82564c329c1d3810b32165c2538fdca703161c5348fdd0972167a9bfcfdd0b314de635186a10aa6510a9bac12315554dae7618598a6bf4f3c0b54ddd8c0237729adc60117494d566db8603185d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360a238c569117a0bac0b4847115e22d8c581d2b116592bc63c9890d10e63be45318b2103362efc5bf84651671298e3c989031096230c31f923d2a8111c66688b510f26240c46192ad0c7e1dfc531860115e233c46408ce708e23af2578c7931656360c5ab4a6397962fa46c18bf8917b05a43e682eb21c2148e59e92b117790bae05981690f160fac57e82eb03e243343c9890312022434461884b10b6214c43985230232492c51c8f1b117a4aacaa04a3994721f32291c78b0f26240c46183eb03e243345318a391df242345fe86031a490bae059878b15fa05a41f587931206230c42582eb0232116c53185231df242348088bfd2a821254300942b1a45148e3c9890d10e6240c42d862d19a23fc444293410a4642748c38cdb0bce33740bc8cd285d705a40598afd0f262434439890110a6240c42d884b0f160fac1758b030efe43ac57888bd9a4e085c60e8c0922be22f479f83ef27e63cca578c7931206230c9569541042e125437f8af10f452c0e3c9890310b61dfc51990eb16e62e0c5928bab02e222f2578c6ff0b3a58fc2c390050146559c176859b04be0a4a175c16901661e4c48188c30f160fac3e68cd116a21bfca769541042e12542ce946d2c7e1d843b28587200a028cab3859b04be0bac1494a8187b22fca531d00b0f9928e688695411303410c8dd44c38eba130a4aec5d9173d245637f80a11e0922ee00f80a300b24012393c60117551b7612f82148d471e143b18efb1f110cee17d82f906760b22339c601184115ce3b29522878b1dfc33941699a9605a2151c5951c6505a60b486af25b105a6151878704c605a435983c50e3a1a843b081290b310f161af83cd0f0e098c1e083c5038a1acc38e954928361a8c720855326f215ccaa7456f8eca16242c38eef07290f76aa4843915290eee2ec8b78870f1acc38e877f2a923c742b79378854705a441e92610d6655bc4c0416985460f741c3835f0f0e0a8c1ef8263078205a422383bb110a1c9c15683df04c60d7c92d81290dba310c48a859f16062bc42ec88ba8e4f0d7c3c383df04c60f141e081c520061ae4a9980832bb6473a1ddc67902521b743f489a0870f0a8c1ee82a302d20f7c91d870f012a2a0451c8a6329aa55bc20f913e85470a8c1af8787079a098c1e083c5038a05a48f4878706be0f3413183c5256a194c0a1895d0e4d0a8e1dd82a302d20e1c61e841128de22141b0877f265e4dd42b580d4987b35043c7890310b61dfc8758c3d19961804a7b4ccb9c2a36cc6a68d8928d232f261ecdfd09fb158c156438782d20a8c6a0877f26561e34481885b09fa0e1ca3783612c1648040958123045619ce55593bc89fb05a4151932b1a821e3448188d70efe13f4339946f08220d8461e80772a5e04ac55593b50ece367c6338a6904be46da61ec22b04720e341a244fd82d24cac6a0878d1206235c46186b90ce651bc2088361095a30f403b952f02562aac9da8d9f09fa319a61ec22b04720e342cd4673a65635043c6890310b60e1e5db860329ed0a8e15194b3055a05a4348858302060e1c90086730f2648c44ae94f72482180c3008fb91c0919ce34880c72a790e1e34894b3055a040c2c182a302d2085c1158239187a332c7838365070e167424a8a350ce628bc3b78d4d0bfe355a783d1950c761d1261ed46f06c230f4b0542a38d2252cc156810305460d84a9342a38b0652cc1568103054605a490e8f0712ba4c3403b9526854752cc0b4823907120e0c34882ad02061e4c48188c3042e465431d866315e2332c61c82a3243d3c1e32994809df7136c354494986be1e1c1e68263078a050ca848eee88d7048c23544a18942165c9b585990246129ca7549418c022522151c1811b3d05a60b482ad0efe0a8c4a09213110a3bec1318c430252166426187010e6a2454475876d0bb23c1a77dc77f054625041af83cd04c63bea909c16905460f3413189412426031c36ec3cd02525154115812514d21b72909c35f0efe0f0422483c523d334a4011802d2a3525063488940a39f3bbc8e74941854605a41af9509079a098c3bf83c50286031c393ceef2a790a8e15183bbaa4a484c250958324810a8e3bf82a328de10441b0937507760f7c08f92010062007c329921f0ece406c8e943bb82d20eec15187270efe0ab4a8f894123d205a4156877f07760a8c393951f12821dfc969938596f6180458b52d38ede1e34951cd8320af2c3c3008b3492831dfc30a836128de05649da905715551c9e393876d0ede250498b47278e4e1e341b0946f254616140ac924b2856048c71952a39206235c4618361082251bc3bf8c671b3e4ab4aa084fd042e125490080772a5e165c13d812b155629a48dbc215053e534438084c30a8e1aa26cfd2a30bfe180c62c4727a4762e22151c77f0e4e0a8c1ef81290e1e030c1f387f90c6e059a48ad5d50e1d0a8e39383bb02d20a8c1568d9f02522454a36849529063554a668d3b1283180c601491582520f7c8db8c2d1aaa3c94a1b8973065e250410b8395054b1d94aa6924085470ab46cf877f0cee1dbc3c68903118604a4151946d092a0a942c28faf1f7249049da863b0cc24d52152c12928da12543b7878d054a360c199ccc50c062f7a152c76f0f1a240c42d947709aa514c7f6901703222f6a151cc2d0ede1e3448688731202214c48487cb1206) (ReplayFast.packedGroup 6 0x1a443b7878d1206212cb0a8a47237649fc91c490f8d5e424233ac14b0d22052c48781690cea4e9c5238d9e964b180c5e74a478f0250844348e52921f052c33a8b510ede1e34481884b1ba11c9e5a7870b8c062c4233ac76f0f1a240c4618629abee5502313c6290c4d197ea678d04862b0c541344279a8562d7a0a5c2790296158ca9042eb97ca180c66a4279829609e435f82eb09624da433a8285231509e60a582eb13521c2c13c865f113a457a32fc78d1206230caa0849528564e1213cc27905d6052c487870b0cbe2c84300889d174d197e4d4878d1206212c46195410cbe125448486430f96165ca15857912261c9c3008b4d166a2db4493883d17591c9e5888b0f162a249c20893ab164d1c2e5de890f164a0cc424a942b0e4d09e6175814b121e291c598870b16fe26a43c6827912052c5e58b860316f909e64619541092a190c4d48e6b0b2e167c2bc87650256244c6b38e3104f235ba385c233083226a43c6890d10e6240c42d870b0dfe12b40b2905b02562dc413c92008e1726a45b444c98c861c2c264867c96d31e3448188c32a82125432185970b3e50ac2bc87650256244c6b3827916cb2db43008b14948f291c598d0f10295291e5de890f0c7a08cc20c814b05d626a43c6890312aa04ac19884950b2e50ac2bc87651226359c13c8a398ce6361a487c2eb13522f045dd878d1206230caa0849528562c8c3008ba884f3165c119946f04f209ec291c52314d109e62cb936914d209e4291c2b32ae911c669e92b1191d0e7e84382a72471093625b82278d7619d20a5c22716b6052c23882270f160fac126839f0d76462a1cfcb63165a4ac45a1424d85d626a43c6890911a6089c5b38b6516ba00845b4422788e2052c17589a90f1a24244698227073e148c126833519c6243c301856919d1243e6728ced004233c2126c52305d626a43c684710296089c1cf878b07d62424469824d03e2462c86686bb27ce07445cd8b8d00422eda126c2eb13521e34238814b073e0934598856912121f2c5c8892717290936291822708e2052c17589a9073e15a43c6890d10e62424469890f0c8609345ab80211695243e5a98bc316763be43fbc19b08c9148e17589a90f1a240c238814b044e0e7c3c583eb1186148c0f88c351a824332291c22708e2052c175839f0a46190c4878a3914c639445ce857b0fee2e9a51cc7f72459243e3c583eb115d148e5a98a6317750e7e3e68523066b40c477c82a7842e291a113c14b08e22c941138be917a240c477c83572992085c08c8919185d089e17589a90f1a11c40a5878b07d62c945918909044e0a9c0f8918b219a1aec58c8a3920c90a9e11382eb13521e340a58b251646190c1538beb049b12dc12642a7844e0bac4d4878d02962c942388b230c86242451c84b7049a15a45fc424d9206212c480924721f1089e0a58db31649052ea09814a83b3513c7a493ef1231052e175890f02962c4c6cc86032906180419890431a89052e4878b7505d626a43c6890302962c5ca4688c32a821254a158c2c8297243c5ba81f106e611c417589a90f1a2434439890311862e1419a8c351a824374866845508a609ec148828721763a7c859824d073e00ec11381d92056205c7a9814b029a524c5b9882d003602f483a82a7218130d6aa08603092a495219ac1f127ce4374866827b066a052c76094fc970b2e144d48b210f1a240c4619541092a50ac3c6890310b6547441e9436978b410c5bc4b858f1607c44d4878d12121f2c3638d2721b92dd63c581f108e20bac4d4878d121a21cc78d90dd219a1b1c143828d04f60a4439990b3218e42ec74f80e1259e43045b9902b1706114c1cf8d5496e7052c0a6802d019e0b0a487c2eb121e28cc2b489a90f1a24243e58b6504a22da2487c47105d6243c2b489a90f1a24243e582ad16e62e144d4878d1206216c300951d178a1e3448487cb04a22eb45ba8411257a1e8a5e2c9a90f1a24243e58bc3239a2cea5b9cb73186238c461a4b7393521e344848b23164e28e63e588d30e060084a1e8bd4921f11c4175890f170626a43c6890d10e6240c42d8bc1167a2ef488088fb107a2dca487c47105d626a43c689090f962e0c5e291cd167911c6175878b14721be41a384710ce208dc35d82fb1c5a527a238c2eb13521e3448188c30f16243c1f58e3303e2433478d8d4108e218fcaa084952a424bec7284e338ad228e26d9cb1114c62c82487ce6b14710cd60f8833527ce243c6be4a399472355e11b81d294730bac3c586c71a9628e232fd031092a197c8fc4d419642403c5bf4d279a4e2e165c082511709349e9f3825120c92a361e98a8c98031d94920411f86c2047a21fc43f1801336e35c8e6e99971e0498e4bbf88624b6a26fc4df2b8916ce2eb85b28b8303642e04a9b815e2efa2f6c54f0bd905160a28a9a991b1e048194c8181163d0a61ec4012571043e1dc810e94ab535c52a47f580721fd20d7c095035d1ee61e887b8977f02b4ace4bab81c64c4a5bcc5d9299921964328fea96074e947e140218ee20082578c8c3256218fcaa08c8f191a12543b68e768a0f141c1124641892e190433042eb82d20bac35c878b14730fac8c54471a2d642e458842eb82d21e2c1f582eb08e207c48c590cd0d661abc3c98903118628e42918af11606520a238d0e108e122f65e58bf90efe)) (q (ReplayFast.packedGroup 6 0x464925953680db162c3c0806c8843246425b94150486166a00ac01504ae052c00a8f190c8a108232fc60317f119163b7878f1206212c2c1859927ba046424a8ad1247244bc54042f9812a024417c44218ede1e3c481884b0b0616649ee8119092a48e489792a082cb2b449ee411da3161d248ad4015829600545ad8165029600543b781290b3e1254897811c866f0f7ca314231a85a5704a0f830b282d08663af8e3f187a1eba0b2c0150f861dbc0a5812902ca167c24a912f096e2a1c2b4864482cb00540a5812902ca07647a484b7046105963e18015029604a40b28a87043248ec26a4219a8d248d466041658ede1e3c481863f28ee059424a841128da1674a1b8579122505963b7947729da125410b8164802b00540bccb85029500560bc8015043233f45f985d90c020ab444e8d0484331dbc3c78903109648e408c811da49651c415685d9238500560a587c3023a05e410c876f0f1e240c4618901225e00545b1849506aa0d742cb859f2856161c21083a508460cdc3008cf90c8f176427e43378ede1e3c48487cb065b47345e542198ede1e3c481884b066e12b4a159471023248e48dd4179823a1dbc3e1878f12121f2c481884b02f208641968645023248e468d8c8717e6249c300865f1a3119163b7878f24961664264875d09e3360c5ed8601196d0cb610c81790f860cb45f9860115fa3fc4682432d85962bf419644c9a61231c210cc14b023a1dbc3e1878f12121f2c481884b1186240431f947729da2d8c10c849506aa165c2cf942b0eba161c26483a50846094427886011b06320a278c76f0f1e22f43e244239e022fe21d2c413227625747ee4179823a1dbc3e1878f121a21cc0bc8b9127a60e9468d8c87221a11921d2cdd5055a1dbc3c7890d10e6240442989090f962234481884b06ae4e8491c813100860e946318e1f0fee33020bccb9125421dbc3e1878f1206212c91c8119023a2e44a3882ad0ede1e3c481884b24720464abf93a100860d5c48688731202214c48487cb111a216c9e98131074a318c300819b1bfe05e46be858509aa10742678864874b180ca5e8c711322125473984f10e6a25fc27a4131884604c41d244c98ede1e3c48188c3120251dc5b18a63092a0d74a15842197ce180466e411d8ad204721d3c41f202e0634973432d8ede1e3c48088531206216c4258357274248e410c83a70232010c32286472496089460e8817202e3afc07e87b6843348e4aec8e50823b1f0c2b28337023a21049e9933325421bdcb1a876f0f1e240491788531212234c481884b06ae4e8491c83a700862e4c5698c63198218049fa819b043237fc6be8fdb0846108419688c92512181c70d84c9249d2e4e37b96350ede1e3c484888d0c0652f424a9289238a1f12420cb91066f1dbc120912f002a2602120c2411bd2176c6e3411d8f862e4495087330ede1e3c48688731206216c42593a12472010c8b684d5083e405c7f68f3f08a2065407e80e3066e047493d884097231dbca3b8a6313012e3e7a49415270250923e1c14b0f862e1637d8f49096e50949f0938096b704a4a2d47c38f86052c094859f18861dbc5ad4b83882625725b1c63f0cc255a43e34b5d8c7e49e23e1c76f0f860464925859f16b71254897915e8f871dbc3c7890310961f0c91c912f17d21254300942b19cd2a1e09483df1d0525761b682b3081642f400942418bb20ab20a5c95d0482052c3488bb50bb64e9c5c9495d8482052c5cf895d0bae2e4c2b18bb484f318046f1424184f2095c13c824102962d742ec8b5b096250ac513d55116bd09e6120827916261a44513427984822d8c5ae876d162644bc24a860104f11606925942b023212547c142418296090412b8a8728261602543c76f0f1e240c42584b10b2e5164085858717063d2454345818b022df69d0821703a516065a585d9169109063b7814b0f1e240c46182410b064e9c2cb84952a823ffc3488bb084831dbc0a5824116ce16045be424182961dbc2b18240970751c444e81192472490a5becb8f17392a1e54381d896eb18045ea4b739bba312a5b8cda50c0230a23e1d23919d5160689784950c0250ac5c585d917310906a89912f092a50ac12084798c064d6a120cb1f0bae2c6a07fc24103b100563b7878f1206212c91c93a1008624044298357074e235c31f942d225e087407f88f527ea180423c87c3002a160443d85d909392d9e58d85d9163103fe021878f1206235c31f942d225e087447a80ff08f24df4a5a4ae794d21d9429182b304923f948c1483daad223d233ac49528bd15f63249194899315f42649286829719d45b3814b04ae19d441e814b0f26240c46193dd092a55045688c08948f520c79292b105d520f6a90867582961dbc33a878d1206212c41e8b71148e37443e6816915ce1dbc3c6890d10e63c6c5b9846506652da63018cc4948f052c3488a470466076433a883d16e2052c5238f1b1fda07c40b48b690ede1e3448688730f16114c20e8e671d2e21a48e4902d274e1b1a5b9ce250c0631e25b8c67517052cc6914901c907b052c348867516623c6c7f6883d16d330843018d90907b20f45234b318cea291c0b4876f0f1a240c0a58b3104760932598cdc1118636f4afb95be948f1dbc33a878d1206212c0a58dd10f9919d633a94130cea052c8708a4695cf4abc2a58ae6948f) (q (ReplayFast.packedGroup 6 0x11e458f85ff17ae473462f4675802a4e9c2c180c70ae61e4c51d901d120618ec32c88c3261a19d43304bff87b60f3400a83df0d224c541c5943b0d3626a45af8645a2be1e44481885b183a302459086451fd92d7e5af89a924322dc49ae890316da36bc697863d066255644894b6d8c0215ec6188d7d17fd1a6e378877f0e461a6c65193d713492d7e4d4879116be45d46cc860116d936666118da5183d2d7e4d490571b6618045d68d9916bd36ce5938d99162536966c183310eba469a6ccc41f27f1361e3bf8ca29afb18f4489469f8cae1dfc39193e51f9209c434f4d6f966e180c5874d558ede1e3c486887308a20cbc82b4d3b88224c5269cc28704da3e4269bc495116134b614f816f11e1349e2c195831cc5084e205821319e34704672801299db140c9da440b881610140094ce5819e0b0c2024ce3892a56fa662c6031c51328e32894b11dae1a82202c4050382102a56dc6b915b52ee6379940894c7034c13449f994c62ee2336d30d094e30f2335cbe30c0232fa1b2c3db072a1d943af876306c60d94335939713f200cc28c807b0cda40e414991c92c3e09a2619d63f186531e67fc839498c715bc2cc4c438d260a5261ec12b156d30d6af98f8e83ef07dc1ca4c338ade1672603c0f706a52fae9f291ff294d2f3e8a28fe70bed2f0e31e867d290e198a573c6570cd719ac5734bc186320d4a4b3c12912cd2ef611c94f0862b0a7418a82988dc71bc49e08a210dc52eee00a921a9773560c9864b81819e2e043638f28976f2ca43018bb896c317545b04b91805e2e425c0c0cf017a0d4a17ac86905ea101a3a0d3e7170119b606780bd058219b4a5882690e820a4a5dad2ad291238ba5cfc521277d2e663008cbc972b23143aa86629727195c5734b918a4240625adcdd708dd2bc6138918a95cf14749e0458d9c42180c639450198fa180470c4415a75216321edc50107b61052568c4ed0fc52b062d8963a950f31cc3008e0e8b1b19447c9858d006529fe328919494c71d942c3930d072d2976378853480f301e4adb48bd917a31ea41fc4a1115d1056a9284148943128441f4a4783de11ba250cb89094111f623e88c89467256c9c34a21863e0b0217bc6e50dce025c281407985ee01e2168d0df1eca0b44883497fa2b2455c2758ece8927539c24941ef817e033c0f747c1a8de0d8480d45b18b621f024b9d5d11dd112865dc85d51745105620a84a092db5244a7390a2928739e479787b0919323248be493f86321cc2464cee509d6460245ec6011c2d0f863bc83e125a921d635f84b1281d21965608f632a8921064a185d9127d1f3e887878e8f8f24647a484b70df6586480280530b36505408946298bb22e72302cfaf2c1d143e30288750a1d14eea4d8aab1fd111c6a0f94d108ee14f4ab2408184c61ae4040414b8f06098caa4871d0d664de200ac015029628cc00a814b1aa90b7631d8fa082f3085c16c414b82f200540a582dd18863c64094859f092a3024a38932116f234e43008c0285bb0b7400a8471064312fc60442dd88e21a4400a832105ba11c40a5853b1206230caa084950b2e161c3b2875d0b3e15a4093942b120207843e390050f4218a457884231b0631fa3e3c56b014918a689d932f1ed10c86238801506421da43b68c03096a18040f3432188e2052c37f863f225e476c24a82172c7e165ca15875d0ec21d942c39381200a028437f81e10f464674173861d042a0354190832386461eba29dcd2d17fe44bc3008495285634ba238c47102962d6c23880150c5212dc29d942b0f87301c3008d448c5311c400a814b096e160410b862919aa301c8038601023251b46a246298c0617fc5f28c050c6a401a2c0cf491232513c0908127158111c623880150296160400a814b08e204a4abf948312e618fc3a28c01042e0f7c1ca45819e3204a4a388d3288e311c400a8a4688e30054238853b2906335460386010b02351229dc5db0bfe180c602889d1a6d11c6165879312062404461884b11ae520c175863f0e8a5504a168471043a088424a8a21180e4f74923860127ea34ec98b8d45207a227469b86410f7e08c444a8e650a1e14ec3e744718c061e4c48188c308e21db4a41862918051ede10b8ae088e317fc30187931206235c42588c312020b2ca4182eb12da25c4602863f0e8a550410e889d0442125469b93dd248e39dc3208c030f8e0d6c11887bf0a1a225452b8e650c0e1f3a16ec78f0eda11c4668401585ba052c5ad80150f9a1dbc3c789031096421c10b835724a6046448c82dd802a052c3e182dd18de18046218e0a85bb0b7400a87c30ede1edc3c7890d10e6240c42d88c30296219442081290b3e125433488fb14ba1c3a432c76f0f1e240c4618129247e01da420cbdf0c02310c65d47c38ede0b7400a87cd06ae494c08c87c318de492c3008e0a8f870d5c3b7925302324ac45ef924b0c0232ea3dbc0151b7a1edc0a58a7f0e1d1ede00a82dd19464ac43e646458322405a16ec2dd150e052a16ec14b171e00540a586450ede1e3c48088531206216c3e6835724a604649d0821705ba492c2cc859f09721edc3008195202e361a3dbc765082644ec57342dd86ae1dbc92981190f1e2404429890310b64e8410b899f18de16642cf85790ec21d949c084b905ba2b9c63a8c2104be528c8e546458f9a30cc1ab876f24a6) (ReplayFast.packedGroup 6 0x1a8c20a40ff818e106411980ff07220d8c74183db0a26005437988130cd903fe07f8e6b018d04f601987bd020a173207fc0ff018e0f6c28980150de6106440982332a5e15cc1cb813d0a0611ac13981cf0cd911ae06383db0a26005437988130ae604f41ef841904660bec5dc82b5239211aca5040ff818e0f6c28980150de6106411980ff10261e2c363828d05f62ee405182b508d712b455b43bba7621eb207fc0ff018d0d4e802816980a2044a063d413018d03be18483072241031e06380ef02d21c5c376955f251103be1a980ef06be031c1dd846b005200ac32d954488d7506c94893da8777031c1dd856508d615a45c4812918c60ab42ec85db154511ae0638569018e03bc1dd8353091a1bdc1af878309061e8c12e846b15e25152235c12b024611aa246c12906a603bc1dd9455045604941af83db0f06300454e809301221fa42609506890f4f5438f44858c762b62241c7831a5248a475243e78a162b04156436587ce4e5a1a9c0c701de09be3c1941b26ee16fc0b1c44927b503be58f83db002a031c38c80ef047208ac9bb8a0514d24eac137838f0f023a542ce88430a4a4eea077c163018e0f6c00a86ed0e320eec90089bd072a04ac09182f71dae159407787491ad20a4a0b1c0c707b600541dd8163246e04a44de83530729058e06383db002a4ddc38c83bb0f023b34a5b87ad1a7640e412588191dc651f41b282891dde0e3c0b143658e323a541ed94b708960c742da87611d9a1e043d6881926ee40e41258ed110621bb4149933b06c90d4e1158a0504df1c642b4855d04de16d43ad85bf13061eb2137d4e3244a033c3158828818f0eec063835f09e2120c1a9826f090e08ac69386910909121e063826f0f161a441dd848306a62db4242d3a72c5909be1dd80c706be1e0c2418353090a1d141158239090e4ad43b3858914d22fac42084ad04dd121e3c192290cb6121c246826f2c091d162428483018e0eec1af878328aa39fc09581232c0a09742354605a39a1cd44ea8703139d121624180c7077612141158239181e54a449289411f5e492c5cf930c890b0d4c24180c707760d7ca2a8e7f0256048c3d08b27012a025c42095a90dd1120e06383bb06a60d7c1ed8125246e04a492683950f42085c1158f190b3e166424285890ade47fc24180c50b321d8404a86e90e62492c3ae87ad2c1e16643b080950dd2492c2cf84950cd2230c4cc88e928e20ab477185d913422ac45368927138116c63c1844704c20f022d1c51f203109be13782710b62142c1564353818e0d7c1dd835309e31e1c13181690ca21d9c95a8129249a15bc3d093a8853b35a4603829c88d71e84561865b00661d9c2ca963e86a7031c1af83bb06a651bc20892012c1648dc4b3846a86a7031c3c1835f07b618141a98217045608e424885a314d21d9c31d874522be13242788792980315bc2cd8767245231e2248c585276a2a7424891ee953b3ebc9da946d24523fe21a9c0c70f060eec1af8605153a0f6ca2a81291802024405c80c506a63dcc4954c018776031c3c58b6da8aa04a4091812b1cfe1e0c1af8ac3261a097469493a723c12b0e3d084a720fa04ca513c171215118165138b6d042e30042d1c6050b4626664cc8601158530060638b6d180208e411583bb181f0d7c5938a6902461662600c3bb0d4104ee3c18a690b363fe409d92e1078611240c34b718eda1dac6f84a2796da08e4063878306be289c091924a96db031c1dd835f28aa39fc095812302521e845938095012e1ba431d86050f26240c4618b5f8cc21254b1f4b278f06140c3b392b504ba29a2513cfaf19d9259e3c1955b259a110451d944a8d5318ec371445d8c7a19fa229d201082251bc1af845c87cf1d84b1e40c7963e0f6c00a80c70c8a0eec1f386911fe21a84229862909f9114e4d4878f121a21cc481885b16ca289c5b6841f202e114c6aa8191164d1a864b3870f02521e8404a80972bce1662322c77f0e461944aa3949718024abc30f86a10d52112c35c91fd063a1baa1f3c3db002a031c1dd878b07ce50ec34889a90c8a031c1ed83bb0d2226a43c88903002a1e2c1f3931528762d7c1c78c0f24322db65b88b6d16f5303e3488015287626a43c8890d10e62404429878b1a5a35f482b91d929f2303a6bec41f074611441248329052a158c3634d2da87645d48ec8d891847180461143e78e1e04a41f3952d115d3006391877f00d620c43d74bffa02e34b48e540c787b6005469d80c70e46557c34d8a7f08f3206460040c7877611e40949471018e318a23cc3db0f162ffc1dd81f108f21e042c193a70d8e433c6a083db03e2433c00a86f1185a4f9c8808331042e12546198d69062a497c14c4bff87b6005469d8ca29723210c3d746758b0a2e447d7877f0ca249049da43bb87b60f3400a83bb1a760f349bb86ed0e320f6c9d5838b0b3e166425c875d0b1229a417b85bf0f5a0aec9d843bb87b60f3400a83df0f162c7c33a83bb17fe128434d889d08f326a423c878e97ff4e9c2c1945d2c5a4dac1c281230a0640721ddc3cd163e0f6c1ef8675002a1a4498a8ff10d360e2c4d4859928e21d741568dfd07764a8c3c74b1f87b634ec00a467597fe0f341ef83db0cea350426a94831fda4d5233acbff07b60f3400a83df0cea1a6c58f8ca38a3e484258fc9a90f2211e648487cb185a)))) (q (q (ReplayFast.packedGroup 6 0x7fa158d1d31f5a1732154c54b0a921eca152c65113e50a8e22182bd26b10a7615e80d4848b1cac39480d48473540c4dc42338872358a0fbc8fd03ed08ae3b7835d2a2107de3c0858b0c4250043d883250e6232342a8894c838b08ec00a41598af65362095c12b1a861dc46b2412b8ee61dd46fc4123a8ce1f1a063d47f15f6031a08fcbd90bfe2f5a089c0cf01a210ec94a40c7819e034421d928080ef044c0e2946f08220d8403b83cd0f0e098c871924d1cfe04144a4923b2c0901de08983e1018e047c0918e53023e048c0e2836102261dfca378869030207dc03b40c7823e048c06386912435047e089877f038a0d84208946f07be286408f8bbd2402582c01886530d3e1f04678412382261dfc115812b038a0d84a37811302b2048ca7f412b818e044c0e2946f08220d84115812b02460f1420582b924364dd47b4422b82261dfc0e2960b146608cc03bc1c500ee08e4115946f02261f04329836e846707140898361082201dc119960b1a72487c1158ce50427474c2cc41c582260f840e241f7825630e20e2c1f702260f8410981c51f5e091411984191ace54bc1b18fb9073109160e2924b038a1614089877f053a30fc7d7812302563974122429d838a19d408941c58a16084c14e835f0226098c87193ff2662031c0e28a730e1d071614e81130f0e0d7c10982632c0a009c3c382630782438c0e285b11ed10a760898d4b0d361dfc1ed90eb070e031c8f585010cd60cbc45e9223054221ac938424582262aac3bf83c50ece08ac8f2423b8e463d9c0359497056211aa109c21307020e0c1c289548427044c1098fb90b0a492c7d794f28427142c1c48113079a1dfc1ed90eb079a044c3bf80ff1a961a6c20a83df1286031c53982130b3e165c61e87610db9084e08984b90426048c15142138b323f1436e8a68827731a430185ff18bd044e50f81130276104473f8239079a144c1b0878308824b34229810d078504ee0898411275604eca09811306c21044a3782130466286448a807705ea08ec3c093a70b06508480e895d0816196c15793e50c4e174a11dc8fd056e102a109c13b0f02044c1b0841128de08ec1ef811f072628eca409555145e084a11dc13b0f02504c089836108224e9c2c1901d0476120ca6588692842084c0c280770456339211dc691018e23f490d413b822610448eb83db018e504c09d811324760914a15850a83b32f8c3018cc6827704ec0898361082251bc0ec822b04764c34678851b29d108ee09d81d90472044ca37822b082229a43d1852f0b390766089923b07b6305403b8361082251bc2058cf1057207642228f6883b30d842088e67002603447da9280827734ec0894125898e2e5a08bd37727b5044e08b81292496031c089921a822f031c5db81138ad2352c08b8129022e0764092835f02260cdca2a822b0f060d7c6518a9c824b045c09481d902265154115811706be0cdc09280c7091a1a8409d84951612277c57f8a6715ee2c34381893683b3045c08981290e1e166435080c52ade1d746d14117818e0e840ec823b0456045c3c1835f053a328c248429d818e0a7490d4245895a5714122429d818e076411d82170226045c1af85b10f060f6c9ea856301fe0ab43638699072a0a94154829d092a12341c79315176a230c47486051ed1123692687a118650aa663e8d9d1c320aa451342a5986e370c6d48d71054a36d214ec669118623a4465887323d619ac14e8e98872b366c6398e2b1c1e37d4152c171098e42a20ecc1d9018e045c089907916d9045e08b81f7818e0e8208bc11703ee08ac2858fb91f5e4c3492541f787b6031c08b941302260e540fb93bf0a9a2274122c1f1055a1b1c2508573091a46d20fbc50b022f504c08983db03ee08ac2b186c7022e09147dc86150b0a4c3452b85250b39045e0fb822b2826044c1ed86c70d460914336856f054a045a122c0b9018a537c12246a3817a537c5c04117aafe053408b429d865e19aa0fbd4130226158c0fb812b23c21b1c1ed8d69053a096c18a41139a96044a2b9c6c709424372089c11307130e243d1838d0a5e167a1d0c6912206486a089c3df018e044c2b48bb68227031c089838b913a05862b1921a82270f7c1e680c707b6044c908851f0741044e063921b07b6031c1e683df03b22e1c36381610a0229cc3358573065e1b641c5812b13f24c5408982730d46584c3ad82148db30f6c2cc8fef0eba1a8a0b0c3df07b6031c0ec8b870d8e04642cc875d17921a8c07f866b065e0582351c56b000e4fa43d74161a1320654594411382c20a5c8e48113001d157689687308aab131c5e143bb8e320eec2df4395a9560e52285c0c7243507de1ca81f70ebe0d8c2b183230d8e4742278d3e9246512365d18b87098e4f9a241c58f166111e66628c7c864709a4511832286df01dc1b78eee88d7187c22541cfa78a073a20ad1df24e61eba1d0cb7717922d045b58b872c622f1a1cbc8671c7a1ed2160c2c1244a0e821c8c6d917210bee2c785bd039f4b8c3d840ff830e07040e187b0818f0f6c06385130466106400a86f3102603fc39181cf08f20e420e7c0c707b6144c00a80ff0e463a14328877f0de6204c20c82331032073c7c8827305f6028c2aa95e50065073e06383db0a26005407f87231d0a19443bf86f31026106411986b9051a09ec4f982fb0146) (q (ReplayFast.packedGroup 6 0xbac1ca840b0c021c5c69181c512ae3522205c047022e0bac1ca80150de250ec28f8e910c0634944ab8d52872b011c5fe840b0e2e07141ca440b808e0054378851f1d220e564ab8c0a85d7011c00a817b8de204c620d87a2822f011c00a925d28760baa035c047002a01ac09884130a36111408b4131808e00541ca806b05961b242b4850f0b9a26a4205857f0f1e240c425858b0a260d5c91c86030f1e2404429890310b617fc60c8c492396405c1d1813103fe03f40bd4513808e00541ca85cd135215fc3c789010c062ff46018c05181615ec289458b808e00541ca8569185915fe4d480472bc230b43c792531206240442d857f0b160e9c6c08d790d32363a2c5cc5718ca1a64625457f9a4a354c9a785138c7a40f2205c047002a0e5403585690a1e17344d4840b0f1e240c30181588a1f263ca3e440b9a0633545f88ce919be1dbc0b8878f2462405a200d3a10e2d047e31e8ef6818f36bc4ab8d6a80d7011c00a86f10ad20e5498a841b00d61004230811f018e1e3a08fc047002a102c2308901008e00541ca875f0c06047a230c7190d2e52dc08bc443022d102e5e586031909100602380150ad20e54205406b80d61734930840114fd102e95891ba872b1c6433386870ec21d6c2c585be818f031c66843818e46361a10dc2bf0815011e03b92f708c21b2410d8381081e3d341ca92b1008e1db43b78c8e808f086c0238461256244bc821872a8703086c02392b107021dbc792438188c2086c02392b11d522c9464d421b808e1184364821b081e3d341ca8cd1130244ba10dc04704361dbc175421b88c2011c10d878f225e46ec48184950b0a235c2ce941f0a1a47ba10dc21b0c06144c642421b97ce0a845e54047a5ee011a063c76d0ede1d14647404788c21b2402391ad294a45a47a683810226004c96f91a4808f011c230863f018e1dbc1ab92dd0f1d031e023846112ca4ac432e86c90ac60ab434886a9191e18045bc8c910ad2125406340478d22334423086c9225e125402391ad294a45a47a6811325be004c2ce404788c21a44668878f1206235ca1689090f9619743648563055a44bc24b863f23b6011c24a862d12ca1cf428786010ad2031c2118cdd190633e44f887050542244c10d941f0afe3bfa063c5850c2a51b4770856b138e031a287c8d70c7e2f9c5e58bed0542244c2bd86cf283e14f4287473d97ca333c63f86010542334ca0f861511dd1aa65e692ed17f9118697b84610e861aa49588b690e791aa695886f12a961cac47e851f0d523a4446389a924dd1d0e23087cd0de2552c3a18cd10f1e240c46186a923751d0e47e91ba88c31ef43e092b117be1d0c59e811903d207842cc859f07c64b7c29884608f834ac4a1d86910de2552c32e917515c2255c34d87c50c0232e23dec7cd0de2552c98a943b0d2256543e08cd10f1e1ef448147c180d61c8c3bf82331d22187c4d2857123f91ef666881590c0233746698d0706ba0cc431e883c82b32f9c5f28bef17ea2fb41ae81588d53161428f88b12032125401686a90cc11d7e6618c9319561a6465a4745843e2c123a1d2b11f9e325239ec7cd25622f7a38bc7c30c061c5a395c7290bfe18045ec4729996a180c5eb47178bfe3012387c02f0309195614592ac86db0db432a4703931e106a375c50d04611b769ea8783048a1eb4aae861d273512169ee84852a891b663c18723129e098c35c82a48d471e0c93a46a18ca23fa234fc65119b508ee257823a8d3318f4ac946938c7a0cc482490f88d1f51b46c043dd87c61dfc4ed834d1e1e1c7435993c727260f74a1f466d869a0f8c336467584c619aa336c6c32a2d19ae04190e8879b10dc3c1953f09463a741e8872b04c20f3499a44a387a2098c50395e32d0505169ee8145037e5174251812d004e041482c8570871f07a41f18083071d15d639192ae87031a444d441478702051a19ec34b067a41cc06a41e3aa0a078c23645618aea15845df46558cb2293a10cc2110431174e32a85d284cb1954132465b8ca240a22f6c7610bd9194e2c395828c4f297c94143dd87ba4982302c07726e5017e028805e8ba70db4a6d45cd8dda1cf2200c4011259162e48e88548ae709c4868456f87c6077a2a8c1e508dd0e4674883910dd50abea9f8e9d0f0610dc20b92ff2af6522c1b3905f0a120abc76e8e470d26101c1ef83628a370adc73d8eba8a270a8466f44bd9f5e1614a158f2b0979142e6fd96830c71101e1b38dc5080d14063b6876b155912463b393e30b3112366f68dc889070974527446b8af640f2229c3d5231510ae15f8c6a86ef062c1bb44278b324dac7f94419a13a451c213917684cb0da41324411a8ba06fc2c1845b27d604b21f0d5e32d060efa1efc6212a7d0f361e8875b0ec610dc2d88da2878b07a421541e383c6464a1e0c4370f06280a1d0c62128050e6624a91c486830d0430f8742872b10c43c094031d2a18848cb439387c607a40418fbf071f07847c743838706176c679422588260adc347415580823b94112815511c50e2697c93b6870f57942cc43818b1e0e021c2c307253d0e0e67d85d919ed0e063c095df20390dbe1698f8a86c72f4cab843618d0a3e6217dc7831cc20bec1e44337866e1d9a160c2c1058d0d7e3c180cf0892368a19bc21514d10c96391893a85eb11249cd42bd817a4e2215cd31b2586) (ReplayFast.packedGroup 6 0xd64a39483d80ee3362103c5bd0b8a081a419c0bf017a112a418c68929cd20a694c887d0b5e14fc8698b0a902745bc2c5d123208a169c82044b3837606f478543c3a04e2e6a196d34b15810496765914f09d6453208ed0d721b213ac74f40e1824a117c3c58b8922320f0c2c58783065a0ab4772911900ca462c41f8733283620c48c088c9023a0ca418080e10e7e0a4c3d6918d00b62a542a0867b059643344cb881324d50f0e8c5839b2ace0a3c1448f7f22b643d418083c288bf162c092807d08be1e0c41484b300ae012c1498b551e95117e092845e8967116c0968f631ff904961308263024a1e2c5c4883f23161cfc0b1c1632ab90496131807d096642bc2508783106204948c04831a922539c3d648298942049422d84e12301049625081f1219a2e1c5d1812527cd12ce131883f2b76098c8f686c687c31e0c21b83e12a7d0f0e75384c486974b441bf407d90620d2c03e83d10f0610dc1968d1f09660dac08283c2896701f41a2825d08bf130c2cc434b90620f443c184372a7e0f84196933f1f360e6c414834b08be3f8413b81c3038e0d241e1836b1a3e12cc2ce929b209a433c774909f1cda3e02261c75d098520c61e68e9d16aa20a61e88783086e54fc1f0826128912066016801b048d204e0d281a32096431484e47e9810a118c9d647e58eda40822aec55d21451f563b08f7714d1076e243864b03b63ddc6ed47c7a0e20bc2327d2df00261662245d4910a9a138424585f4895312a432790908f8b506c1a68437289254fa254c4a91fba246a3e1c64b121e095c3de47c1894a3b7a3dec64b096e16049f0823d14d2166c2478fdc8ebf51947af8cee8e8b1abc32484a92c5d0e4613187232602551c2a9839089772b9c01993f109760c3a354d53f086e1e0c27286af0d511d0e46b87d50f9912ae32981d327f65092248c58528564dac2558f630921144e3c385128e7b104c96643c1882e0f0239ac45b29591c4e138827707291c160b88d0c8d9f05c42dc46a9940e1a942e184a28d27008c91481488b171e1c19682630ca61a4c53480330b16166234cd33f0c5654fa243c369090d051603b814528ba06fc2c5812c828b05142084555843e1552261c7610eca3a921c8c2630f06253c36c93010e461ae437991fd09860e422c5c36b020a162a349c01b26d61d94b024655843e1952347c21f25911396131813f1d3a10dc2728bf68ccf581caf4461586ce50ca304c8d111d609422e6d1fd153e14d2202c7830809171e1b384412865121e1148608879b134474e8437267e4f540f58487079a03522c5c26321c515fe21b933f27aa3f8406444f3886e13ca28ec713086e4cfc7e08fe10aa20352272c1e509c9146e30185ff0bae3122289d0e3020a5812287c3690fc9120e1b3848289271614249850f20763cac7ee450f8b0a124c26783670a7501ee9d38ede80bb01ec02e44938b0a3ee47958fdd26490176051812709720172247c4a710321474249442b9726129c28e82e50a69102e38c85bf0f5a07249ed440588823aba1cac09524b10cb6016836904ba5812175c247040a4dea14ec51d006508ae1c48f7e83ff16140bdc6232c91056640c94b1057e00ca08bcce30b2d031e37882452799011e03b804680d7087c3954047808e0054035811702b2031c0bd876f0f1e3f3c95893a10232085c15b81ff045618040cd872b20ae32844e292e70b3210740f087650b1210ac9c0422b92121f2c48188c30de250ec28f829d1d221254adf8603198507fe0238015018e056408b93a1042e0adc7e78119256201ac0bd89d917320716abf8585099e056a0bdc3570ede1bc43c792b12742240c484821711861f2c15b8be102f62f5c39593150d222f542bd88f50c7a2f74391848f07f6525a0bdc6f10a3e0a7474884952b7e2f72063c17b02b2045c3b78047002a1e3c7e792b11206240408c885b03fe031c1d38601286e45d40e285991b0a15e497940c7a562011c3008c2d1942071406341ff8ede1e3c481885b1f9e046437885e12876147c74881ff074e180c6c795af0d1d07fe3018d6d12ae36e20bdc159022e1dbc02380150d921e3c95893a11206240442d8853065a0bac0bd9437083e0e8c8e589572cde1f220bdc159008e4ac400a86c9022e1dbc3c78903065a0bac42589010c5a05ec0e281ff0d26307a0ffc76f0f1e2404429890310b6107c1d191cb04564b9c3e481ff01c620cc40a88b885d7011c5e88c13185a0714175432d8ede1e3c481885b0de2147c748832d17fe307c69b8330865b304c175c9571861056608b876f008e01ac3c789090f960054378815905d60cb4211860119ce2be48e68c82865b24243e5890311861bc4a1d851f1d22506414e84952b7e2b7a14ec51f0de254c4b1f80eb0e6a1c049728e570dce188c14e42eb82b2045c3b7804700d61e3c48487cb002a1bc45f48bf915f20cb20acc047022e00540ac876f0f1e240c42d82eb0c023374673841f188a405a175c76f0f1e240c42d943b0c06337c5ff8ce882b3045c3b7806b008e00545f48bf917ce1e3c20f890327f2216c5e58bff237607143488158822f011c08b92b1002a0bac1ca8ae1042e102c15b860119210ade3788413056e171c05180a11726024471d8b03080a2a6412285190dcd102e9588047002a50ec3538f24872b011c00a86f115f22f32175c117008e))) (q (ReplayFast.packedGroup 6 0x167a03ad0df05a6442c88e80111fa200fc1478eb901b24a72034c28322390106008945c807b2acc7b2401381c64cb2008c013222a00440a840138022444c88c80f70c5a13a42cb810b002640dc2d590db114221f494c8829135e393488d810d222d004e008859702164f748898475223213a46fd90b71012446cb4181531d7200f406f806900e9004688c80f70c5a005c009911500ce14c47b280890a4a445c29c804100223ae472780d902d61f443eb85a10b4e16ac0fa8815223640dc2a48637038e42dc61a8f232106024ca3f80d5087a0bf43de91108023010400991150a4a445c29c85311eca446407b862d0a0a0a6c0ae9037216e16ac06d801111fa063c9fb85cb0c3603c2020c013222a149488b85390a623d9404480672232139c2768eb9223a0a6c3f5815d206e16ac020401382123ae427d91190902016400b808502a640dc10380f70a623d940ae90b7013a04a48f191430a5e05943d1861b0e06004c1f69083031e3bb2084c5311eca0424240805900e243248f387850b2a50941c482cb0c0a0a64168868d012a0844019410f8a623d92084c481021e042c084911d0a8e2442008c1a5117216ac407887d2532132c0088134840f16842d484dd0aa6446a0fac5a70b56446c988903681ef005c07b91150a8e054425691e70aee1acc88e41518ca6165c2c18863223903de329911902a242dc07b91130b2e50ac27484750b062024103911b0ab218ac0d081c90386071c1df9083206e04042d581350ff6200c43b88a5041103de88c84ad096e03dc0fa829b82a61faa0b5c4ed057903de29291170a7214c435a8f65096e12b40a880672232005c81b85ab055a447402084ed08c63ae2020d0b7206e069406d812102d60a2414790df2216010457682d30fc21f7490187fd17560bfc726911101ee441a0a8d119053614c42568525096e3d9488b82b102ba054475c903709da16ac15ed30f1c9d0ac688c87eb03eb07d475c429ba232444c2cb942b0b0647dc36b8dfb2236420c81b85a910de27aa104c49b008e177a103d38f222a13a447e85ab0b4e40dc88d81c729c107d627682ac80d301a43e941cd825a042c2cb41a3a8e2559a034c87700d1043e27c911c81e3004c84140378f56447a00bc0eb01e23d9475c93b7002e447c0788eb9006e027c88c40f7a9de420a04fc4ef09da444c88e81f5222900de3e987df002e447c0788eb901d63d9407b910b013e00da086c8912105027e9078aed05960b3c86f8f1f220d00de07880f7222e00dc88a939d222e00dc04f9114806f44643e8887d002e447c0788eb900c203ac7b2808901ea42dc07b910b0a7226bc5d585a7006d027e88b8017223e03c475c80eb1eca03dc14d81f52226232424f4037a2361eac8884017a232005c88980f722160c140788eb900c203ac7b28037011203d485b80d709de594c3e8809f2236150c0d488be813f035c07880eb1eca03d485b801722263ae401b84ef2ca61f4c3ef809f2786420a04fc7d30fbe1f4407b910b060a03c475c806101d63d9401b808901ea42dc06b810f175622fc88881a5206e043404f416d8806441a04fc09f059e53bc883410f81ee03ac7b280f5216e043c3e987df018202f405f80b90a8214f488a9117091259ac2f88f690ace2acc15e947924123f442dd8f910d0a5794793410f8fa61f7c8858aed21bd005e07b910b060a03c475c806101d63d9401b808901ea42dc06b82b1222a150488c84ed2ca61f443e987d910fa2eac45f87df108e44440d481a3034a446c8419037002e437c9a282d30399005e08680f101ea02e400b816d1e0643143c483b9040e3fe200bc10d0172005c2d085c50b7a132c2398f26802f043407880f5017a02e472d810f077a3fe49598209002d0ac686484f70182120490480f722160c140788eb901d63d9401b808901ea42dc1589395206e182c29e8525222d182e0d280d726090ac60788eb901ea42dc88c85a101ee442c182806101d63d9404480d7017a446c318854303524a14305818f0bc20ac4841489f85aa3e9c41c46339ce618cc99344f1978213c2432caa513461eba3dec1a7117d1c9663b872518ee180425f8e128f7316142d147258c06388a371d3a90e491aa62328c868a3b007445143c5878a0a3c13a828121ee447444f9190878b3bac33d8ee904ee3ae2059c077286a0f14059807c878b0f14a1a81da81670f143778945016614721e2ca6f286a01dc38883c500fa10d425d943500ee0f1403e8435003a00c443243c5a86a0f441e286a90dde1476a1a87bc878b50d41e8851c828b00cc7b195cc819b10dc1e88711284e051437180cd078a1e842bf8077012600a404a80190122025ca1a86e9048e02d413b84cd2c3a26da371c3d100ee1c4403e8029004e025c06181492c561b8a0a2c14507a205040f487b902d505161e881448e23103c1b395bd100910b618885430e2210b245ec8bd0b31244e0e48aa48dfb192ca2742258dfa192c112830e921f0f443e2490b8dea10c41a68a7523320cfc12582c314a923f64648dc7151212aa477c015258a3032471c6bb2821234647c890a9193197415648bd8b121d842cf84b902b121ae44293d50eb203521d4c3a907d5090e121822f006521a671d840c90ab53943a548438b16459a262c301098920d62dd88349083081403b8246907b087c41e483f843e) (q (ReplayFast.packedGroup 6 0xf4a1d8b4c80c354c42c2946d00c25142024c0490f99058e388804682bb015c0e64157865e08dc59541519692176412b8b4a829b24bc43a41398eee18e431b9262826b04440178a7d0b91043e2e58ad70d123a2a086cf551e9e16bc796410986ce0d8a07dc057025903de06c841a81bf1bb442a893a81b3036406f86f70a3e0d9447886e702fe1c6c9ed40df8dee037c19f8f451f5e4f6a078d41b2a524f6a071c83d1ac1037e81180d90e921cfc7a28faf0b0a4f6c2fd844303020c9c12d86532765036e37b8625067e4f6a06ccca70dee1e8c1ff93ec815708dc11240a9a25e1f3204fc0cd0f99027682195408137048c25b86fb024e194c5c78085a00a029480a813280eb197c68a8075096a108a03ac75d0f06011ca128d1a80d34b1caa0406180a23fca024cb11008a2d643018601169e2d342b1816516922f145a540459622180c3008b4f0c262d32020cb570ad21c9a01ec601162100e6a0d8162806f31542638c46804b1dac3e7867e803f00a404a8019012e091c37986e8802f085cad640138d76242a008c027005a43ba003c007002201a4a2e90c8800f007c0099115000e42dc04e9117004a18b488c8017006e055c75c84ed0bba26ba01bc007216e06e4008945d0299005e01b8041002d00de00390b7004a446400f8013222a055c0a08eb909da158c47e4025803e001c85b8013013a445c88a847b00223f448f88eb9007244640b584ed1eca02ac298887712de444a00fc007216e445400885a12232169c88d924b23ed005e26180110b31004e88a90372616007c81b809d222e445401287fb112639942f08017223617a48418007216e06dc0d980111fa203ec04e91170a72023c0c3911901b2444c88e828f0a62004c88588811ec9005e88a809d222e40dc01287fb112639942f08801104a001c85b8017037a00dc4d19107008a1eac888803d21060614947801b005e103c581403d861211340d583ef085100de88a809d222e11ec29c9037006e134c01287fb112614447328801104a007c88f952b0e1a447414490df007a179c8414045800e3b8c85b403d80ce027488b808f00223f4407d847b00861eec0fc8007216e06f429c88930a221b2473285e1007a44440d88ee3089a10a41f68186807b100cb034025813a445c88a903708f614e400f80111fa203ec0338007216e023c00b96091616393497581a12236420c888911d0512437c02180250a2222543df81fd220e2bcc2018623030d009600b8093152602743648024806f00447e880fb013a445c23d8539002e21fc4418893240a14445858e4d25d61b2488d90832222024c5498025aa56183420187a90471007e81b9115013a445c0088fd11d7200e40128037003e26ba01bceb9222a13b488c4025a06e4c2c88a401f9106221c90287db01525822003c00700d1004e049801705fa03542a5911f06220c2c0b69110800f44640098007035218c400f81d701b6043a00fc8110fbe14c4008803d1fa1004e0088fd10332043a003c1cb013a445c0088fd12236446400385390a7a445488f801f00263ae401c96530fa24a64078911309ee4e542409037040e53ea009c1cb2236027488b80070a72445400884ff002600dc2e18024806f00447e881cb206e059c07d956713d23d9200fd1190022005c273809f1d7244744188a7d0b86007c0b38084802703dc3f5400780ea447c88c8007013e3ae402284e7006e44440d3911b0396027488b808f0022005c07891130fd6059c0e3939513464454883830d00ce1fb488e884705120a3c86f8e592215001e03a911f006e44440d391192236027488b808f00223f4400b80131d7200e406f965300c21f4c3eb830d0fbe20544d1800703863d94841818d0fde026a009c075223e00dc88880450092004c18181092215012688d8067222a018c81b85c30022266c27f8025804a4e3a022d11b0396004406d80e31eca442c0488139038e059c0d14013a23601d488f8557006e44440d3809d222e023c0088fd1002e1f9c3f688bf0fbe211c40780071eca02440248013031a029484182cb0386035418c92a92215004e0d3809d222e023c45f880f257621e494280130c5a442c5aa8505008a444a003c1a700223f440cc8ee700260754165910b089a001a03ac0372222069c88d81cb013a445c04780111fa21c0418880f1222604347b2803f01b6066403a80611d721fac0b3899b222a019c23d9069263e0f14407801322150186030813480eb00447e8810d1eca066406d80f1222600dc8888311034e446488d809d222e023c27380751d72018427692bb222a1fd49ca903680eb139c0868f6500223f440cc80db01e2444c01b91110622069c88d81cb013a445c0478017009e02140b3899b222a019c3f3911d0fbe0a2403a8ee6826b49a4b29410d81e2026e2989112808b027488b847700223f44022849c806f00dc034c0110b3d00de88d80691d7244740e480170a922a948838289051e437c885803703fa027488b80111fa21b2c77a810e80d3446c0e480170a922a948839119013a445c04780111fa2037c03484ed013e445488f90c913360c2c2d0938b206d01a606f80111fa200e488d81c9002e152455291072ca61f4c3ef85311eca066404d85c105a201a48854109851e447207bd39502cd03c600892aa813b004404e40d993fa481c4f5409d8a4a) (ReplayFast.packedGroup 6 0x3f3c6998f83059e074c24882170ed20d2a167d1af05590af6977817e85633bcc1a9429b80ee004a144c58314f10a0e5878b2f03a22cda11cc10d12c20b3c85f90c30b5e40920d6d2e902fd064e5378014831b16e40c692ee831f4ab43e641478c3245447de81470b9505dea0585d082034b7c2cc40ef844a462a01fd18b0b420e6c0498095012242ac8aa8f95007e418c1d8919b01de404c0c981ac81df462c2d0803f20c602548aa83b3076203bc04995ef01223e541cd93c9226644141e3949c807f02447ca809522aa024c855802723160e6caab81010ff64b04403803f202605dc1d7919b2bde4ebc184949d031e44149b390dc82ef024c8559557100249dc04a9155263644ca01fc39b012642acaab880124ee1fec0808097237e02447ca809522aa462c0c9803f02ee57bc1d791330e8e37dc23d84770cee46d48f391aa82bb12dc091815d03a5089603b83ea82a308940a8817e844b12fc5b24139844a08e43bb879715fa4bdc8f683d710660dcc3bb828d050e156c09c861f10ca096c1784239a3da08941b987771e16531c30f936d051a0a1c11c825b814614c40e6c1cd0b3d08e6178856b10c908961128b33125624f2112d0ed2a862cec5968357044a230442495bf092a46842cf42258ee218f425f95ab1669086e58c86030c022e3425f8b8a81f70e3407d4211942a5222008c01b002108267dd8744840f0f5433a41fd8dfe10aa0fcc659090504563ae811483eb036450241db9e9210820ebcf49095507561ea850e83970f4c4f0412b935204aa0dec2290ba506e603a8d20836f041428541b1ac7e3c520d4c76505f5069e3c18626822b04541cb41a38d761bd48cc823720c219c4298833a81bf037c73a412f91aa05fa009c0db25ee004a07bc43d0c29036e0548d11034603dc06d8d0f01523444097863f0f9a257c8de412f8346036c687819f025e1e4c48188c3130219820d1c0db1a1e068c0238d16834702a48768d108343004c37c80a91a2227ec944412f815234444fd8383094a2d3a06dc1a7015302a40978d1501b646ea054cd170ed604bc68a801313f60684687863d008e426c3c1941b1206235c9d5841308161f340548495237651b49df850d0d9a1c0401c41a19b7e004a097c01313f604bc687819da82a12dc3ea8596825f06840cf8cf719d2068c46088c725ae2334484812f2136345a097c17f0cee04bc8dd8cfb033a008466a8bff0f99068e4c095be83432bf4009419f913a46ea009c03d002656c468b40f7904e345a009cc85036234440098d0f01ee1f340d4819f01b246ea0cfcd15181a16b4166910081ef004c68780470f0632140d88d110ed61e2c07b8d1503421e3c6c18ce881ef004c68780470f0606c468889fb0e321bb4351941b2aba26543d684490a9e0cc406a91bb092a067a009c013237612dc44c4013836234443b58c850f9a004c674878f237624243e589271a2a03dca8c40138df6068c0098d14834732143e681b11a223034150954b02fd004e3e68bf1036234443b58c850aca004c0d189030f1a095c1c141a391ae216c321876b02fe068c95b82a107ee23d4369816f02e215e428685fb1a0506c68708d0f008e06c4328826313f64c040d9839109b640a449c9225003a00b486541b3888224e20d8c1b10cf200f20d8d0e1035106ae39192fc835346ec68787cd0c7e32140bf82a10b0a06a446c86d30a1a4efc517859d19f612543b680a883531f34462809c834f438468841a581661f320d1c17f1f361dac64281a31a2a1e3c48180b30e85068e4fd890e834319740d0907b1a21068668791bb1a2e058c69b83311a2d067e075953081b71ddc4fd80d90d8242bc78880db151e1fe20cec78b13f647543be83d70f3a117a0ccc199043e0cbc16d819d033e0dfa0cec84b10da06742324199843e20e441d884d10e21fdc1bf418190164394b084167a02645c47848f952336059c86e417f82d62274a1b416b82d636540c0817f00ee337c0cc83351a4906660bf90e102fe363c0cc8d930d7605ac6ca81810ed61e34481884b1e76085c03b8cdf06fe046448d419982d636540c0817f033235e43b5878d12121f2c52686fb096e09449f08d9103b610d425d419982d636540c0876b0f1a24344398901245e24244698903109620dc1cd807719be05fc6ba84c70042364432580b3289e35b410b823706f20dfc64d8757065e11942db88f705b506060c08d9502d705fc35e816a830305fc6ba85d904ae35e20bfcd75149a36340bf8d95008e2dbc0c085d90f8235e20c0c18100ee363466f817f1b2a35d460d8a490f2654ec9588903044250dc461884b11ae1614320837b27ea1d5433084950b3a22c49df86eb1b2106066c6807719be05fc6ca804716de0464a2e8d790eda1e3448188f91936230c526859f092a55046c88487270505fead88b6e82db263c8eb416b949a12a45b74167833239a20b2c5970b3e1d942c3821b1fb9055e4058e1681c7038c64b41518c062c520a6c9531c9624aa01ec041007a2d44024879f16b10126020803d16a21becaa58b4525ee2cac25b8b11029a05443c9890310b618043018b4d169e161445884f31dc21f34a808b42808300f45a890e1008201145ac803d16a205340a88ef3096e2d243c989090f962d1c5a993df04a21f341878f8702ae0a0c144828712fd00f63858b4f0092))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc8ce8607059e0b4457e82db92f2180452242d185320a04045808f1d7e0a744308119115a16642bc85eb131229c40cd8859128e475450e42cf85a2180c25f82cf15fa05fa168c2cf15fa25e2167c2cf00ee0af44b442cf8c0601dc25f8013057b459414e41a180ee0682152c99d0c062b7214cc9a70532180c25f8ae285330a944d340e98cf63d02073c089011a0a62072c08701aa0e6c045808d105e422c07380e501d20ec41d788e48557405c4f1429985ae543c2324281ab460b3c4ee82ab160e0a6457a82bd0116023c044808d28ae552c5078a6520a6217c41d88db05020b6416e86d2859f0af490542a58c022b3214cc2bd05562c1c14c920b13b90a661528298857b0aac58387a100ee283c8eb936113ba0a9457a42ab853257744ee8089011a1bc43d1840f14ca3afc42f883b1d6e2bd41408179061d0a96044808d1d650a76a268ebe8537180c4bc429980ee283a140c089011a3adc25b8af4839729c425f8a7680934ac4024407980d21f32024c0790f2624243e5804900ee0a045f491bb059601dc8e6807501b22a2a03cc29700ee0a0432e85d70bb60ab49d38bec809301dc1408047256201e484d804912d613945fa4079808e3a7403b8701052e4ac448188c311ae1e2c03c81b912121f2c39b81cb02c60a042ff8ca317dd072e3e694f5031d01e6023829725623a7438080770502197440687cd00f21e4c48188d729a2202c14f948b17cd01e640680770bb601ac156804907a6072c3618078852f01dc958801285034ac4301829a84f310cc5234273803248aa03cc079069a10dc13987c484d7180c4b441fd857a004a0e4c05902b622aa0dfcb030e1e10220a1c6f90f4504f63828ce0826f00cc71d913080b70f5c9b2401f80ee016c3b1836906d6007c0df86f3026e1ba404a8033291e116a09bc0970539007e2c184cf00b60da41b5898f0de6007c17c8136803f016c3b18077027a50d400f413d80b60da41b581fd0065016ea2e878900ee551432c865700b604f4379898f028600cc17c827f04d6496c09641438b063b0a09ec98f0b064bc47ee813c80b7160c02d8596827b1bcc978845b1e4e4e34096405b895a01dc09e802d096e05b402d413d84f21fac1b580770822050c3c48a590b1e00bc013801b005a04f413183c903921a3414b831711e509e60168027005e3f72139c091012a024c266915d136d07b621b83d10d49013e2cf804f0689012e2cf804b039906ee76e8426836b2d8410d40f5814a263c9a640f382322b4471b40ef875a172a076c6030025035e27084e30062298a05bc7a11a62263c20b81ed01ae02dc25987a101ea0ff206bc73509b902de05b84170ad207c205bcd5701e61e8405b8e91055a1b1c20b80f30f4207c46988637103a035c9ea87eb044a25cc07740d7839a028c52e40b79aae09e413980ed082e03cc3d081f10c5a20ac0f6898f0596035c3c180b72392089417182df0529035e0798417105607c420981bb0dbe18dc44540b78d921d6c3c186e5260e08943d387a5230a45e48a4918f209a019c184808d0a7e06d42d7860f116622d496080b70556035c7b784cc83771e846988ef3082e07c404b80f3105607b414c8281054a06ec7b442a58f5e1b6c1c3427981da025c079841703da1d742c3858904f20a0414cca97111d0a0604b85290f8d09e63ae8097056a1b7c53487af09721fcc1f3427381da449407940ed882e07c4079827904e603b4140826304750a0620b828103e103b64c784170f4207c407986df01da0b7c149822505021e1c15240ed8f4203b43f4827d0eba0a94140c5690d8d09e6139841703e218dc294881d05e206ec1a382d084e71e8469882350a4a0732079c0f304e616642c38589082e07c431b881d018641c2139c0f30f42105c41581f11a62015c0e686370fd620740dd85630f42105c40e8d3100ae04b401382e9046e15a47db82d11f6e4f543ff82251e5103ce3d08417105607b40f884131a6203cc1398faf1c6a185c56580e705e2492c164802d1e4109ce13987a11a620a02139c2cf082e07c431b881d037609cc2b48563082e207413c80c3096e3edc1684279882e20743f5829901863edc13c42738f42105c40e80c30fd6104c698820b0ae60bc413984b9233a1d742cc812d005a4f543ff8314859f028c29882ce85a31ffc36342cf8f4234c40e642818b3e22ec0e64279a7aa0892079cf6f141203cc798415da12e07240e381e9186a077c147828104ea074c66b8d3c810b2e3c3298123096e1bec093942b0109042e03b81b881370ab42ec8dde80d7026c32e806b0c8e026c023810b00d609e431f815d0c02079c329912f0f1e476c24a89031202085c2cb859f0eca52a44f68cf9256239dc65483a51aed05760858279013601ac0ae856316cd05760ae807717d905764c29383003a011c570821704ba15ac0ae876b10d6313a0aed2b117aa261431f912f0f1e125448189010b2e39dc2918c168137042c0ae82cf01363132167c6010136377a0aec10b00d6176427e809b813601dc0ae427984f23142085c4bf00d701ac2ed85d70a36227447e406b859e319c5b9865300ee1db42ec8013252649242569471021604647e787170f1e494c481875506b2212c46b817f06fe3e9410b900503a6017c6cf8b8300d50b3e3c58faf249650ac08c8495113a128424681290026) (q (ReplayFast.packedGroup 6 0x113400a80a7015e0d9c9fe80ef02be04541b3878313561a741e481a9005a5a0c3ff415f80820014226801506ce4ff408a8579010e1aac45388370116023c044808d02be181c2f785eb158e0b5c4e182b30fa9057e0208005089a413c00a411586ce103476e87fe815f0104002844d002a023c04680af27fa4bf467786af047a08b471f91530be6397a077d3fd0c921e0c069872f04ce534c7e487b50d5a20d2057c0af0d5e40ba057c041000a113400a836b010e023c04680af075633bc35793f11d0e12248a940af811a02ba053c041000a113400a878300ee1e2c0468441088e029c9fe96bd075202be3579148814f1924043940d289d014e008890311ae216c41b8077008200142268015010e014c03580af08820abc14c86ab014e4ff42c085890b0e085c12180ef0536275a077c041000a023c044808d05ae26b44e990091f3902c6008890311ae0104002844d002a1e0c047808d0b0a4ed49fe863b0da62baa057c041000a113400a90a7014f0104029806b0022240c42d8077000a113400a808b011a0d541b382af0b02085c7ce83f713cd014e0208005089a0054029836708822a147cb85830d29014e008890310b601dc12b82ae80230104002844d002a1e3c3c9876b00d6265c04f805300220d9c33c8041014e58544a840a78afa4002029ce55136612f480040118082001422680150f1e1dac4cb805304c60104002844d002a1e4c035878f0ed61db41cd808f011a029c0c58011242a40fc54d9108814f022c0478089011a3ce4294908e80a70104002844d002a1e0c1058053014e033c2238376814f062c10582c9208e00b443383c880a7082c0298041000a113400a878f0ed6265c3c9806b0736029c1628c53015e4854744900c815f0b2c0058001015e022c047907f210a141c12c40a78082001422680150f1e1dac4cb879300d61db41cd80a7016202b4057808b011e034c223872f283a03bc8428a9b203e057c2e190a480a70104002844d002a1e3c3b589970f2601ac3c18053040a082cb06928b1c7e581c17280cf01a60ddc64080efa42a3f5480640538082001422680150f1e1dac4cb879300d6021c047808d02c6062c00884db242a454c7b883610d12014c08a8fe88023062c00880ee82c7022c046908b050e397a04fc0410f2601ac0438cca800b0104002878f0082027c0e5808b011e02343a7876f0ed6265c0b1826b00ee27d474e953f20f61c04303829d0f9909ae03b89e282c701043b589970eda1dbc3a7809f0396022c047808d02c609ac50e8a1b1426530c21886071d2a17ac3808723115228c2135c16300821dac4cb81cb09ae072c13580410e9e027c045808f011a291452d8e9d2a7e1c04303829d915217aa135c0410ed641ec4cb416380821dac4cb80050396058c14e8793206a41ec03542278c0e17aa0b1cebf10ba2134020876b132e1db43b7804714361d7c514409f808200140d2809f03960e8402081cb02c6011c00290e1154e1f941778951055a0e3c569409f80ee027c25f826a813f01040b18047013e0af4528409f82c60104113876f000a027a113c08b011a284c14e82a71f19058e02080050396058c83d81a58f1e1dac4cb416387be01ac3c9409f8f1e0102002c1cb1206216c0d2822702c601dc42d87f105be235c42d8837008202240468047285a00140248eb7013d0b7e8d682af9d8a27fa0b1c0410f162bbc0b18a611d7e042a113c077044e240c46b884b106e0abcac58a0b073e28da157c0b3085e2c0414d82af13ad0a6e0478089011a1b4c16c8643042e33bc4cb42279206089c14d8a61010e243a0bcc9b5106e02240468178853701dc481885b1d7e01043c581b90ad20a6a167c6430da90a6e481885b1d7e09aa113c85b1096022c0468077044e3afca6289e2844f01dc047808d14c2279c50986f5210e085c35d8227067e25ec7e3852522a5069648181cb0082069402382cf05360b2c75a920a8537235c047808d0da64ee436887530eaa265c38088a710b6022c047808d0efe551c3d78607083a10c42f583f9148a12fc14d817e859f0104023890311ae216c045808d059e4ee436889970e020b7c51489cd1f961dfc7518a5085bf235c04693b9132e1bec1ed9617109620dc17182df13610b8e044808d05b10b3e02080471206212c41b8089011a0b3c5188aeb13a601dc3e69239054e0b62167c041008e0b3c4e68eb51362192ca2789031096085ca2b82dfa10e26b2167c2df00ee0b3a16fc041008e240c42d88370112023475f82d9042e1bf41278a50859f01040238903106e022404689ff02f21bf20d2c0411206235c0e581a5285a0b3c02492b100ee027a167c1cb07a2072c481885b034a001404383c085331f3475f8a5a800b1974020808b011202340b189b51d7e26b41e783cb149600144208f6d2116499ca3f41a580ee240c14c82cf034a240c14c885b1d7e0b7c0598a5a85bf021c2078804859f235c020808d181a1b4478b89968533216c03b89ff1d7e1c4452841cb92fa180c30081ca8503011c020c041059e24a4ad8829884d709ac0094041853256c402095431265010614c80412b620a0499c8950850302240469356808301dc14c82812b620102168c607280d0b3e16782d105be26242ff898c85bf0b4416786010c062ae2168c077059e0b4416ec9f50c0225a2168c0870532) (ReplayFast.packedGroup 6 0x1ae40478e170302362c218840f26063d343d781c30e02534414f8010811f1dfc3918f910f5e5a5c2188ed6810302044e292b1159d020674e870107a21e0c4ed8081197e362c10f835925d256b4427872511b641ec0ab408195c24ac410b8c990102255c65c408d80ee33d403b85632375022ea5782ad0eee1af43cc821a81131bbc3e14087863a0254579935e80a7188c9d187b2808304bc0094035806a00940ef871f0552526201ac1e9068211ba012c3510aa1007ea5782248023061c0c2801b037d003625f8bae80131c6435d80de800b2ebc25f8bb6800707bc54a400180820044000890300061e3c3b5899703560014020800112061e3c3b6807700122a9c95889ee8013001402080011206000c3c7876b132e1e4c008857500922b4c2ed89511bb20ab2002c0410002240c001878f0ed6265c3b687930022001400489bf0aea27242ed89291bb226ea004c0410002240c001878f0ed6265c00885c707220104000890300061e3c3b58997002215d4004869f05590026020800112061e4c2ed878f0eda05b455040058082000448180030f1e1dac4cb81ab0021000e000890300823f5c0018011050228a405589b1001a2894004800501ce07444b8400d897e287430089708013002408a8009146e00044818011008215a451282ef1436003420e8696801b00240008a3700221aec002886d08a20ca4125400980120102001c0410006284c004c00112063f5a001c001120601047eb800112060044020808b011a01dc4f18f8d042e1e3c3c9876d0ed6286c4cb8575144a011c2ed8a291296285a000c0770012085c0018001056e0042000c85b000a022c00680010556279a000c00d0002216c0208ebf1fae284a006c0030002216c020878f0eda003475f816d14810036008801f13dd0026004809f00050026000804100121e3a001c077004a000c000885b106e0044020800d006a26b475f909b136a1e3c4cb876f0eda19444d891b3137d00d60028089011a0b5c505821f15dd003641b800c804b20dc008864b289e085c03b800d85c600044258041135a002ea9c83788013216c425808b011a1d441fb837913cd000e0008041034a15a4020800300923bc456986031321000e4e4860312c5000603b80090002000c41b8005011202344d682d71416036416e4009813e000603b80090006216c0088005010e022c04689e7202e0fdc4f183550f060004029864b289e3ddc3b3822f14d10006045808d10b600141fa901707ee1d443aa800313c6010400891db118619840b689ef0de60b2c48488d3001a002c00086d90446265c40b881f251a21ec71c8681098e1272004c00310b620dc0088005011602240468077135a279c16b901707ea282c4f1841d0f0616fa001c85b106e0044044808d06e63afc0018009136a3adc157864b02f2513a004c00306e6216c0088009042e009437e82ae804b000c00880411186021c0238487004a125425c84a714d21a84adf8996804b004442d8ebf11620b6a004c85b00820dcc425837f06f204643aa875103b6476c1574003813e0dcc0088089011a1bc40018009097212dc17588410a5a3dd41438f6c8013212c0018217147e0dfa001c011013e000c25c830f004a147c41b8089011a0022012c4b9002220dc044808d14ba0144a36800980123adc4e1860112c5002655e86011321000e329808710960014053809f10b63afc453883711860044364808b011e022404680b10eaa1d5c1ab8025057e29a400489190b3612540ad803500060dd43328f5b1e6a273455e86df08060b5c2f58f61085a3d6201ac0870022009415f859b0116023c057852d1f660dd483f4009810e00440538025057e00cc1ab8009015a022c0478119020e04141bf80e510424f4407485cf1d1a00d484a40e980221b84a2795e50f060452072c08700220afc01981071fba001422680410f16022c0448c811e7a1b7c37082251e8e4e7caf291b3132e0ed42a680e91e6d00961ab87550022021c077815f01ca20bc08385030066513c012811482bf0044043808b011e023484793c1020e140a072c011010e1464296830f022a00940198107014a499c20680bf01c904560af804081df0d5c3aa8041010e246407781150a5a166c012815f808e28a208ac08f011a439c1ba8fe281df02240468f5706ea000a012c0410022021c016836d0cb209940ac8249132e1c0401240b1813e212c41b8011010e0dec08c891901621d8453482bf03f2004400280410112023402389cd05ae16d457740b1909649141bd40af80220ffc98a40a78eca0d541bd81192afe133c71d409f8d4e0042029c077055d0046008804100a650b446c8905118a1e4caa095f700d5014e0208005089a0054045808f00ee02c456e84bf013e2b14481885b114e1a4414c8aaf05a24142008c041000a113400a808f011a01dc008890310b6235c0298997014e110405740a780a6265c008890311ae216c03b808f011a029c057c0af0531029e02989970022240c46b883700820014044808d014e0b5c60689d31d6a2be2058c6031339029e053808f011a2c04057c6430da5029e0208005089a00542b4955d0e020a94047808d059d014e008890311ae229c42d8041000a113400a878300ee022c047808d00a6029c57582af06ce110436887010da602c43da8753044e2af2053c041000a))) (q (ReplayFast.packedGroup 6 0x2ec21b8e9d08de079406a824504c201ac0b7cb5b1fe902eea5c92a125a24042036c0530c4206748cf84bf00ee01f402394b92a261e44481884b03fa40449e7405380a6067403687b1087602ea036c0530eba511a029d2f700a638d403687010f661eb42b6875d02f62efa036c0532a9254fc0ce8047233e12fc0b793ff00da01ac69f878d1206235c42d85850bea520c70e84d50a1a06a2029c19d2a7e011c8cf84bf0b0a17dc0b785f50a1a060c3808053046607dc4d4806b0f1a240ca418e1d09aa216c46b81a99f9633243664183aa7e011c8cf84bf033a4d0c3d994b900d610743c694831e261352029d19f033a01dc2c285f700a610ec2fc85170e6206a440c81828353067421d85f92a7e17dcb27947f030600b400d81a908b2115c3418c42835306744b287a30a56166a029c7ff0f621cc43ae8052833b07cc0d2824f1e9a10c4b2180770c4606ec1f1819d11da4d420d2c40f23ad06761f18fe112ed065e3a587af15221eb20c9c1ad0025055687a800703f605520c5c625209d061e0c584bf030d062e8798dea828315fc1e640d3819e034c21c87212931044613190a7218a41ba005c78f0f261db43b5811100d601dc0a0800b19fe062c67e400b8f260444035800b127211041c8418b9272194419293611112513a005c793022201ac0a0878f16e214043b5876d03a6002c0ce8cae828301dc3c9811100d61e3c3b5876d028233fc0d9878f0eda04443c9806b00ee1dac1c88cfe82831e4c088806b028206cc3c9811100d60e440a0d2b10f260444035878f0ed61db43a8874d0a0232bc243814106f6213c4638661092a50ac0c3cde10c02313a0a0c1190b3e057c2cc41118d22095c0b687930f1e1dac9d382ad0bb600bc9b881d52705026699f8e9d086e0f4c284814110ae0f04af487a12c561c545108d09076e1ba2017c9cb00922b52005c217001620e41658187053e0b6404c82050f06192ca1a823d005e4fc47b18767058204442209636805f1e0c377802f20fa4acc29a402f805e50d41b384ba830f4e6416587830c961bbca1a822d047a061c337828704e210147bd84ba830f28d41b593bc80172134482800a82f30614893801082cf2834000c0010f75058e048816682bf12e4534415b8c3a21920abc4132a3105267cf846e825f4efca3641158eee568404641058ee21552077c21f20ee421a074c5fd2a91039e0e081c31e1503962ea823e81bf02346d6877728f60234a1c8ba681671ddc9b293cb0c324abc9a483b1021d0236ad880b3011a0b2c09c8ba50c062c72046c0b3011a56c459a95a316f60cbc47c88d110da4a9a059c0772b6200f2058c077237502368f683e917590206040808c815f23b4ac3408d811a310462f86030ac63812046c5650ad20232056cd0b197a4ac470640818102355c045408d9b96180c61d408b8102022c15685630119023e20987830882171c82884072aba1874684408d9b3e011c04780ad02da50dc2e3806b011a1e4c48188c32a8244aa046c08d15c208840b68047015a01ac3c9890311ae50dc20992bf053e11c489540ad811a0fcc0bf878f0826171c95f890315c2380c14f88d7044211c4897408f808e02341f6808f07e61e3c481890102da255c70083911c06029e31f92a4811f0234156808f29824232047c5d70c0605b4624408b8116023a040c08b0102023e6e98563011d027e12991c6811f477470340818102023c046809f256202b405787010162029c6d640b18d7e21140588707002902c635f878306ce1104b1b80b11f5a1032058cedb063e1d9ca178111035d02beada92b1032636b494b8d46815b368419782ad011a029c38080ad0f1e1f24486841d10e655742328d351f9e066c61d40ad8ede1dac69a92fd1b9d029e19780a71a39027e040808f011a32940578cb7108a08f41168217015a1e3c481884b06fe04644e2809e815f02040478047194a02b43c7890911a627143c1836708821ca466593d52aba1c040578eaf07924c8ca308149226a3b6cb1040af8492098c22e8cb8815b1dbc3b6876b192232a465c83670882336c34f82630a2a3a3c7d6906e811f022c046808f015e02b465f8e0f1b1636d410f8359065e261c44f95ad1a9e385c392869f072102be045808d011e02b405792b11b5a0cbc6d686330ac637fa057ccb7193202bc378804712ae4e9c36c8cb8815f32ec31f93a700d632a43c9876d266d02b64228217015a32fc6c58db5065e227c5378e16815b085c05780ad193102be0578a6f1ad60cbc00a87830c660fcc8d840af842e02b69748851121a29bc3c9961500d5023e0478d72814f18cc1f9408f811a022c6e982ad014e085c2c0821a8103023404580770102374c156808f1ae6029c10b8581289e1bec25b89191de6192c1a940a786b230ec1bc88510c0624341f9878e811f49b41564081810249b4040808f197e362c6308845042e029c427884910764b5c5378e170542414c0cb82d8814f2b3c10b822d047a0df408c809f8962166a047c0810d7e211410b87332742023c3c1933f086e3a741e880b301fe10548bc91491a12427c4838006811f023c428890d0802079c3c7408fa5d24e84691408181022afc0478c59014e0f3404f40a7957e31642bf809f8c0637fa047cba70726367a040c081008e353c1ab8cbf043e424cad6884f10921c9446d92d70efe) (q (ReplayFast.packedGroup 6 0x2c48487cb011630b409d91cd0e5502a612b80a88117568c001808a815338041048dfe81371594047408b8116486c56781408117000cad1808b1c1e353c03b8d0d25ee32fc1ab906d2126532439288491c2e1dfc96b87230f5e10742188d8b0a6e196a045c0032b462e14002404380861e0c3518441209e10fc078407da8364f6a021c035002a011c06c8d470dda28ac23092890aca34f46ad808f098e16cc2b48d50806b0e6c0238035185e523401a839b008e005453d8b7f004b4e0c32c802d003a1bc40f0856b018e091401280d4806b0e6c02380150ede1e2c03b878f121a21cc01a816d0d22010c03e90351f9d010e3c0807726ee4eac34b840b08861c0a01ac39b008e026c03b808b006a2fcc3018569015100d61cd801501163f3c08c85652742010c3b780470f1e2404429890d10e6240c42d86c90ad2090401a80b5210205aa05ad3770e3222f2045c09b0f1619dc05a86c7011653047e7408b813619dc3c580b50d8e139c03b8075113a022c2b185ff015102d61cd8047013601dc0618bf3016a139c03b8075113a180404540b5808e33f433b808f156a02d2061c76f0736011c00a878f1206216c9d08fcf042e030c6f98c4d074e35ec15b92971959030e04d8fcf023255fc33b9471011e138405ac4c70bb246d2057c18d2881026e1cd8047002a1dbc3c7890310b6026c7e78119015e2ba463683a71b2e071496540af873600547e781190ede011c3c7890310b6196c4af829f2396307439186f1275222f204dc76f07361e3c03b804717e63464076877f1402005411d86451f56321c6c180748133180c0d08e1e812f16140e28ef303920182047c1d7055901f60dc910d0d5233aa03dc0770e3216fc1dd87ad063a4eecaeb851f0e061932036c095012e4f02029ca5f011d01060148019286a091a01fc75927aa3da201acf3f11f60e141d1402b80060052012c2bb05ed000e0eb800280471bec2c08919096e0ac2008c7b10aae1eba001c02500060044011907b019a0f44015953f086e01ec9248699038e0d22015c023000600443788077274e12b4b1f807c804700ac09f4011804a00ac02980350056008c00880250f0610dc1af8da30d32031404c8023006a4cfc74e893f0f0610dc6d1802b07a209e201ac565000500ae2b180028047000c2b18025004610dc02940238ffe008c0e3861f140e04fa011c023082e00d4a1340238efe1ebc01282330006008c35c802b17ee00fc02385711b3d00fe0f5804080571ae43bf87af0e5a498403b80290032565449a82471a12081c05a940507c1008e3bf87af24c200ac03b872d00061ae401a846914060cf400c8d0903da281c123866b016a136401140358efe1ebc3968233004a24d41e88fe1008e078c6cf402b8efe1ebc3968233004a000c00e8029005a201419e825f08da078c56d91f4802300942078431034a00443bf823329861ebc3918f4d038605e2008c1a5049e3d342188011019e034405781c3069a4a02008c1a5081e10c4012824f1e9a000c0088185005a0b0c2b18f5080074bdc01f85690006011c01284c9005600fc00180471a7e0ab43c7890911a600d4ad3806d18da3134010824f18dd01b601f80350056000c0238d3f0f1e240c023802500ee30241ec884b004a48e408c824f0226084c7a64035806a0094001806c806b00940018047005600fc01a82ad07c63efc061809b0bb205743278d7b189a05c484f40c38f1622ba01fc02500a6000e21b953f019200fc06180cb0006206a065c437267e0f4c546814881873a740648b54807f032401a82ad004a030c01786990bb600fa064c4370f0600ac0a080c50ad203346d1402b819603240a080c9019613444428035005613740f640c9a5ee032c119802502061c8c064840f0862530c7e9861f02f1032697b80c90195040e02392f701961dfc01a802500ee551c3d792af083a10c49bc94b9070209240358c090f1a24046e68a80819700940298035004a0106a9f8437140e48340f64035855a009422680350efe08cc02080cb073610dca9f8e9d20f61a2c7fd84a307a2135c7cd8fad09a2001c1628103083104fe01280528197011c020802520b901060208047004a367c01a83e3184e01041a180c992ca2214119877f0ad63da430f8920808300d43bf8025001610dc74e8f0f07a641ec48487010d16309c3e59323027e57a47cd82190d3201ac064814106521ceca6a9146806b1e2c36380cb008205bc012834d07c625dc9e380d307c60d34012803481971e2c36380cb02df1cfc74e40cb804a01b6023905c806b00d421d93da80a7011c6cf4041869a0d0c2b080c8804b01dc8cf80530c4a01b47d780410e321e943d5871d0e3e009492593d91e4100961f180248083014c310819d0082328c035404180da014c310919f1d3a011ca5c819d097e01dc065801302fe37a402082170f1a495c5d8866d121204641ee82ad111a51b41cc8e1a8197014c310919f1d3a011ca5c807700da3ebc31184bf0f1a2424446948327a6180c05d8bf30efe3be42b28c6d02320ab453591c481771ebc2b68fb080db45947d780530c4a188c310819d1fc201b41f180cb00d602ec02384371d3a34240b740cb87c6188c3128fe10a3e1bc40c181e51f6209140654183a90a11bc21c87ab132902ee03683e300a6188c3128fe10c4206748cf84bf00ee) (ReplayFast.packedGroup 6 0x8e37d8023095a165ca3881cd0ec23792011d4710232158c0158039274e0e2c03780232bc24c5c929406fa8e204a42b1819e805700e42b1806f00561a9c01c856300de00ac37884ad0b2e1d743b283e5010229740d884450f5e1ec436f8edd081902060b4947080df227490d4051a16a419c2f490b0807312b401c963f00de014404183d5285651c409085970ca6159c9c190050eba1d843b2825d25364c8c8388559010e0852028c077095a014400d81cc80a301dca3884ad007201bc0968051204614d2037c06f0016240c42584ad007258fc03b85670ab2158c04080610112002424380f70bfe01dc25681fd0326046410b859b009e028c1a7408980de158c53784ad00ee018400485ff1b3e0a5c39540858eca248c7b14081895a00e4b1f808307aa51c446e81272706165c2b3825d090e398473881330a324d8c04386e480df22740374039913a00e4037c79d02c100e62b1803900921bec029c89d1b3d00e637f8563113a1caa011c5ff113a002200bc1d7008e005c1909483002f000c01a40158c020022006c61702fa2f3a004c0530046002400a800d159e009200ac01500a6008c0378d4f06ae00e470c8acf18c2005c0068e170102383c0cc863f197e05b46f387752706021408c8b832472362c425841f24fa21b489e40858b32167c2bc849524f10206042800c80df008c0298acf001a002402bc3d50f064f542b59383233a0da430e85b101a9014ead8800c802b01dc00680231a1a00e400a94ba807315a40044017811600340118db5002e52ea006c039174e0024011800d284a074c25b875d0b12167c07d879a8073002401181150019008e01c80470016240c004862d07e6015c47c806f15c2085c040802300a605444ab803f1751014e01c80470016240c02b88f900462cd4004806f0e66014a011c0090c5a0fcc01c80470016240c02b88f900de2b8410b808112024e0c0118bd707aa09740038089080a3262044c8f910b6212c461835925de255c5b1819511c250c2011c0090c5a0fcc01c80470016240c02b88f900de2b8410b808111862404011835912ae2d8c012803f1c21008e04480390cba022c004862d07e6011c005890300ae23e40378ae1042e02049c183690046088410e884b118600d460c8d6b14864fd419583d50ac6097404780070c82059a044c009011618b41f98039008e002c481805711f201bc570821701024e0c0168369004606240b6890d10e624243e587370e023a140358089183235ac22a83d503224272044c039008e002c48688731206212c4618901001218b41f9808b06b24bbc5b18c5d1b62066c22a4081938a0e5419481dc80df00240378081270615a4564408181020022037c039008e002c481805711f201bc0448bad22da2cd2044c06f0072011c1b480290cba002403b8569004602b2037c06f005200e4023800906263622037c029001201bc040c569175901be00480570072011c005890306b2230c480862d07e62d8c18980251c29015e004807700ae15a468540578072011c03b806f00ae341a037c03900ee00f44fb8047001624243e58009004a09443e6405780ee27dc01f8008807300e46ab80090ad218b41f9808b170a2eb45bd9265166900e6004808b00de36b400589090f9600e465b8569239a383201cc06f174e2afc004800b1212234c0b68ddf01020c4c0128e0d1c1600fc0108e0880474e0c016801d0ca60e941598137217a040200bc6c10d7a037a00ac6bd011a3412004c00903ae04546cf4009811630b40048e070046075c0458015001624044818e0307e601dc00980171bfe010c897863f24a205fa011c0091c0e0fcc62b80770026022c00b88e30e3201bc021800b2aba05fc481841d1096216c0574009a43600240118039286d008e00b88e3001201dc00b80890dea51140ab9023096e048c09980570045022600494450073022c0218016801301dc8dc80170072085c90d92e910a224341f6808b00160054004806e8073486c0e9860300de005c4c58c5900922f5c0b68c49010215940a5803918b61c0408f406f811600d40238d46802f04ec0458c2d00ee46ec00b806f0c0630641ac8081011231842ed8793211a3e7448189091202046410b87cb239a24645eb8c5902da011c4ab8c4918b61db41c880a718b902260378603022a030a037c01700ee004c62b817f06b201bc6ff8089011a381c00583f315c2255c4819253174a088470088c310b6020408d819507aa098c32083f706e2001a044c06f1bfe011c0468e0680df022c00b817f1b56381455d808109ce01bc7008ba5171e32d47ec80891c0501be33b8077002601bc6a2865d015101be5d28b7d00de381a00bc017015602c46ff806f174902c608a80168157180c0624017802e022c05a8bba802f022c03b80c5016a005c6a68e19015601d200bc08b00ee005c6738db51a5e02ae5be8034802f1c5c04580b106ae02ac01a8e0f1c0e07449938329065e32fc2578533002e1c92055cb7d018e02ac438917b197d031e70381d10156119465f40c5816a022c6158c0518be03146308015006a1dbc98c88eb015647345eb40c5811a030e62c806f163902d605a921b022a1df46cf40b5816a104c39e85c702da04ec061808b016a171c09d84410f0604242098e0311de098c70040c3811611041b3912b0c0623bc0888c5a816b)))) (q (q (ReplayFast.packedGroup 6 0x1e0248047005e002c481884b002a001c08c92ef02da01ac004802306e6230c013804d892a550433940279f52009c1ea84530b2e09f473840279de61bfcab39004800f001c013802d009d001e0388007092a011c011808f009200bc0058909111a05b403584f4800f00bc37f8007009a08a4034400780da062401780470736002c481884b002a008c04780492ace0f5403a800900f2082c0038201010e01ac032837b06b60212032c3d5000e023c1cd917d213a03f4032408784160f540ea8666810b45f4032c065092e12640b3830122b501e602380232ace0f5401780a10146002c481808f0092005442588c307361bfc16580f500d601e413e800700ca080404291411fbe44dc845849709320c0407e8166810b019415c830726365504411864109324b0400092f502ea427203cc3d5052a0974034407585c209d4147800721ee45fc7fb909f229201941008221092e03f4183816680db00bc02486ff2afe4012034d63f0b35015e10b8056809300543db802f056e0054023802f02da008c00589031096230c37f848700920174034811902420dec3aa835516be00cc2818a690a76123a034c05d090e0d1448f806c8093012403687610ec601d40a84049802a0dcc7798003008e00bc0b680490046023c00589090f96240c461839b00d2006c07c85890d4201e4651800918462b8432086010442087460b8c1312ea307c38484c702ce422203cc04700d216241b58075808e002c481884b002a4bbc08c859d092a230c330863b0f061d9a034c01506e63bcc023802f090e002c481884b0f7200cc25c862f008e01a4a1b4049808e00bc1a383950091015e570801480870ad43084015808e002c48188c3005e1bfc03b80150f9a550424a963f008e005400180750012002c48188c300ee063c10b87cd005e550424a86ff0cba1e2c0b687830046010c01f87a300ae4f543498ef30ad2401436382ed010a559ca21942280eb011c0058903118601dc00a809d0f990056023826f00290126a0d87830815010e2ff80da802b01dc0218093012a25ac4788014808701dc03a8003008e00bc243800b1206230c02193150e06012400d80790a3e3f9c8f780458f06011203cc01b0016010c3298901245e19743c580090c02008c2c48bed011e1a842ec857b17ea1b1c55a924f098e1e0c2f280ff2151012600589090f96012400485ff01b601a62b586dc8093168c3b08d5d0d0d003600d800d1ed1010e2e3802f800600bc021804880831db4235402f808600bc020817f0bfe0024651802f02fe011c00585ff0012161448188c300d23272020c0470f06002c48188c300ee010404380090b0a0224011808f0bb6011408c908d00f101162c28faf28da55fc26784951ec601143304089805e328a043c5ff00830104021c0470016240c03b802f0836010c043821f097e1a4498a80090c0245d45ea8bdf06b21db42bd8f7c810f01dc023800b0f1612fc0048601179615a43c18086808700bc03b841b008e002c481884b11864ab4331875506f24c543e6404180922f6400a802f008e002c481884b00ee45940fe402f8cba0104021804901120234017808b0e5502362ff80091f5e022e03b80968113010c02483330086012439580470016240c461809c80871e2c020865d008e002c25f80430f0600243008b0f010f01dc48188f90216360c5f44041810e0104023952903f24e0a020c047042e021c03b80410cba0f5440c800b1206230c0448049256244043348663092a18eca1581650b2e167c00487a10eba049c300856b0abe05643718bf48113085c03b80470016240c46183672202198c5708c890c762f2c3c38601276a0022043c0470016240c46183670cba1e2c011808700120224329856907aa121403588af04c6438c7d6909d0bce17948c391fb23110226024872a810f011c1b38faf1f46036424983d503fe11042d887312ab9020e0218a8a810312fc00a406f8b1a12fc543405982e20022022c63b276900e68b292ee803f007cad8808100de4db48f680390eee016404394af011e56841468089167e020c075804480b356c402c8087a95e4abc30c936d23da1ddc059810f026a073a02cd36d011200e4ad187330ad613c42b1808f2b624ce4022803900ee016401e4045810205dc03787770106021c04880451f6d0226a5786b712d9021e043808901160b3487d84ed21f9022e8a584ed0249022604384ef09d6049416690fe810f022404382cd1d9613a476440899d560b34763408382ee020c0448eab05a6390a044c08705a639242748e44810f3ab42748eb08107020c27784eb06de43fa041d22109da43ec1698f8481034db414891ec807300e4037d1ed050e4db201cc03923da0a349b64039872a00e43bb82f10ad64674022c61f02b5007e8f683d707d2007a01cd5b100ee096a00fc0392b4647b400f807721da137c0a39339092a12fc00480450c02014a02cc1391671014e58d857b00a500e6ad191ed003e01dc87684df26da0a4413d8287051a1ddc99c85310ad614bc2ad86392a161e8c30f886505e2106c01c8045011e125425c8599037615e43b0876500a60cdc26080f300dd00e603b805900720a8c45b406f829a0112029cb1316362c8459183570eea24c201cc2731ed100ae61486030c02369c25f8008804752bc03b80230072158c1c5804700a5) (q (ReplayFast.packedGroup 6 0x1dc0358087009e011402081d700010106020864301dd00de04d816d028601ac09586c9034615a4039806d00f200dc3018046806f01dc2b48083000201ac043864306ba01cc3f88569006e43e4a6e8b5d1092217424a837b0c06017431a841f0d9e002201bc00100d6021c03987f10ad215e4321835d0c06017420f92c70cc2230411f88530b49003e03b806b010e15a412491c9013a000431e800f04ee1b0c138808f0dee00dc179898f00e604ac04180670646497c2bc806d098e1a0446788f501170d641ab804080db180c032406780ee023c3ae8067098e180c03640678c7a1a0446788c3109656fc24a859d0232180c0fe40378122000c00786c3011e09ec0358087013a000431e8077239200dc026804f003202143b9835d00ce1e0403180d70671019e191925f0af2024a01bc09d0122000c37b800f0d86000403591c90492021c04580a1003a00dc92f857900ce087ca4488c125e6010432a800a80cf15e431e8045007e0d643b990a116ba1c0424a87ad0bda04ca01bc08f00d6021c31e875d0ed21e0401b801b098e1a0446788c3022d00de047863d043e522446088cd0d02131c01b828b00cd028600289652705024603591c90b6a1d6c32c8322811701dc545400f8dee01ac19f826900524f6c05e808b0eba01ac19f82692756007410191c900ee028420d80a5069a10ec2b7800f01210286035833f04d200c4016802923920d1c9a987c681170274000806b010e0cfc134820f041a4e4409593ab239216d400180290c7a01dc12493b524be065c00485790e02428422e88cf1186235ca4494d101161804039408b81160d5c042409d80d61bd435d91991abd02663d687b10e020fc2035d26101d21bdc2b28099062e4a241a6806b2a1a03640a5844a80d71bdc944856900121ac42ff806a81331bdc38e933c812b0054005936f00ad024e44d88df11b621740c0406fa8560022000c00100dd02460008b40800b0004002408d800204f2045c00101c502260008478806f000401b408780021c92042c0012bf1020e000917280f30004835407580020762039c00100e501c6000921a80db00048f9406b80022b92034c0011505019e0008d7e80cb00046f740638002340202ec0011b7501660008c7c80af00045f1404f80023382026c00119b101260008cc6808f00046ac40458002327a020c0011a5500fe0008c968077000461b40358002309200dc001196500660008c8a802f00045fd401580023152005c0011821000e00080031c4e00040408c7a8007489c000c015000209340018015003201dc0414001800215a400a4001800600040eb8035290600040eb82170016240c00b81192496367a00bc84b0006000400a873300ee0dfc04c8bf2802b075c00b80030002006400d8c2f17b60054638401b8006000430080090076006c30184bf1b6d006e000801b0c0612fc70f403b8c02002400c80010c0612fc660401b802a005a00cc023002e05b400c8237003600ec04780010c521e2c01f918b04e2130c2cc92170a2615a4457403f803208dc011808f002e05b4000801b0c5208d4114839b00ee09b413f8287050a00fcb00905512b6058c1a2403f8046006c37f80b70f4500ee04780010c52000c6a081f1219a0a1c86e401b802e05b400c82370452006c1ea80012706024c7d789932af6294c02c909c8037008c04780010bb22aa49c140198032194c6ab801700162424446839b004605b404786ff059600049c7801b092a14c401f862909ea01040228f951eba09ec146803b1ed63de40fd850709890116011808f002e1bfc00c865302da4e3c00d8495001624244468d57000200fc31484f505960e22020cd570046023c00b816d000200fc31486ff0032194c9c7801b0fd614c416580770f16462c7bf815504c61c4c457856901c100fe37f80190ca6005c011816d271e006c298849500162424446808f05960f5401f822b09e900fe00c86531aae005c011816d011e00042ec806b1552121c9bf401b8ca6008c047801700ee58fc2cb859f039a1d742c483d5028a054c23e40198ca6355c00b802302da023c37f800300ee000400c801b00ba12e4051936b0c52012c29a859f0b9a1d743b2832d0a8a575c05b847d023a09ec1468d410f8e15ac0db8639122623fa017c6f10a4a51aa013c585001100568ec800a800f0bd40c580d48003000457e802e80030124011808f002a011c0058901245e240c46b884b118600bc16580010c822b8411080072a821254013816d28da04bc923806b023214341bd875106b608c403180670b6e28f2013c007008e002c48180151186550424a8001109618d49774007808e002c481884b002a001c9778119118601140004007800201240118c210c0612fc0b54001802a011c0058903000200bc00480491186240437f85ff0c02001c0208661092a58fc0238015005e05b44ab8c4b007e313a003c0090c0218fc31e8c67133e00fc63a4001800e00240248023011e0054023800b120248bc48188d71096230c1cd802f059605b4035802702324d044e88221043a0134aa08641092a18041bd924712ea305c1ad82310002178c2f38823249e572c12a8c1f09d6098c740404d809228e2013c0470016240c024800911860134abf8057005e011c02486ff0b3a58fc802875d0ec21d942c480a30066097419b82e70f45) (ReplayFast.packedGroup 6 0x10422d800d007600ac9b58739116e1bc498a800b00e200ac002800d003e003c03b80030082116c003800915fa4dac39c803b116e165c378931500161b2424a804b008e0184750802900ae1b9c380801500a214c400cc04b00322dd4010810d15da1f744169495218240942d490c280333dcc11c80391741005600f800d000a00ec0208009001e019c034806500da00dc3b880188017002400587ab08cd002e00488691db61eba003c0770006010428e800d007600ac013936b116e3fcc00a800a800700442cf8599000e000c0af4007803e00062cc8589000e008c00091288047003c03b804100c20044025803d0b3e1254003800d008e00ec0048afd00aa014c73e87e3004a1302004c02300c2001400f88e7001100ae02e804880530a1c02440219086204c2c58fcc803b3a4c859802121590066adf863d1182230c46688e90cfa50f400c802a80230a44024400380061bc40268003003a00a40168503001e013c0188e3b00ee030405e8059003e1d9c013891720a20042017c07500f200bc76c4011809200b400e8041050e09ec09680728007003c03b805b00de030405e80610022007c00189170a3a001a02bc28d00910136030804c805f00bc8b3404d817a01bc007801100ee02fc02b80c10ad61474003891700c500460268f8e8013003c02c8011000e51fc00440798036008476a40759da64584012916280b7003c060803109ba016a039c01f00b2030405e800f000e16643d18011122e55d4038c3fb00c501be00f80410095016e02d800d285100e601c801717660c6c5d84039830e0c6c5ce4037806e00e2008c037002101b601b87408003039c000406b806e0a0a001c003000101a601b83c280cf00dc6a04065806e4192031cf0b00010186aa1800080bb1e54000405b8ef2000202cc777000100ae01b802a80af00dc225401f803e0002027d36d000101361f48000809700dc0f84049a3da0002023c00f1569011602590d500423a6a021c00112da006486c4041ab62000201fc6c5000100ee35e80008073104c14140338002568c6b7832f162d00463fc8011268e245a006c6b7000100260138a2d0011002e0068009001600ca008c011122d003e000945d0ef6003c01195b105124f7487684de801f016c000400d801a003c0044037ab46000201ac549122d00be275808e804b13b4047402189de023a00dc4e9011d0066263808e802f175404740098bf6002200ac51f0011003e2908008801b1644004400b8b260022001c0050ab900060eb80010032003401a800b000601dc00b83592992015c03991d6801b0204007400b8016003c37893a9004a01dc00c800b001e003400480210029003677986f1275201843dc851f073a053c25c802d23460034510401580164384000801b00ee1bc400c80150c02016400b802f2bba1a6a017c6010016003c01d802f0476015a010c6f1002a1b64005401980ee0064378954b00164ea400d90e10002008404b80090c02016400b803b005e12bc02b402f843e23443808efd053e471c04f8b951071008600590e10002006c00c86f12a9619449d49383003a00b40de82bf02b2053c38080090c02016400b803b11a2015a00dc569001d006603b800f0102000c00a800b001e005c0eb80010c7e12fc57e8009012a1d641318679034d0056348800e80170064043800f001601dc25f86910012180402b8035002a005c3b8857b06b2075c34780008017075c00786910002008c0478019010e003c03b84bf0012180402b8015002e15ec10f810513ca1c041ab95b50015006637f80190012180403987a2803312fc007400d80860034019400f80e2161400794250001003e0078087000a01dc04180710b0a05ec011801902da2bf403c8211042e006c03989150aed006e01180870112023c038860300ca006c6518002803718240104019801e021c03b808300e201d410f80192911003e8708001001e01d4038895f000601dc041863f043e198c00cc8cb10a245941bf400f80e2257c001807701062bf403c90e1000218fca1584950cc2232c4288038800f492c0044005800e001406c800e800f001c007d4bf0ad201c2003cfaf000e02f403e40078f063c34a0d8006800b52fc0028003001e07d4007800500064ddc38c86ed0ad20064069899508161494a3a4019801e001400186ed00ee04c2007c005000615a43f88347049601ec3ae875b005e165a002c03700ee001400c804f009a0d7436480850082259403580870c86003c76687810132188403b804f00d6021c32180bb002e1c040469514801f01dc01b8005009e01341ae86c9010a15a4009806b010e190c0318565011e113c26385d500121614245914f058e00b48119018800b026c01b8047007e022c0208965001e011403580870c8615a4024806b010e001424a93dd0036113c037400583ae000403580870ee615a4024834d24f219842bc88cb10a200141f1859902320df410b829300fe225c072801a808f075c000808b2991010601b85690082075c000805d00ce00fc41f8495008e17fc0374067808201740eb803700d6021c2b4873300ea000403380690002190c03680092272019c10f82a106b220e442e88d91d6e0b547e5961129a24ca406e8173084a2562036c21f06b216148d4885d11b23f2c689932880cf284423f405d80ee15a40414041806e))) (q (ReplayFast.packedGroup 2 0x408c29495d70a4e1d8401a86c9002a0fec3728701002601a400e8019002e006c02240179ee600cc6584013809601dc0098f73006601ac0218ccc8027005c0da8013166e2ec48368bb2802b239c01a80628017002457e8003008201dc28e800b0eca16242ca805f0a6a29743d091c08017002457e80770006) (q (ReplayFast.packedGroup 1 0xe0028003003e001c004810711ce44a2004c00b0a4a002457e803b001e01dc0038041003e012c006804700c23a840148057000a00442cb802f11ce) (ReplayFast.packedGroup 0 0x9e00fc00f8003017201dc02082730001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39570 : (runProg 6 (evenMask 217) (s39570,get4 s39570 0) p39570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h104 h106 h108 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,Z7151,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1484,(R Z4954 u78 78),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5818,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u84 Z186 84),Z3645,Z7320,(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z4460,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1689 65),Z5195,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z6766,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R Z7550 u52 52),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z4711,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1854,Z5388,Z1854,Z1854⟩,⟨Z2825,(R Z6867 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z644,(R Z4076 u78 78),(R (R Z7750 u28 28) u108 108),Z644⟩,⟨Z1315,(R Z4833 u12 12),Z1315,Z1315⟩,⟨(R Z2105 u42 42),Z5559,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6999 u28 28) u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7184 u108 108),(R u65 Z25 65)⟩,⟨Z884,Z4341,Z884,Z884⟩,⟨Z1558,(R Z4975 u78 78),Z1558,Z1558⟩,⟨(R u127 Z2439 127),Z5841,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3725,Z7367,(R u102 Z289 102)⟩,⟨Z1032,Z4595,Z1032,Z1032⟩,⟨(R u102 Z1739 102),Z5239,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2661,Z6790,Z2661,Z2661⟩⟩,⟨⟨(R u106 Z470 106),Z3967,(R Z7601 u108 108),(R u106 Z470 106)⟩,⟨(R u71 Z1172 71),(R (R Z4745 u12 12) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1914,Z5415,Z1914,Z1914⟩,⟨(R u127 Z2860 127),Z6894,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z705,(R Z4112 u78 78),Z7800,Z705⟩,⟨Z1361,(R Z4873 u12 12),Z1361,Z1361⟩,⟨Z2189,Z5590,Z2189,Z2189⟩,⟨(R u126 Z3208 126),(R Z7049 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7241,(R u1 Z41 1)⟩,⟨Z908,Z4387,Z908,Z908⟩,⟨(R u127 Z1592 127),(R Z4997 u78 78),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2515 57),(R Z6721 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R Z7430 u108 108),(R u71 Z322 71)⟩,⟨Z1070,Z4631,Z1070,Z1070⟩,⟨Z1767,Z5292,Z1767,Z1767⟩,⟨(R u84 Z2710 84),(R Z6816 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z529,(R Z4014 u12 12),(R Z7644 u28 28),Z529⟩,⟨Z1217,(R Z4782 u12 12),Z1217,Z1217⟩,⟨(R u7 Z1996 7),Z5478,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z6925,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z745 71),Z4220,(R (R Z7849 u52 52) u108 108),(R u71 Z745 71)⟩,⟨Z1389,(R Z4894 u12 12),Z1389,Z1389⟩,⟨Z2232,Z5643,Z2232,Z2232⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,(R Z7287 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z4411,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1643,(R Z5034 u78 78),Z1643,Z1643⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6744 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,Z7494,(R u7 Z340 7)⟩,⟨Z1105,Z4666,Z1105,Z1105⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨Z2764,(R Z6841 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z586,(R Z4054 u78 78),Z7705,Z586⟩,⟨(R u121 Z1268 121),(R Z4806 u12 12),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2064 104),Z5497,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2961 121),Z6958,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z791,Z4254,Z791,Z791⟩,⟨(R u84 Z1435 84),(R Z4934 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R Z7156 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4302,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1497 u125 125),(R Z4960 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z5823,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3653,Z7332,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),Z4480,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u65 Z1698 65),Z5203,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6771,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3862,Z7572,(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z4716,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1863 104),Z5393,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2832,(R (R Z6879 u52 52) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R Z650 u78 78),(R Z4091 u78 78),(R (R Z7763 u28 28) u108 108),(R Z650 u78 78)⟩,⟨Z1325,(R Z4840 u12 12),Z1325,Z1325⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5563,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3060 121),Z7016,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7195,(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z4347,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1577 u63 63),(R Z4982 u78 78),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2446 127),Z5850,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R Z7381 u52 52),(R u7 Z304 7)⟩,⟨Z1046,Z4600,Z1046,Z1046⟩,⟨(R u102 Z1744 102),Z5277,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u106 Z482 106),(R Z3983 u12 12),(R Z7614 u108 108),(R u106 Z482 106)⟩,⟨Z1182,(R (R Z4749 u12 12) u78 78),Z1182,Z1182⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5427,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2865 127),(R Z6899 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4116 u78 78),(R Z7812 u108 108),(R u7 Z714 7)⟩,⟨Z1368,(R Z4878 u12 12),Z1368,Z1368⟩,⟨Z2196,Z5623,Z2196,Z2196⟩,⟨(R u127 Z3256 127),Z7055,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z7251 u28 28),(R u65 Z62 65)⟩,⟨Z917,Z4393,Z917,Z917⟩,⟨(R u127 Z1598 127),(R Z5021 u78 78),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),(R Z6727 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3782,Z7441,(R u71 Z327 71)⟩,⟨Z1075,Z4640,Z1075,Z1075⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨Z2719,Z6822,Z2719,Z2719⟩⟩,⟨⟨Z541,(R Z4020 u12 12),(R (R Z7650 u28 28) u52 52),Z541⟩,⟨Z1223,(R Z4787 u12 12),Z1223,Z1223⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5483,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2923 104),Z6934,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z751 71),Z4227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1393,(R Z4901 u12 12),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z5676,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3333,Z7087,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,Z7294,(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4422,Z969,Z969⟩,⟨(R Z1654 u128 128),(R Z5039 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6749,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3827,(R Z7508 u108 108),(R u71 Z363 71)⟩,⟨Z1113,Z4676,Z1113,Z1113⟩,⟨Z1820,Z5345,Z1820,Z1820⟩,⟨(R Z2770 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4059 u78 78),Z7715,(R Z596 u108 108)⟩,⟨(R u121 Z1276 121),(R Z4810 u12 12),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5504,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨Z803,Z4262,Z803,Z803⟩,⟨(R u84 Z1440 84),(R Z4939 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z5796,Z2310,Z2310⟩,⟨Z3385,Z7121,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z7167 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4314,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 Z1533 126),(R Z4964 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2427 u63 63),Z5828,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3661,(R Z7341 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1016 84),Z4490,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u65 Z1704 65),Z5214,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z6777 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R Z7588 u28 28),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R (R Z4735 u12 12) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1894 u38 38),Z5398,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2849 u63 63),Z6886,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4099 u78 78),(R (R Z7768 u28 28) u52 52),(R u46 Z656 46)⟩,⟨(R Z1336 u122 122),(R Z4844 u12 12),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2126 121),Z5568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7023 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,Z7208,(R u65 Z33 65)⟩,⟨Z899,Z4355,Z899,Z899⟩,⟨(R u127 Z1583 127),(R Z4986 u78 78),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2461,Z5866,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z310 7),Z3750,Z7405,(R u7 Z310 7)⟩,⟨Z1053,Z4608,Z1053,Z1053⟩,⟨(R u106 Z1752 106),Z5282,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2697,(R Z6802 u108 108),Z2697,Z2697⟩⟩,⟨⟨Z512,(R Z3990 u12 12),(R Z7627 u108 108),Z512⟩,⟨Z1198,(R Z4772 u12 12),Z1198,Z1198⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5439,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2874,Z6910,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z722 7),Z4195,(R Z7821 u52 52),(R u7 Z722 7)⟩,⟨Z1373,(R Z4883 u12 12),Z1373,Z1373⟩,⟨Z2209,Z5628,Z2209,Z2209⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7061,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R Z7261 u108 108),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4399,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5025 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6733,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3787,Z7454,(R u71 Z331 71)⟩,⟨Z1082,Z4650,Z1082,Z1082⟩,⟨Z1790,Z5318,Z1790,Z1790⟩,⟨(R (R Z2743 u54 54) u61 61),Z6830,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z573,(R Z4027 u12 12),(R Z7671 u52 52),Z573⟩,⟨Z1228,(R Z4793 u12 12),Z1228,Z1228⟩,⟨(R u71 Z2019 71),Z5488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6940,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z774,Z4238,Z774,Z774⟩,⟨(R u84 Z1425 84),(R Z4924 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2240 u108 108),Z5684,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7298,Z141⟩,⟨(R u84 Z1000 84),Z4439,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1658 u128 128),(R Z5044 u78 78),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2608 u122 122),Z6756,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3832,(R Z7520 u52 52),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1123,Z4684,Z1123,Z1123⟩,⟨(R (R Z1839 u40 40) u52 52),Z5349,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6852 u108 108),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z609,(R Z4063 u78 78),(R (R Z7728 u52 52) u108 108),Z609⟩,⟨Z1282,(R Z4820 u12 12),Z1282,Z1282⟩,⟨(R u104 Z2074 104),Z5519,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3032 57),Z6976,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z807 u78 78),Z4281,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4945 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5802,Z2336,Z2336⟩,⟨Z3412,Z7127,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7178 u28 28),(R u65 Z20 65)⟩,⟨Z869,Z4334,Z869,Z869⟩,⟨(R u126 Z1544 126),(R Z4971 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2433 127),Z5835,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z247,Z3670,(R Z7351 u52 52),Z247⟩,⟨(R u84 Z1020 84),Z4506,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1728,Z5227,Z1728,Z1728⟩,⟨Z2657,Z6785,Z2657,Z2657⟩⟩,⟨⟨Z440,Z3907,(R (R Z7593 u28 28) u108 108),Z440⟩,⟨(R u71 Z1165 71),(R (R Z4739 u12 12) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1900 102),Z5403,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2853 127),Z6890,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z663,(R Z4104 u78 78),(R Z7780 u52 52),Z663⟩,⟨(R Z1340 u122 122),(R Z4868 u12 12),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5574,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7040,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,Z7220,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4360,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u127 Z1588 127),(R Z4993 u78 78),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6716,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,Z7416,(R u71 Z318 71)⟩,⟨Z1060,Z4623,Z1060,Z1060⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5287,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2702 84),(R Z6808 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z519,(R Z3996 u12 12),Z7636,Z519⟩,⟨(R Z1207 u20 20),(R Z4778 u12 12),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),Z5473,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6920,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4206,(R Z7830 u52 52),(R u71 Z736 71)⟩,⟨Z1379,(R Z4887 u12 12),Z1379,Z1379⟩,⟨Z2214,Z5633,Z2214,Z2214⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7268 u108 108),(R u65 Z70 65)⟩,⟨Z943,Z4406,Z943,Z943⟩,⟨Z1634,(R Z5030 u78 78),Z1634,Z1634⟩,⟨(R u121 Z2551 121),(R Z6738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3805,(R Z7470 u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4655,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1799,Z5325,Z1799,Z1799⟩,⟨Z2749,(R Z6835 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z578,(R Z4036 u12 12),(R Z7690 u28 28),Z578⟩,⟨(R u57 Z1242 57),(R Z4797 u12 12),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5492,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6950,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z782,Z4244,Z782,Z782⟩,⟨Z1430,(R Z4930 u78 78),Z1430,Z1430⟩,⟨Z2250,Z5690,Z2250,Z2250⟩,⟨Z3357,(R Z7103 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3635,Z7309,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1004 84),Z4446,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u1 Z1668 1),(R Z5051 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z6761,Z2629,Z2629⟩⟩,⟨⟨Z387,Z3839,Z7532,Z387⟩,⟨Z1127,Z4695,Z1127,Z1127⟩,⟨Z1847,Z5382,Z1847,Z1847⟩,⟨(R u126 Z2813 126),Z6860,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z621,(R Z4067 u78 78),(R (R Z7739 u28 28) u52 52),Z621⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4829 u12 12),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6988 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z811,Z4286,Z811,Z811⟩,⟨(R Z1473 u61 61),(R Z4949 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5809,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,(R Z7136 u28 28),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,Z7152,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1487,(R Z4957 u78 78),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5819,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u84 Z187 84),Z3647,(R Z7322 u28 28),(R u84 Z187 84)⟩,⟨(R u84 Z1009 84),Z4461,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u65 Z1692 65),Z5200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6767,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z405 1),Z3859,(R Z7561 u108 108),(R u1 Z405 1)⟩,⟨(R u7 Z1137 7),Z4712,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1856 104),Z5390,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2826,(R Z6870 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R Z646 u78 78),(R Z4086 u78 78),(R Z7751 u28 28),(R Z646 u78 78)⟩,⟨Z1316,(R Z4834 u12 12),Z1316,Z1316⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5560,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7002,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z7185,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4342,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1559,(R Z4976 u78 78),Z1559,Z1559⟩,⟨(R u127 Z2441 127),Z5845,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3727,(R Z7373 u108 108),(R u102 Z292 102)⟩,⟨Z1038,Z4596,Z1038,Z1038⟩,⟨(R u106 Z1740 106),Z5243,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2662,(R Z6791 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z3974 u12 12) u78 78),Z7605,(R u106 Z476 106)⟩,⟨(R u71 Z1174 71),(R (R Z4746 u12 12) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1923,Z5423,Z1923,Z1923⟩,⟨(R u127 Z2862 127),Z6895,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4113 u78 78),(R Z7801 u52 52),(R u7 Z707 7)⟩,⟨(R Z1363 u28 28),(R Z4874 u12 12),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2191,Z5591,Z2191,Z2191⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z7050,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7244 u108 108),(R u1 Z43 1)⟩,⟨Z909,Z4389,Z909,Z909⟩,⟨(R u127 Z1594 127),(R Z4998 u78 78),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2518 57),Z6723,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3776,Z7431,(R u71 Z324 71)⟩,⟨Z1072,Z4632,Z1072,Z1072⟩,⟨Z1770,Z5293,Z1770,Z1770⟩,⟨(R u84 Z2711 84),Z6818,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z535,(R Z4016 u12 12),(R Z7645 u28 28),Z535⟩,⟨(R u84 Z1219 84),(R Z4784 u12 12),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),Z5479,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2914 104),Z6926,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z746 71),Z4223,(R (R Z7851 u52 52) u108 108),(R u71 Z746 71)⟩,⟨Z1390,(R Z4895 u12 12),Z1390,Z1390⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨Z3323,Z7076,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3609,(R (R Z7288 u52 52) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z4412,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1644,(R Z5036 u78 78),Z1644,Z1644⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6745,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3824,(R Z7497 u108 108),(R u7 Z342 7)⟩,⟨Z1107,Z4667,Z1107,Z1107⟩,⟨Z1816,Z5340,Z1816,Z1816⟩,⟨(R Z2766 u125 125),(R Z6842 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z593,(R Z4055 u78 78),(R Z7708 u108 108),Z593⟩,⟨(R u121 Z1270 121),(R Z4807 u12 12),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5499,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2962 121),Z6959,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z794,Z4255,Z794,Z794⟩,⟨(R u84 Z1437 84),(R Z4935 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2297 46),Z5792,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z7157,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4303,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1498 u125 125),(R Z4961 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2423,Z5824,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3654,(R Z7333 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z4484,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u65 Z1700 65),Z5206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6772,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z4722,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1868 u108 108),Z5394,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2837,(R Z6880 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z651,(R Z4092 u78 78),(R (R (R Z7764 u28 28) u52 52) u108 108),Z651⟩,⟨Z1326,(R Z4841 u12 12),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z5564,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z7018 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7198 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z4348,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1578 u63 63),(R Z4983 u78 78),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2449,Z5855,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z306 7),Z3738,(R (R Z7393 u52 52) u108 108),(R u7 Z306 7)⟩,⟨Z1047,Z4602,Z1047,Z1047⟩,⟨(R u106 Z1746 106),Z5278,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,Z6798,Z2693,Z2693⟩⟩,⟨⟨(R u106 Z486 106),(R Z3984 u12 12),(R Z7616 u52 52),(R u106 Z486 106)⟩,⟨Z1191,(R Z4768 u12 12),Z1191,Z1191⟩,⟨(R u102 Z1956 102),Z5429,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2866 127),Z6900,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4190,(R (R Z7813 u52 52) u108 108),(R u7 Z716 7)⟩,⟨Z1369,(R Z4879 u12 12),Z1369,Z1369⟩,⟨Z2198,Z5625,Z2198,Z2198⟩,⟨(R u127 Z3257 127),Z7056,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R Z7253 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z928,Z4394,Z928,Z928⟩,⟨Z1600,(R Z5022 u78 78),Z1600,Z1600⟩,⟨(R u121 Z2538 121),(R Z6729 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3783,(R Z7446 u28 28),(R u71 Z328 71)⟩,⟨Z1076,Z4642,Z1076,Z1076⟩,⟨Z1787,Z5300,Z1787,Z1787⟩,⟨Z2735,(R Z6825 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z543,(R Z4022 u12 12),Z7660,Z543⟩,⟨(R u84 Z1225 84),(R Z4790 u12 12),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5484,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2926 u128 128),(R Z6936 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z758,Z4228,Z758,Z758⟩,⟨Z1421,(R Z4921 u78 78),Z1421,Z1421⟩,⟨(R Z2237 u108 108),Z5680,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,Z7088,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,Z7295,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z4434,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1655 u128 128),(R Z5040 u78 78),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2589,Z6750,Z2589,Z2589⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3828,(R Z7510 u52 52),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1114,Z4679,Z1114,Z1114⟩,⟨Z1822,Z5346,Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z6847 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4060 u78 78),(R Z7716 u52 52),(R Z597 u108 108)⟩,⟨(R u121 Z1277 121),(R Z4811 u12 12),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5513,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z3020 57),(R Z6967 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z804,Z4266,Z804,Z804⟩,⟨Z1443,(R Z4940 u78 78),Z1443,Z1443⟩,⟨(R Z2321 u61 61),Z5797,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R (R Z7168 u52 52) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4315,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1535 126),(R Z4966 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2428,Z5830,Z2428,Z2428⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3663,Z7346,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),Z4494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1706,Z5215,Z1706,Z1706⟩,⟨Z2652,Z6779,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R Z7589 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R Z4736 u12 12) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1895 u38 38),Z5399,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2850 u63 63),Z6887,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z657,(R Z4100 u78 78),Z7769,Z657⟩,⟨(R Z1337 u122 122),(R Z4845 u12 12),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2128 121),Z5569,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7031 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R Z7211 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z4356,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1584,(R Z4987 u78 78),Z1584,Z1584⟩,⟨(R u46 Z2467 46),Z6713,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R Z7407 u108 108),(R u7 Z315 7)⟩,⟨Z1054,Z4610,Z1054,Z1054⟩,⟨(R u106 Z1753 106),Z5283,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2699 84),(R Z6804 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z514 u12 12),(R Z3991 u12 12),(R (R Z7628 u52 52) u108 108),(R Z514 u12 12)⟩,⟨Z1202,(R Z4775 u12 12),Z1202,Z1202⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5445,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2878,(R Z6913 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z723 7),Z4198,(R Z7827 u108 108),(R u7 Z723 7)⟩,⟨Z1375,(R Z4884 u12 12),Z1375,Z1375⟩,⟨Z2210,Z5629,Z2210,Z2210⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7062,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7262,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z4400,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5026 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6734,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R Z7459 u52 52),(R u71 Z332 71)⟩,⟨Z1088,Z4651,Z1088,Z1088⟩,⟨Z1791,Z5319,Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z6831,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z574,(R Z4028 u12 12),(R Z7676 u52 52),Z574⟩,⟨Z1232,(R Z4794 u12 12),Z1232,Z1232⟩,⟨(R u71 Z2021 71),Z5489,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z6942 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z778,Z4239,Z778,Z778⟩,⟨Z1426,(R Z4925 u78 78),Z1426,Z1426⟩,⟨Z2241,Z5685,Z2241,Z2241⟩,⟨Z3352,Z7099,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3619,Z7300,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z4440,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1659,(R Z5045 u78 78),Z1659,Z1659⟩,⟨(R Z2611 u122 122),Z6757,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R Z7524 u28 28),(R u71 Z368 71)⟩,⟨Z1124,Z4686,Z1124,Z1124⟩,⟨(R (R Z1843 u40 40) u52 52),Z5354,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z2807 126),(R Z6854 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z615,(R Z4064 u78 78),(R Z7729 u108 108),Z615⟩,⟨Z1288,(R Z4822 u12 12),Z1288,Z1288⟩,⟨(R u104 Z2075 104),Z5524,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3033 57),(R Z6978 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z808 u78 78),Z4282,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4946 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z5804,Z2339,Z2339⟩,⟨Z3413,(R Z7130 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7179,(R u65 Z21 65)⟩,⟨Z871,Z4335,Z871,Z871⟩,⟨(R Z1547 u78 78),(R Z4972 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2434,Z5838,Z2434,Z2434⟩⟩,⟨⟨Z268,Z3703,(R Z7355 u28 28),Z268⟩,⟨(R u84 Z1021 84),Z4590,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5228,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2658,Z6786,Z2658,Z2658⟩⟩,⟨⟨Z446,Z3939,(R Z7594 u28 28),Z446⟩,⟨(R u71 Z1167 71),(R (R Z4742 u12 12) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1902 102),Z5405,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2855,(R Z6891 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u46 Z665 46),(R Z4106 u78 78),(R (R Z7792 u52 52) u108 108),(R u46 Z665 46)⟩,⟨Z1341,(R Z4869 u12 12),Z1341,Z1341⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5575,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7041,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7223 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4374,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u127 Z1589 127),(R Z4994 u78 78),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,Z6717,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3760,(R Z7419 u108 108),(R u71 Z319 71)⟩,⟨Z1062,Z4624,Z1062,Z1062⟩,⟨(R u102 Z1757 102),Z5288,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2705 84),Z6810,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z522,(R Z3998 u12 12),(R Z7639 u108 108),Z522⟩,⟨(R u84 Z1209 84),(R Z4779 u12 12),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z5474,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6921,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4207,(R Z7832 u52 52),(R u71 Z739 71)⟩,⟨Z1384,(R Z4889 u12 12),Z1384,Z1384⟩,⟨Z2226,Z5636,Z2226,Z2226⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7274 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),Z4407,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1637,(R Z5031 u78 78),Z1637,Z1637⟩,⟨Z2556,Z6740,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z336 7),Z3806,(R Z7472 u52 52),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4658,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1805,Z5327,Z1805,Z1805⟩,⟨Z2757,(R Z6837 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z580,(R Z4038 u12 12),(R (R Z7693 u28 28) u108 108),Z580⟩,⟨(R u57 Z1245 57),(R Z4801 u12 12),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5494,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u121 Z2955 121),Z6953,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4246,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u84 Z1431 84),(R Z4931 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3641,(R Z7310 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z1005 84),Z4448,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u1 Z1672 1),(R Z5052 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6762 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z3840,Z7539,(R u1 Z389 1)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨Z1848,Z5383,Z1848,Z1848⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6861 u52 52),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z625,(R Z4068 u78 78),(R Z7741 u28 28),Z625⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4830 u12 12),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5553,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z6990 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1475,(R Z4950 u78 78),Z1475,Z1475⟩,⟨(R (R Z2346 u110 110) u125 125),Z5811,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,(R Z7141 u108 108),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z7154 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1495 u125 125),(R Z4958 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5820,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩⟩,⟨⟨Z189,Z3649,Z7326,Z189⟩,⟨(R u84 Z1010 84),Z4462,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u65 Z1694 65),Z5201,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6768,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R (R Z7562 u52 52) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z4714,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1857 104),Z5391,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2828,(R Z6872 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R Z647 u78 78),(R Z4088 u78 78),(R (R Z7752 u28 28) u52 52),(R Z647 u78 78)⟩,⟨Z1317,(R Z4835 u12 12),Z1317,Z1317⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5561,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3058 121),Z7009,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,Z7190,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z4343,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1564,(R Z4977 u78 78),Z1564,Z1564⟩,⟨(R u127 Z2443 127),Z5847,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R Z294 u78 78),Z3732,Z7377,(R Z294 u78 78)⟩,⟨Z1041,Z4598,Z1041,Z1041⟩,⟨Z1741,Z5250,Z1741,Z1741⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨Z480,(R (R Z3976 u12 12) u78 78),(R Z7608 u108 108),Z480⟩,⟨(R u71 Z1175 71),(R (R Z4747 u12 12) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5424,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2863,(R Z6897 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z710 7),(R Z4114 u78 78),Z7802,(R u7 Z710 7)⟩,⟨(R Z1364 u28 28),(R Z4876 u12 12),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2193,Z5617,Z2193,Z2193⟩,⟨(R u127 Z3254 127),Z7052,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,Z7245,(R u1 Z44 1)⟩,⟨Z910,Z4391,Z910,Z910⟩,⟨(R u127 Z1595 127),(R Z4999 u78 78),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2524 57),Z6724,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3778,Z7437,(R u71 Z325 71)⟩,⟨Z1073,Z4635,Z1073,Z1073⟩,⟨Z1771,Z5294,Z1771,Z1771⟩,⟨(R u84 Z2712 84),(R Z6819 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z538,(R Z4018 u12 12),(R Z7646 u28 28),Z538⟩,⟨(R u84 Z1220 84),(R Z4785 u12 12),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5481,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2916 104),(R Z6928 u108 108),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z748 71),Z4224,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1391,(R Z4898 u12 12),Z1391,Z1391⟩,⟨Z2234,Z5673,Z2234,Z2234⟩,⟨Z3326,(R Z7078 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R Z7289 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z4415,Z958,Z958⟩,⟨Z1646,(R Z5037 u78 78),Z1646,Z1646⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6746 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3825,Z7505,(R u71 Z361 71)⟩,⟨Z1108,Z4668,Z1108,Z1108⟩,⟨Z1817,Z5343,Z1817,Z1817⟩,⟨(R Z2767 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4056 u78 78),Z7712,(R Z594 u108 108)⟩,⟨(R u121 Z1271 121),(R Z4808 u12 12),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5501,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z801,Z4258,Z801,Z801⟩,⟨(R u84 Z1438 84),(R Z4937 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2299 46),Z5793,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,(R Z7114 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3447,(R Z7159 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1499 u125 125),(R Z4962 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2424 u63 63),Z5825,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3656,Z7334,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1014 84),Z4486,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u65 Z1701 65),Z5208,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z6773,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z3864,Z7581,(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z4724,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1871,Z5395,Z1871,Z1871⟩,⟨Z2838,Z6884,Z2838,Z2838⟩⟩,⟨⟨Z653,(R Z4095 u78 78),(R (R Z7765 u28 28) u108 108),Z653⟩,⟨Z1328,(R Z4842 u12 12),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z5566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7019,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7200 u52 52),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1579 u63 63),(R Z4984 u78 78),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,Z5857,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),Z3739,Z7403,(R u7 Z308 7)⟩,⟨Z1049,Z4604,Z1049,Z1049⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5279,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2695,Z6799,Z2695,Z2695⟩⟩,⟨⟨(R Z487 u78 78),(R Z3986 u12 12),Z7617,(R Z487 u78 78)⟩,⟨Z1196,(R Z4769 u12 12),Z1196,Z1196⟩,⟨(R u102 Z1957 102),Z5434,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2868 127),Z6902,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4191,(R Z7814 u108 108),(R u7 Z719 7)⟩,⟨Z1370,(R Z4880 u12 12),Z1370,Z1370⟩,⟨Z2204,Z5626,Z2204,Z2204⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7057,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R Z7255 u28 28) u52 52),(R u65 Z64 65)⟩,⟨Z932,Z4396,Z932,Z932⟩,⟨Z1606,(R Z5023 u78 78),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R (R Z7449 u28 28) u108 108),(R u71 Z329 71)⟩,⟨Z1077,Z4643,Z1077,Z1077⟩,⟨Z1788,Z5304,Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6827 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z544,(R Z4024 u12 12),(R Z7663 u108 108),Z544⟩,⟨(R u84 Z1226 84),(R Z4791 u12 12),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2016 71),Z5485,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6937,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z761,Z4231,Z761,Z761⟩,⟨(R u84 Z1422 84),(R Z4922 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2238 u108 108),Z5681,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7095,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,Z7296,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),Z4436,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1656 u128 128),(R Z5042 u78 78),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2602,Z6753,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z365 71),Z3829,Z7515,(R u71 Z365 71)⟩,⟨Z1116,Z4682,Z1116,Z1116⟩,⟨Z1827,Z5347,Z1827,Z1827⟩,⟨(R u126 Z2800 126),Z6848,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4061 u78 78),(R Z7719 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1279 121),(R Z4818 u12 12),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5514,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z3021 57),(R Z6972 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z805 u78 78),Z4278,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1447,(R Z4943 u78 78),Z1447,Z1447⟩,⟨Z2332,Z5798,Z2332,Z2332⟩,⟨Z3388,(R Z7124 u108 108),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z7169 u108 108),(R u1 Z18 1)⟩,⟨Z859,Z4322,Z859,Z859⟩,⟨(R u126 Z1539 126),(R Z4967 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2430 127),Z5832,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3665,Z7347,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1018 84),Z4498,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,Z5218,Z1712,Z1712⟩,⟨Z2655,Z6782,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R Z7590 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R (R Z4737 u12 12) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1897,Z5400,Z1897,Z1897⟩,⟨(R Z2851 u63 63),Z6888,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4102 u78 78),(R Z7772 u108 108),(R u46 Z659 46)⟩,⟨(R Z1338 u122 122),(R Z4846 u12 12),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2171 106),Z5570,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3106,(R (R Z7032 u52 52) u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7213 u52 52),Z35⟩,⟨(R u84 Z902 84),Z4358,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1585,(R Z4988 u78 78),Z1585,Z1585⟩,⟨(R (R Z2479 u40 40) u64 64),Z6714,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3754,Z7408,(R u7 Z316 7)⟩,⟨Z1056,Z4614,Z1056,Z1056⟩,⟨Z1754,Z5285,Z1754,Z1754⟩,⟨Z2700,Z6806,Z2700,Z2700⟩⟩,⟨⟨(R Z515 u12 12),(R Z3992 u12 12),(R Z7629 u108 108),(R Z515 u12 12)⟩,⟨(R Z1203 u20 20),(R Z4776 u12 12),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5446,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6918,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4199,(R (R Z7828 u52 52) u108 108),(R u7 Z725 7)⟩,⟨Z1376,(R Z4885 u12 12),Z1376,Z1376⟩,⟨Z2212,Z5630,Z2212,Z2212⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7064 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R Z7263 u52 52),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4402,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5027 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6735,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3801,Z7461,(R u71 Z333 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4652,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1794,Z5320,Z1794,Z1794⟩,⟨(R Z2745 u61 61),Z6832,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z575,(R Z4030 u12 12),(R (R Z7683 u52 52) u108 108),Z575⟩,⟨Z1235,(R Z4795 u12 12),Z1235,Z1235⟩,⟨(R u71 Z2022 71),Z5490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6943,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4240,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u84 Z1428 84),(R Z4928 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2247,Z5687,Z2247,Z2247⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,(R Z7303 u108 108),(R Z163 u12 12)⟩,⟨(R u84 Z1002 84),Z4442,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u1 Z1663 1),(R Z5047 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u122 122),Z6758,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3835,(R (R Z7527 u28 28) u108 108),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1125,Z4687,Z1125,Z1125⟩,⟨(R (R Z1844 u40 40) u52 52),Z5355,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 Z2809 126),Z6857,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z618,(R Z4065 u78 78),(R Z7734 u28 28),Z618⟩,⟨Z1296,(R Z4823 u12 12),Z1296,Z1296⟩,⟨(R u104 Z2076 104),Z5525,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3034 57),(R Z6980 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z809,Z4283,Z809,Z809⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4947 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5805,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3415,(R (R Z7133 u28 28) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7181,(R u65 Z22 65)⟩,⟨Z873,Z4339,Z873,Z873⟩,⟨Z1553,(R Z4973 u78 78),Z1553,Z1553⟩,⟨(R u127 Z2435 127),Z5839,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3716,(R (R Z7358 u28 28) u108 108),(R Z269 u38 38)⟩,⟨(R u84 Z1022 84),Z4592,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5231,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2659,Z6787,Z2659,Z2659⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3947,(R (R Z7595 u28 28) u52 52),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1169 71),(R (R Z4743 u12 12) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1903 102),Z5412,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2856 127),Z6892,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4107 u78 78),Z7797,(R u46 Z667 46)⟩,⟨Z1355,(R Z4870 u12 12),Z1355,Z1355⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5584,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7046,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,Z7224,(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4385,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1590,(R Z4995 u78 78),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3762,(R Z7421 u52 52),(R u71 Z320 71)⟩,⟨Z1064,Z4627,Z1064,Z1064⟩,⟨(R u106 Z1758 106),Z5289,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2707 84),Z6811,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z523,(R Z4002 u12 12),(R Z7641 u52 52),Z523⟩,⟨(R u84 Z1213 84),(R Z4780 u12 12),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1993 7),Z5475,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6922 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4218,(R Z7837 u108 108),(R u71 Z740 71)⟩,⟨Z1386,(R Z4890 u12 12),Z1386,Z1386⟩,⟨Z2228,Z5639,Z2228,Z2228⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z7276 u52 52),Z87⟩,⟨(R u84 Z945 84),Z4408,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1638,(R Z5032 u78 78),Z1638,Z1638⟩,⟨Z2560,Z6741,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z337 7),Z3809,(R (R Z7484 u52 52) u108 108),(R u7 Z337 7)⟩,⟨Z1103,Z4659,Z1103,Z1103⟩,⟨Z1813,Z5332,Z1813,Z1813⟩,⟨Z2758,(R Z6839 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z583,(R Z4040 u12 12),(R (R Z7695 u28 28) u52 52),Z583⟩,⟨(R u57 Z1248 57),(R Z4804 u12 12),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5495,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u121 Z2956 121),(R Z6955 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z784 u12 12),Z4247,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1432,(R Z4932 u78 78),Z1432,Z1432⟩,⟨(R (R Z2264 u12 12) u42 42),Z5789,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3642,Z7313,(R u84 Z183 84)⟩,⟨(R u84 Z1006 84),Z4450,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u1 Z1674 1),(R Z5054 u78 78),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),Z6764,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3841,(R Z7542 u108 108),(R u1 Z392 1)⟩,⟨Z1129,Z4703,Z1129,Z1129⟩,⟨(R u104 Z1850 104),Z5384,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u126 Z2816 126),(R Z6865 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z638,(R Z4071 u78 78),(R (R Z7744 u28 28) u108 108),Z638⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4831 u12 12),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2097 57),Z5556,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),(R Z6994 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1476,(R Z4952 u78 78),Z1476,Z1476⟩,⟨(R Z2347 u125 125),Z5814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7155,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4300,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1496 u125 125),(R Z4959 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z5821,Z2401,Z2401⟩⟩,⟨⟨Z194,Z3651,(R Z7328 u108 108),Z194⟩,⟨(R u84 Z1011 84),Z4478,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u65 Z1695 65),Z5202,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R Z6769 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z4715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1860,Z5392,Z1860,Z1860⟩,⟨Z2831,(R Z6878 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z649 u78 78),(R Z4090 u78 78),(R (R Z7755 u28 28) u108 108),(R Z649 u78 78)⟩,⟨Z1322,(R Z4836 u12 12),Z1322,Z1322⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5562,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3059 121),(R Z7012 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7191,(R u65 Z28 65)⟩,⟨(R Z888 u20 20),Z4344,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1574,(R Z4979 u78 78),Z1574,Z1574⟩,⟨(R u127 Z2444 127),Z5848,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3735,(R Z7379 u108 108),(R u7 Z302 7)⟩,⟨Z1044,Z4599,Z1044,Z1044⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5251,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2664,Z6795,Z2664,Z2664⟩⟩,⟨⟨(R u106 Z481 106),(R Z3982 u12 12),Z7612,(R u106 Z481 106)⟩,⟨Z1177,(R (R Z4748 u12 12) u78 78),Z1177,Z1177⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5425,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2864,Z6898,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z713 7),(R Z4115 u78 78),(R Z7804 u108 108),(R u7 Z713 7)⟩,⟨(R Z1365 u28 28),(R Z4877 u12 12),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨(R u127 Z3255 127),Z7054,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R Z7250 u28 28),(R u1 Z45 1)⟩,⟨Z915,Z4392,Z915,Z915⟩,⟨(R u127 Z1597 127),(R Z5000 u78 78),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2525 57),Z6725,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3780,(R Z7440 u108 108),(R u71 Z326 71)⟩,⟨Z1074,Z4639,Z1074,Z1074⟩,⟨Z1773,Z5296,Z1773,Z1773⟩,⟨Z2713,Z6821,Z2713,Z2713⟩⟩,⟨⟨Z540,(R Z4019 u12 12),(R (R Z7648 u28 28) u108 108),Z540⟩,⟨(R u84 Z1221 84),(R Z4786 u12 12),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5482,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u104 Z2920 104),Z6931,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z749 71),Z4226,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1392,(R Z4899 u12 12),Z1392,Z1392⟩,⟨Z2235,Z5674,Z2235,Z2235⟩,⟨Z3327,Z7081,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3612,Z7293,(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z4416,Z961,Z961⟩,⟨Z1649,(R Z5038 u78 78),Z1649,Z1649⟩,⟨(R (R Z2585 u54 54) u58 58),Z6748,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3826,Z7506,(R u71 Z362 71)⟩,⟨Z1110,Z4675,Z1110,Z1110⟩,⟨Z1818,Z5344,Z1818,Z1818⟩,⟨(R Z2769 u125 125),(R Z6845 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4058 u78 78),(R Z7714 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1274 121),(R Z4809 u12 12),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5503,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6964,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z802,Z4259,Z802,Z802⟩,⟨Z1439,(R Z4938 u78 78),Z1439,Z1439⟩,⟨(R u46 Z2304 46),Z5794,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3384,Z7120,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7162,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4307,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1530 126),(R Z4963 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2426 u63 63),Z5826,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3658,Z7337,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),Z4488,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u65 Z1703 65),Z5213,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z6775 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R Z7584 u108 108),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z4734 u12 12) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1893 u38 38),Z5397,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2848,Z6885,Z2848,Z2848⟩⟩,⟨⟨Z654,(R Z4096 u78 78),(R (R Z7766 u28 28) u52 52),Z654⟩,⟨Z1331,(R Z4843 u12 12),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z5567,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7020 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7205 u28 28),(R u65 Z32 65)⟩,⟨Z897,Z4354,Z897,Z897⟩,⟨Z1580,(R Z4985 u78 78),Z1580,Z1580⟩,⟨(R u46 Z2458 46),Z5864,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u7 Z309 7),Z3742,Z7404,(R u7 Z309 7)⟩,⟨Z1051,Z4607,Z1051,Z1051⟩,⟨(R u102 Z1750 102),Z5280,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u84 Z2696 84),Z6800,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z493,(R Z3988 u12 12),(R Z7619 u108 108),Z493⟩,⟨Z1197,(R Z4771 u12 12),Z1197,Z1197⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5435,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2869 127),(R Z6907 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4194,(R Z7819 u108 108),(R u7 Z720 7)⟩,⟨Z1372,(R Z4881 u12 12),Z1372,Z1372⟩,⟨Z2207,Z5627,Z2207,Z2207⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7059,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,Z7258,(R u65 Z65 65)⟩,⟨Z935,Z4398,Z935,Z935⟩,⟨Z1614,(R Z5024 u78 78),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6732,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R (R Z7451 u28 28) u52 52),(R u71 Z330 71)⟩,⟨Z1079,Z4644,Z1079,Z1079⟩,⟨Z1789,Z5313,Z1789,Z1789⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6829 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z545,(R Z4026 u12 12),(R Z7669 u108 108),Z545⟩,⟨(R u84 Z1227 84),(R Z4792 u12 12),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2018 71),Z5486,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6939,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z768,Z4236,Z768,Z768⟩,⟨Z1423,(R Z4923 u78 78),Z1423,Z1423⟩,⟨(R Z2239 u108 108),Z5682,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R Z7297 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),Z4438,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1657 u128 128),(R Z5043 u78 78),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2607 u122 122),(R Z6754 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R Z7518 u108 108),(R u71 Z366 71)⟩,⟨Z1119,Z4683,Z1119,Z1119⟩,⟨Z1833,Z5348,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z6849,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z599,(R Z4062 u78 78),(R Z7727 u108 108),Z599⟩,⟨(R u121 Z1280 121),(R Z4819 u12 12),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2073 104),Z5518,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3022 57),Z6975,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4279,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1461,(R Z4944 u78 78),Z1461,Z1461⟩,⟨Z2334,Z5800,Z2334,Z2334⟩,⟨Z3390,(R Z7126 u52 52),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7176,(R u65 Z19 65)⟩,⟨Z864,Z4323,Z864,Z864⟩,⟨(R u126 Z1541 126),(R Z4970 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,Z5833,Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3668,(R Z7349 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1019 84),Z4502,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1715,Z5220,Z1715,Z1715⟩,⟨Z2656,(R Z6783 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z436,(R Z3895 u12 12),(R Z7591 u28 28),Z436⟩,⟨(R u71 Z1163 71),(R (R Z4738 u12 12) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1899 102),Z5401,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2852,Z6889,Z2852,Z2852⟩⟩,⟨⟨(R u46 Z661 46),(R Z4103 u78 78),(R Z7778 u108 108),(R u46 Z661 46)⟩,⟨(R Z1339 u122 122),(R Z4847 u12 12),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5572,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7037,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4359,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u127 Z1586 127),(R Z4989 u78 78),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u104 Z2489 104),Z6715,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R Z7413 u28 28),(R u7 Z317 7)⟩,⟨Z1058,Z4622,Z1058,Z1058⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5286,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2701 84),Z6807,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z518 u12 12),(R Z3994 u12 12),(R Z7633 u28 28),(R Z518 u12 12)⟩,⟨(R Z1205 u20 20),(R Z4777 u12 12),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z5447,Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6919,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4200,(R Z7829 u108 108),(R u71 Z733 71)⟩,⟨Z1377,(R Z4886 u12 12),Z1377,Z1377⟩,⟨Z2213,Z5632,Z2213,Z2213⟩,⟨Z3317,Z7065,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7265,(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z4403,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1633,(R Z5029 u78 78),Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z6737,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,Z3803,(R Z7464 u108 108),Z334⟩,⟨(R (R Z1100 u30 30) u54 54),Z4654,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1797,Z5323,Z1797,Z1797⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨Z577,(R Z4034 u12 12),(R Z7689 u28 28),Z577⟩,⟨(R u57 Z1239 57),(R Z4796 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4243,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u84 Z1429 84),(R Z4929 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2248,Z5689,Z2248,Z2248⟩,⟨Z3355,Z7101,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,Z7308,(R Z164 u20 20)⟩,⟨(R u84 Z1003 84),Z4443,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u1 Z1666 1),(R Z5049 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6760 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3837,(R (R Z7529 u28 28) u52 52),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1126,Z4688,Z1126,Z1126⟩,⟨(R u104 Z1845 104),Z5356,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6859 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z620,(R Z4066 u78 78),(R (R Z7737 u28 28) u108 108),Z620⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4824 u12 12),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u104 Z2081 104),Z5551,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6985,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z810 u78 78),Z4284,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4948 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5808,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3417,(R (R Z7135 u28 28) u52 52),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7182,(R u65 Z23 65)⟩,⟨Z882,Z4340,Z882,Z882⟩,⟨Z1554,(R Z4974 u78 78),Z1554,Z1554⟩,⟨(R u127 Z2437 127),Z5840,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R (R Z7360 u28 28) u52 52),(R Z270 u38 38)⟩,⟨Z1023,Z4594,Z1023,Z1023⟩,⟨(R Z1735 u38 38),Z5233,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,(R Z6789 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z469,Z3955,(R Z7596 u28 28),Z469⟩,⟨(R u71 Z1171 71),(R (R Z4744 u12 12) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1905 102),Z5413,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2859 127),Z6893,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4108 u78 78),(R Z7799 u108 108),(R u46 Z670 46)⟩,⟨Z1358,(R Z4872 u12 12),Z1358,Z1358⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5589,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7047,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7232,(R u1 Z40 1)⟩,⟨Z907,Z4386,Z907,Z907⟩,⟨Z1591,(R Z4996 u78 78),Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z6720,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3763,Z7427,(R u71 Z321 71)⟩,⟨Z1067,Z4628,Z1067,Z1067⟩,⟨Z1765,Z5290,Z1765,Z1765⟩,⟨(R u84 Z2708 84),(R Z6814 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z525,(R Z4004 u12 12),(R Z7643 u28 28),Z525⟩,⟨(R u84 Z1215 84),(R Z4781 u12 12),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1995 7),Z5476,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2910 104),Z6923,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z742 71),Z4219,(R (R Z7838 u52 52) u108 108),(R u71 Z742 71)⟩,⟨Z1388,(R Z4891 u12 12),Z1388,Z1388⟩,⟨Z2230,Z5640,Z2230,Z2230⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7279 u108 108),Z88⟩,⟨(R u84 Z947 84),Z4410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1640,(R Z5033 u78 78),Z1640,Z1640⟩,⟨Z2570,Z6742,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z339 7),Z3818,(R Z7491 u28 28),(R u7 Z339 7)⟩,⟨Z1104,Z4662,Z1104,Z1104⟩,⟨Z1814,Z5333,Z1814,Z1814⟩,⟨Z2761,(R Z6840 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z584,(R Z4042 u12 12),Z7698,Z584⟩,⟨(R u121 Z1265 121),(R Z4805 u12 12),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2061 104),Z5496,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2957 121),(R Z6957 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z790,Z4248,Z790,Z790⟩,⟨(R u84 Z1434 84),(R Z4933 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5790,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3373,(R Z7108 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3644,Z7314,(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),Z4456,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u1 Z1675 1),Z5193,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z6765,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z396 1),Z3854,(R Z7548 u108 108),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z4704,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1851 104),Z5385,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6866,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z641,(R Z4072 u78 78),(R (R Z7746 u28 28) u52 52),Z641⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4832 u12 12),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z5557,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6997 u28 28) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z823 1),Z4291,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1481,(R Z4953 u78 78),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5817,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39570 ok39570)
