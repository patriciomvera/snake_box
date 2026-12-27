import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s26165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886877550231636) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 9150593983432754987092) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 828759099599880230) (lf 13893198023) (lf 13893198023)) (lf 9445818464107209818288)) (node (node (lf 13758505101) (lf 8265060173910305767468) (lf 13758505101) (lf 13758505101)) (node (lf 1369155863667154990) (lf 1103492968776024076) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 8120967253) (lf 2105569)) (node (node (lf 7896026205551422750854) (lf 8486484157588052852788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532539) (lf 1103492971191943216) (lf 532539) (lf 532539)) (lf 1603338648727339076) (lf 3227975)) (node (node (lf 11476983971) (lf 1008918473160097856) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 7010429357724455305228) (lf 15503909063) (lf 15503909063)) (lf 61030076604459) (lf 98965106622475))) (node (node (node (lf 1597575) (lf 1026940568519524363) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 8855464093750886432854) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174948559) (lf 936859785516154954) (lf 16174948559) (lf 16174948559)) (lf 1728691)) (node (node (lf 1433735) (lf 8855473077860397006892) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 1103473178237517846) (lf 12282405043) (lf 12282405043)) (lf 1810651) (lf 3178765)) (node (node (lf 12550660251) (lf 954863182198341686) (lf 12550660251) (lf 12550660251)) (node (lf 860289795624386718) (lf 1103496271069052996) (lf 860289795624386718) (lf 860289795624386718)) (lf 61029808136231) (lf 3490133)) (node (node (lf 15369347237) (lf 1053959967663112256) (lf 15369347237) (lf 15369347237)) (node (lf 127556637982856) (lf 828755799320117260) (lf 127556637982856) (lf 127556637982856)) (lf 15906726093) (lf 837768490630152203))) (node (node (node (lf 10000343173) (lf 1117019160485757030) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 9150666047623862812768) (lf 792728653582860428) (lf 792728653582860428)) (lf 14430150867) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 918833285130879028) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098979476296319124) (lf 1103492970118201376) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1794263) (lf 3277083)) (node (node (lf 120957017735308) (lf 9150593966940080570422) (lf 120957017735308) (lf 120957017735308)) (node (lf 15235375299) (lf 6124985639985762959368) (lf 15235375299) (lf 15235375299)) (lf 8781695141208057757862) (lf 3228009)) (node (node (lf 15503581351) (lf 1117018059967332416) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173263995074) (lf 8560009907512451268628) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507192090855) (lf 1116991671687872523))) (node (node (node (lf 1368199) (lf 9150395803058917769260) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 1103489669972656136) (lf 11879702699) (lf 11879702699)) (lf 1098995421161226388) (lf 2105565)) (node (node (lf 14295408787) (lf 7896161325630509187124) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 134702523793446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859683) (lf 3309867)) (node (node (lf 1302683) (lf 7896161328929044070458) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 828750301493461000) (lf 15369674949) (lf 15369674949)) (lf 136905372803303) (lf 3482023)) (node (node (lf 11879620745) (lf 9150621000632472748108) (lf 11879620745) (lf 11879620745)) (node (lf 8117504253868195217548) (lf 909828289865531414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855513644349823500462) (lf 117653516058635)))) (node (node (node (node (lf 548869) (lf 1035944469373550603) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 8855473099850629562452) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 909828290939273254) (lf 16040714439) (lf 16040714439)) (lf 811091)) (node (node (lf 13758734477) (lf 8486457131592242069548) (lf 13758734477) (lf 13758734477)) (node (lf 16174686383) (lf 1103464382010146836) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3162371)) (node (node (lf 2214780937) (lf 8486511179185817124916) (lf 2214780937) (lf 2214780937)) (node (lf 532525) (lf 134702926594110) (lf 532525) (lf 532525)) (lf 125909316706469) (lf 3195211)) (node (node (lf 1351717) (lf 963886874261880896) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 7674512144379207122956) (lf 15637995717) (lf 15637995717)) (lf 1630361895557480490) (lf 94567060209708))) (node (node (node (lf 873787397950718084) (lf 1026943867054456843) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055131661) (lf 8855491115348650704982) (lf 26941055131661) (lf 26941055131661)) (lf 132506252353741) (lf 2007253)) (node (node (lf 1695919) (lf 7896026217641687826484) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 1103489670912180246) (lf 12550856883) (lf 12550856883)) (lf 14832804045) (lf 3293453)) (node (node (lf 120409073868947) (lf 7896161326730020814902) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1103509465343000646) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 3473755)) (node (node (lf 99517413499013) (lf 1026940568519524416) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 882806691430170636) (lf 58829979623499) (lf 58829979623499)) (lf 16175177901) (lf 954862086109429812))) (node (node (node (lf 11074117765) (lf 1117024657037197319) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 9150666053121420951658) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14698602707) (lf 16577781975)) (node (node (lf 10134659219) (lf 1008905279020466228) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1103475378200330276) (lf 34638307581975) (lf 34638307581975)) (lf 1761439) (lf 3277089)) (node (node (lf 2214846491) (lf 9150620988537844842550) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 8559955857719852957704) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3391851)) (node (node (lf 8486322024707295297670) (lf 1117021358502264896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 6493974572352735019030) (lf 44535388921869) (lf 44535388921869)) (lf 16175194343) (lf 102258876825611))) (node (node (node (lf 1187977) (lf 8412553061706957799468) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 1103509461182251016) (lf 11745452199) (lf 11745452199)) (lf 5839052823) (lf 140753864851676)) (node (node (lf 14295670933) (lf 8486457135990288580660) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 1103496269055787046) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3260721)) (node (node (lf 1297089473536073758) (lf 8855401027962940342330) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 125908377182341) (lf 6493992579054663139336) (lf 125908377182341) (lf 125908377182341)) (lf 16712016103) (lf 3424627)) (node (node (lf 12416589961) (lf 8265105231896812109908) (lf 12416589961) (lf 12416589961)) (node (lf 8707854109071898083468) (lf 7453223280784909303834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849) (lf 125351036977163)))) (node (node (node (node (lf 548899) (lf 1117009264881107028) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 8265123247394833252438) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791076940) (lf 8560081977201117233194) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 2007267)) (node (node (lf 647199) (lf 9150548925446248644652) (lf 647199) (lf 647199)) (node (lf 16174686353) (lf 1103478675661520916) (lf 16174686353) (lf 16174686353)) (lf 1558295504352788506) (lf 3252619)) (node (node (lf 270357) (lf 8486529193584326639668) (lf 270357) (lf 270357)) (node (lf 11732412989545260630046) (lf 134704134553680) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9003074085041039229092) (lf 3490125)) (node (node (lf 11611185315) (lf 1035944469373550656) (lf 11611185315) (lf 11611185315)) (node (lf 15637995657) (lf 6051207673089068548108) (lf 15637995657) (lf 15637995657)) (lf 131407411765419) (lf 963864887317676076))) (node (node (node (lf 2483101701) (lf 1080987064931844192) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8855464095949909688410) (lf 26941055082509) (lf 26941055082509)) (lf 15101206673) (lf 8121147479)) (node (node (lf 11879456909) (lf 7822257255745224917044) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1103512760656707606) (lf 12550824083) (lf 12550824083)) (lf 15101288655) (lf 3244303)) (node (node (lf 10403094669) (lf 8043744286519220420662) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 1103509466014089296) (lf 13356277955) (lf 13356277955)) (lf 131407143526567) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 1117012562409111616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206375243971) (lf 6124994653782087483412) (lf 129206375243971) (lf 129206375243971)) (lf 8855504637150434525356) (lf 963869282075574283))) (node (node (node (lf 13221798021) (lf 7527082324569524437036) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1103466580228128776) (lf 4228259887) (lf 4228259887)) (lf 14698569875) (lf 206716307161192)) (node (node (lf 10403111059) (lf 1116991671687970868) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1103489671851704356) (lf 105015777091735) (lf 105015777091735)) (lf 15101305041) (lf 3211559)) (node (node (lf 4228112411) (lf 963872580610555962) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 6493929528659879837704) (lf 13758931139) (lf 13758931139)) (lf 66528037642341) (lf 3162479)) (node (node (lf 15637733541) (lf 9150539935839179931724) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920104460) (lf 8781370837496880168982) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175194287) (lf 1026922976333217803))) (node (node (node (lf 614411) (lf 963864884029161516) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1103472078054785036) (lf 16040452263) (lf 16040452263)) (lf 16577650839) (lf 2105535)) (node (node (lf 84023517546408279781031942) (lf 8265105214304626065460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 134702523826218) (lf 105015911276715) (lf 105015911276715)) (lf 15772475619) (lf 3424565)) (node (node (lf 1335331) (lf 8486511182484352008250) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 5534689831825006821388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712016101) (lf 3408249)) (node (node (lf 828759099600830600) (lf 8855401042256591503444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 828753601639006240) (lf 7449747535) (lf 7449747535)) (lf 1657386792661942320) (lf 131950455947328)))) (node (node (node (node (lf 1335429) (lf 1035945571099918422) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 8412724221582542372950) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14027448525) (lf 909834889216999492) (lf 14027448525) (lf 14027448525)) (lf 2023635)) (node (node (lf 1302673) (lf 8486511174787770613804) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1103496267847827476) (lf 3959857203) (lf 3959857203)) (lf 14698504347) (lf 3211529)) (node (node (lf 10404224882845061103626) (lf 9150620987438333214772) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325103) (lf 1103490773108179006) (lf 12819325103) (lf 12819325103)) (lf 1892455) (lf 3293521)) (node (node (lf 125905692565667) (lf 981902372551442496) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077577) (lf 6272586616372495335436) (lf 15638077577) (lf 15638077577)) (lf 1062978719843958954) (lf 1053936877918584843))) (node (node (node (lf 4630618117) (lf 1080989262411497483) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 9150612004428334268512) (lf 95119232770189) (lf 95119232770189)) (lf 1728595) (lf 7986667575)) (node (node (lf 14026940553) (lf 8412553066105004310580) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 1103478676466827296) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1843415) (lf 3326231)) (node (node (lf 14832378005) (lf 9150548930943806783542) (lf 14832378005) (lf 14832378005)) (node (lf 13624729795) (lf 6051162634893771505672) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3506533)) (node (node (lf 11745419427) (lf 1117015860944044096) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 8559964871516177481748) (lf 129207314768067) (lf 129207314768067)) (lf 110620845065368920025317422) (lf 1035926877187244043))) (node (node (node (lf 319495) (lf 8264952087519248678956) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1103475376321282056) (lf 7449468971) (lf 7449468971)) (lf 1531270608053633044) (lf 1121531563521933496)) (node (node (lf 7748434236364146507923) (lf 8265060178308352278580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1103509463061299236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17248821409) (lf 3162411)) (node (node (lf 12819112095) (lf 1035930175722225722) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 8559964864919107715080) (lf 125908377182403) (lf 125908377182403)) (lf 1621361844068098148) (lf 3342703)) (node (node (lf 12416508041) (lf 8486529206778466173004) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 828753600967917590) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823) (lf 112155286831115))) (node (node (node (lf 1207006484530044938) (lf 1035922479140831276) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 62126769446959) (lf 134702523580428) (lf 62126769446959) (lf 62126769446959)) (lf 712789) (lf 1958079)) (node (node (lf 819742003734659206) (lf 8855401024664405458996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454618) (lf 1103512761998884906) (lf 104466155454618) (lf 104466155454618)) (lf 15772442787) (lf 3195205)) (node (node (lf 11208532131) (lf 9150639005135377612858) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 6124985642184786214924) (lf 14430036163) (lf 14430036163)) (lf 16712081641) (lf 3187075)) (node (node (lf 1044936280432230536) (lf 8412724220483030745172) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027448523) (lf 828753601907441700) (lf 14027448523) (lf 14027448523)) (lf 132507057660081) (lf 981896874993221643))))) (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 8486529211176512684116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 855785095410728998) (lf 1695947) (lf 1695947)) (lf 9445818464106941382832)) (node (node (lf 112711552868493) (lf 9150503889449974857772) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155863667154988) (lf 1103496267310956556) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 794709) (lf 17249018097)) (node (node (lf 2214780949) (lf 8855419039062914973748) (lf 2214780949) (lf 2214780949)) (node (lf 483381) (lf 1103496269726875696) (lf 483381) (lf 483381)) (lf 1603338648727339044) (lf 3293511)) (node (node (lf 12013887651) (lf 1026932871938015296) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 7231790286609372577804) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098570) (lf 810742499986800684))) (node (node (node (lf 1335443) (lf 1035947767908483083) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9150611998930776129622) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 1071971072872398928) (lf 15101206733) (lf 15101206733)) (lf 1108019663920054450)) (node (node (lf 1695879) (lf 9150620983040286703660) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 1103478675795738646) (lf 12550840499) (lf 12550840499)) (lf 15101305045) (lf 3195149)) (node (node (lf 12550627475) (lf 963870381587300406) (lf 12550627475) (lf 12550627475)) (node (lf 4362592305) (lf 1103509465208782916) (lf 4362592305) (lf 4362592305)) (lf 108203214782563847118798918) (lf 3359067)) (node (node (lf 12148056197) (lf 1080981565829988416) (lf 12148056197) (lf 12148056197)) (node (lf 127557309087880) (lf 7453250294686092181516) (lf 127557309087880) (lf 127557309087880)) (lf 15906726061) (lf 98965106720820))) (node (node (node (lf 11074084997) (lf 1117019159478976523) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 9150621013826612281444) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14698586323) (lf 2023655)) (node (node (lf 1204243) (lf 954862082686713908) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1103496268653133856) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1794255) (lf 3293467)) (node (node (lf 120956615032972) (lf 8486529194683838267446) (lf 120956615032972) (lf 120956615032972)) (node (lf 8338874188302428700867) (lf 6493920521460625080328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076843046387410583718) (lf 3309929)) (node (node (lf 15503646887) (lf 1053968763756265536) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 828753600833699860) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175194347) (lf 100064618348598))) (node (node (node (lf 1630343) (lf 837764092986343468) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 1103490769484300296) (lf 11879702695) (lf 11879702695)) (lf 9003002017000365523092) (lf 2007277)) (node (node (lf 117110136283283) (lf 8043735278220454035508) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 1103486373450989606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6913040483) (lf 3178801)) (node (node (lf 12819095703) (lf 9150539925943575281722) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 7305631303900850290696) (lf 14295801989) (lf 14295801989)) (lf 16175145191) (lf 3506545)) (node (node (lf 12416491657) (lf 9150639015030982262860) (lf 12416491657) (lf 12416491657)) (node (lf 8707800064226900869260) (lf 1044936278686892054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385) (lf 119852807749643)))) (node (node (node (node (lf 286731) (lf 1053958868151468043) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 9150621005030519259220) (lf 129204361732267) (lf 129204361732267)) (node (lf 1958095) (lf 936849888703545382) (lf 1958095) (lf 1958095)) (lf 679987)) (node (node (lf 918828891648401540) (lf 8855392013067104190508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 1103469879568367636) (lf 11879686289) (lf 11879686289)) (lf 190221619183690) (lf 3187075)) (node (node (lf 270359) (lf 8634085131775761973300) (lf 270359) (lf 270359)) (node (lf 434221) (lf 134703329247300) (lf 434221) (lf 434221)) (lf 128108474179749) (lf 3375437)) (node (node (lf 55528894341157) (lf 981901273039798336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277897) (lf 8559955859918876213260) (lf 13356277897) (lf 13356277897)) (lf 131407546245323) (lf 94562295316491))) (node (node (node (lf 1089541) (lf 1035951068658057312) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 9150639020528540401750) (lf 3020251173) (lf 3020251173)) (lf 123709085556881) (lf 2007221)) (node (node (lf 927837191354318982) (lf 8486322028001467220020) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282388643) (lf 1103490770423824406) (lf 12282388643) (lf 12282388643)) (lf 1810645) (lf 3326221)) (node (node (lf 981886983952621714) (lf 8265096208204882935862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4765294659) (lf 1103512763877933126) (lf 4765294659) (lf 4765294659)) (lf 135805324288199) (lf 3490139)) (node (node (lf 125906229502117) (lf 1035947767908483136) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 909828289194442764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676941) (lf 954862082686615563))) (node (node (node (lf 13221601413) (lf 1117024658043895920) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1103458883646619656) (lf 1433647) (lf 1433647)) (lf 14430134467) (lf 16577781943)) (node (node (lf 10403094675) (lf 1026919677798383668) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1103478676735262756) (lf 101717107957927) (lf 101717107957927)) (lf 1008926177661403294) (lf 3195173)) (node (node (lf 2214846487) (lf 9150639002936354357302) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 5682272789415183171592) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 62129454243941) (lf 3441003)) (node (node (lf 11879637157) (lf 1117024657037197376) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 828750302432985110) (lf 42336231399437) (lf 42336231399437)) (lf 132507192058063) (lf 918836583665713163))) (node (node (node (lf 106507) (lf 8486340038001930223660) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1103512759717183496) (lf 12819226795) (lf 12819226795)) (lf 14430134471) (lf 2105591)) (node (node (lf 117110136283269) (lf 8855392017465150701620) (lf 117110136283269) (lf 117110136283269)) (node (lf 136351858475188) (lf 1103509463195516966) (lf 136351858475188) (lf 136351858475188)) (lf 15772459235) (lf 3309873)) (node (node (lf 15100813471) (lf 9150548933142830039098) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 828753600028393480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908967) (lf 3473779)) (node (node (lf 15637881009) (lf 8412679184486756958292) (lf 15637881009) (lf 15637881009)) (node (lf 1695823) (lf 828753601236353050) (lf 1695823) (lf 1695823)) (lf 62129454063665) (lf 126452897726528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902375571374166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 8486484176279750525014) (lf 102816082649251) (lf 102816082649251)) (node (lf 1513271052884099148) (lf 936849889374634032) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 2007251)) (node (node (lf 647215) (lf 8265123224305089069100) (lf 647215) (lf 647215)) (node (lf 1080961229026328720) (lf 134702523645972) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1558295504352788506) (lf 3318163)) (node (node (lf 172041) (lf 8855464075059188760628) (lf 172041) (lf 172041)) (node (lf 105015911309487) (lf 134705745166440) (lf 105015911309487) (lf 105015911309487)) (lf 9003056068993060733092) (lf 3178833)) (node (node (lf 12148056227) (lf 1053958868151468096) (lf 12148056227) (lf 12148056227)) (node (lf 15638077637) (lf 6272568601973985820684) (lf 15638077637) (lf 15638077637)) (lf 1071986469458690250) (lf 981879282806915083))) (node (node (node (lf 4630585349) (lf 1117015861950873696) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 9150612001129799385178) (lf 97318390292645) (lf 97318390292645)) (lf 16174948497) (lf 8121147447)) (node (node (lf 14026940557) (lf 7896044232040197341236) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 134702523695130) (lf 1482805) (lf 1482805)) (lf 1843419) (lf 3260687)) (node (node (lf 14832328853) (lf 8265105215404137693238) (lf 14832328853) (lf 14832328853)) (node (lf 13624713411) (lf 1103512764549021776) (lf 13624713411) (lf 13624713411)) (lf 127008828350631) (lf 3391845)) (node (node (lf 10846928735012479320070) (lf 1026943867054456896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 6493929535256949604372) (lf 129207314784459) (lf 129207314784459)) (lf 1957999) (lf 981883680853491723))) (node (node (node (lf 7231862348606289805445) (lf 7822230229749414133804) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 1103469878763061256) (lf 7449485359) (lf 7449485359)) (lf 8043744303020015894674) (lf 1153058410315284712)) (node (node (lf 12013723795) (lf 7822338320538517733428) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1103490771363348516) (lf 101717107859607) (lf 101717107859607)) (lf 15101304993) (lf 3227943)) (node (node (lf 4228112407) (lf 981886979388473402) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 828744803935240200) (lf 14295802051) (lf 14295802051)) (lf 1621357445551800420) (lf 3244399)) (node (node (lf 12416589991) (lf 8855401037858544992332) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 6272631657866327261206) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040943847) (lf 1035930175722176523))) (node (node (node (lf 1155085) (lf 981879282807078956) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1103473177566429196) (lf 16040583343) (lf 16040583343)) (lf 1108003719927611542) (lf 2023663)) (node (node (lf 100615985488019) (lf 8412679166894570913844) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 1103489672254357546) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 3473717)) (node (node (lf 2617548835) (lf 9150593969139103825978) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 5682263784414951669772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712016101) (lf 3424633)) (node (node (lf 1044936280432230564) (lf 9150548947436481200212) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302214727) (lf 7674638256163890004000) (lf 5302214727) (lf 5302214727)) (lf 1657386792259289136) (lf 131948912050187)))) (node (node (node (node (lf 1597573) (lf 1053959969609433174) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 8855446079352376918102) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 123709085573325) (lf 936856486981271620) (lf 123709085573325) (lf 123709085573325)) (lf 2023603)) (node (node (lf 1433745) (lf 9150593961442522431532) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1103509461987557396) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3227913)) (node (node (lf 10404368998033136959498) (lf 9150639001836842729524) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325087) (lf 1103492972131467326) (lf 12819325087) (lf 12819325087)) (lf 61029942616135) (lf 3342673)) (node (node (lf 125906229436579) (lf 1008923970718318656) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309087940) (lf 7453178237092054122508) (lf 127557309087940) (lf 127557309087940)) (lf 1071985919098699946) (lf 1080958476085461003))) (node (node (node (lf 4630683653) (lf 1117018060974129252) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 8855473106447699329120) (lf 130303739125925) (lf 130303739125925)) (lf 5839167571) (lf 2040055)) (node (node (lf 11879587985) (lf 8486340042399976734772) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 134702523744288) (lf 101716973740181) (lf 101716973740181)) (lf 15101255839) (lf 3162395)) (node (node (lf 14832377997) (lf 8265123229802647207990) (lf 14832377997) (lf 14832377997)) (node (lf 14161600707) (lf 6272523563778688778248) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3359079)) (node (node (lf 12282290339) (lf 1035953265466703936) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300482) (lf 8781325800401094754324) (lf 981897982156300482) (lf 981897982156300482)) (lf 13503521126143666798638) (lf 1053941275965161483))) (node (node (node (lf 581639) (lf 8412526040109193527340) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1103478674856214536) (lf 4228243495) (lf 4228243495)) (lf 117112149942421) (lf 1153058410180968632)) (node (node (lf 1220629) (lf 8412634130898297126964) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1103512761596231716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709890896033) (lf 3195179)) (node (node (lf 1319071) (lf 1080966172667019322) (lf 1319071) (lf 1319071)) (node (lf 14295867589) (lf 8781325793804024987656) (lf 14295867589) (lf 14295867589)) (lf 132506789404901) (lf 3408241)) (node (node (lf 15637880999) (lf 8855464088253328293964) (lf 15637880999) (lf 15637880999)) (node (lf 114912724033677) (lf 8781397859094644441110) (lf 114912724033677) (lf 114912724033677)) (lf 16040943791) (lf 116557292929088))) (node (node (node (lf 9887797121270128132100) (lf 1080958476085624876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446957) (lf 1103486371706159116) (lf 62126769446957) (lf 62126769446957)) (lf 8120967255) (lf 140753999085758)) (node (node (lf 963857191810515078) (lf 9150548929844295155764) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466155389082) (lf 134702523875376) (lf 104466155389082) (lf 104466155389082)) (lf 8634112179769926238370) (lf 3227973)) (node (node (lf 11476967587) (lf 9150666026733141884986) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 6272559594774731063308) (lf 15503777987) (lf 15503777987)) (lf 1974505) (lf 3219847)) (node (node (lf 1044936280432214152) (lf 8486511196778003169364) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027448519) (lf 8560054952304818077732) (lf 14027448519) (lf 14027448519)) (lf 9445818464107210014928) (lf 1035940071326973963))))) (node (node (node (node (node (lf 155653) (lf 1026937272333533268) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 8855464092651374805076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 882806693175001126) (lf 16040714443) (lf 16040714443)) (lf 9445818463007429755056)) (node (node (lf 11610988677) (lf 7896161321232462676012) (lf 11610988677) (lf 11610988677)) (node (lf 11879702701) (lf 1103509461450686476) (lf 11879702701) (lf 11879702701)) (lf 991317) (lf 17249018081)) (node (node (lf 1543675913) (lf 9150566944242804670516) (lf 1543675913) (lf 1543675913)) (node (lf 483373) (lf 1103509463866605616) (lf 483373) (lf 483373)) (lf 13134550210374361710628) (lf 3342663)) (node (node (lf 15235113123) (lf 1035940071326974016) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 7305577262904345001996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630363545429098538) (lf 810742494416699403))) (node (node (node (lf 1597587) (lf 1080983764853276683) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8855473100950141190230) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948557) (lf 1071984267011932264) (lf 16174948557) (lf 16174948557)) (lf 2040053)) (node (node (lf 1433759) (lf 9150638997438796218412) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 134702523662358) (lf 12148170915) (lf 12148170915)) (lf 15101305037) (lf 3244301)) (node (node (lf 14698111123) (lf 1008906378532094006) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1103512763743715396) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 15369412773) (lf 1117010363385823296) (lf 15369412773) (lf 15369412773)) (node (lf 127557309071496) (lf 8560054939110678544396) (lf 127557309071496) (lf 127557309071496)) (lf 16175177957) (lf 98960341893131))) (node (node (node (lf 13221568645) (lf 1080992560946429963) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 9150639028225121796196) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14295916739) (lf 2023639)) (node (node (lf 1812111379) (lf 963869282075672628) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 1103509462792863776) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1794207) (lf 3326235)) (node (node (lf 120957017686156) (lf 8855464076158700388406) (lf 120957017686156) (lf 120957017686156)) (node (lf 1613893) (lf 828743704423596040) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 3342697)) (node (node (lf 127005875298467) (lf 1080990361923141696) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 6051252714582900473878) (lf 1679437) (lf 1679437)) (lf 132507192090831) (lf 100059853537291))) (node (node (node (lf 145136138895364) (lf 7822257251347178405932) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (lf 1098999269653250196) (lf 2007261)) (node (node (lf 12147925125) (lf 8265096207105371308084) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 1103489671985922086) (lf 12416639157) (lf 12416639157)) (lf 7181475939) (lf 3211569)) (node (node (lf 1302679) (lf 8043744288718243676218) (lf 1302679) (lf 1302679)) (node (lf 15369543813) (lf 8560009900915381501960) (lf 15369543813) (lf 15369543813)) (lf 16175145191) (lf 3359091)) (node (node (lf 15637880997) (lf 9150666036628746534988) (lf 15637880997) (lf 15637880997)) (node (lf 8707854109071898132620) (lf 7453367393773962166294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489) (lf 123151745286155)))) (node (node (node (node (lf 548875) (lf 1080980467862077524) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 9150639019429028773972) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 1044936279760633894) (lf 1712209) (lf 1712209)) (lf 1666396739890462770)) (node (node (lf 385035) (lf 9150539918246993887276) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 1103472078591655956) (lf 16174686381) (lf 16174686381)) (lf 190221619183642) (lf 3195139)) (node (node (lf 188425) (lf 8855446060660679245876) (lf 188425) (lf 188425)) (node (lf 1564735) (lf 134703463465030) (lf 1564735) (lf 1564735)) (lf 130307497435301) (lf 3391821)) (node (node (lf 10773132750418740527108) (lf 1008922871206674496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638077639) (lf 8781316788803793485836) (lf 15638077639) (lf 15638077639)) (lf 131407411962059) (lf 918828887084204043))) (node (node (node (lf 872488965) (lf 1035951066443415563) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150666042126304673878) (lf 24741897609229) (lf 24741897609229)) (lf 132505178579089) (lf 2023543)) (node (node (lf 9731940489) (lf 837768491032854580) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1103496267982045206) (lf 12282388627) (lf 12282388627)) (lf 1810637) (lf 3162383)) (node (node (lf 10805797013) (lf 8486457137089800208438) (lf 10805797013) (lf 10805797013)) (node (lf 5033730115) (lf 1103509465611436106) (lf 5033730115) (lf 5033730115)) (lf 128108608413863) (lf 3318163)) (node (node (lf 125905692565637) (lf 1053962166686400576) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 936849886958714892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676909) (lf 963869282075574279))) (node (node (node (lf 11074183301) (lf 6862999537914772619308) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1103463281693196296) (lf 3288719403) (lf 3288719403)) (lf 14430134419) (lf 16577650871)) (node (node (lf 12013707411) (lf 1035926877187342388) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 134702523777060) (lf 101717107957911) (lf 101717107957911)) (lf 1843297) (lf 3227941)) (node (node (lf 4228128799) (lf 9150666024534118629430) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 5903633718300100444168) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66527500755045) (lf 3457387)) (node (node (lf 12416508069) (lf 7896161338824648720460) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 7305631311597431685142) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058031) (lf 954865381221548043))) (node (node (node (lf 221195) (lf 9150422824656682041388) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1103463281961631756) (lf 16040452267) (lf 16040452267)) (lf 14430134423) (lf 2105583)) (node (node (lf 954862087049461892) (lf 9150539922645040398388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 1103512761730449446) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 3326257)) (node (node (lf 15100813457) (lf 8265123232001670463546) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3252619)) (node (node (lf 15637815433) (lf 8486466160781729382484) (lf 15637815433) (lf 15637815433)) (node (lf 5436465227) (lf 7453250302382673575962) (lf 5436465227) (lf 5436465227)) (lf 1657386792662138960) (lf 126450682822667)))) (node (node (node (node (lf 1106053) (lf 1008923973335646294) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 8855419057754612645974) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 1071957878195994672) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007219)) (node (node (lf 9961593105864873558022) (lf 8855419034664868462636) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1466419) (lf 1103489670777962516) (lf 1466419) (lf 1466419)) (lf 14832853195) (lf 3482023)) (node (node (lf 270345) (lf 9150611980239078457396) (lf 270345) (lf 270345)) (node (lf 105015911309471) (lf 134706147819630) (lf 105015911309471) (lf 105015911309471)) (lf 9003074083391570215076) (lf 3211601)) (node (node (lf 15369281699) (lf 1080980466318344256) (lf 15369281699) (lf 15369281699)) (node (lf 14027366537) (lf 6493929530858903093260) (lf 14027366537) (lf 14027366537)) (lf 1071986469458690218) (lf 1026915279751708683))) (node (node (node (lf 1409392645) (lf 1035953265466703883) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 9150666044325327929434) (lf 97318390292621) (lf 97318390292621)) (lf 132506252353681) (lf 7986798679)) (node (node (lf 10805715081) (lf 8043618184630142189620) (lf 10805715081) (lf 10805715081)) (node (lf 3557187621) (lf 1103472079396962336) (lf 3557187621) (lf 3557187621)) (lf 15101288607) (lf 3293455)) (node (node (lf 14832328845) (lf 8486466144289054965814) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 1103512766159634536) (lf 14161584323) (lf 14161584323)) (lf 135805726941383) (lf 3424613)) (node (node (lf 10847144907794593103878) (lf 1035951066443415616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 828744804740546580) (lf 129206509461699) (lf 129206509461699)) (lf 62129856929895) (lf 1008905279020367883))) (node (node (node (lf 73735) (lf 7896017206044386557996) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1103472077786349576) (lf 3154468903) (lf 3154468903)) (lf 1744981) (lf 9445854497302812360888)) (node (node (lf 14161207443) (lf 7896125296833490157620) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 1103492970386636836) (lf 105015642841239) (lf 105015642841239)) (lf 17248821457) (lf 3309863)) (node (node (lf 10805829787) (lf 1008908577555349562) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 7305586267904576503816) (lf 15369543875) (lf 15369543875)) (lf 1621361843598311524) (lf 3285391)) (node (node (lf 11879637129) (lf 9150548943038434689100) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 6493992586751244533782) (lf 114912724082885) (lf 114912724082885)) (lf 131407411994831) (lf 1053944576446644282))) (node (node (node (lf 1206988890263601156) (lf 1008900880973955116) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715651750) (lf 1103475376589717516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510272597) (lf 16577847487)) (node (node (lf 118209782145171) (lf 8486466143189543338036) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816351084699) (lf 1103490771766001706) (lf 102816351084699) (lf 102816351084699)) (lf 15504007331) (lf 3244351)) (node (node (lf 2885984291) (lf 8486529196882861523002) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 5903624713299868942348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1908965) (lf 3449251)) (node (node (lf 1044931881714614408) (lf 8265123246295321624660) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449731147) (lf 8781442900588476366880) (lf 7449731147) (lf 7449731147)) (lf 132507192074449) (lf 136348502523968)))) (node (node (node (node (lf 1204359) (lf 1080981567373705302) (lf 1204359) (lf 1204359)) (node (lf 1053944579064430763) (lf 9150593984532266614870) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178595533) (lf 1044943977549987910) (lf 132505178595533) (lf 132505178595533)) (lf 1859795)) (node (node (lf 1695889) (lf 8486529189186280128556) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 1103512760522489876) (lf 3691405347) (lf 3691405347)) (lf 14832853205) (lf 3293449)) (node (node (lf 10404369013426299748362) (lf 9150666023434607001652) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819292335) (lf 1103496270666399806) (lf 12819292335) (lf 12819292335)) (lf 61029942616103) (lf 3391829)) (node (node (lf 12148121765) (lf 1026938369496236096) (lf 12148121765) (lf 12148121765)) (node (lf 114362498449544) (lf 8560027917512914272268) (lf 114362498449544) (lf 114362498449544)) (lf 16175177963) (lf 1116987274648551468))) (node (node (node (lf 4630814725) (lf 1053968763756265483) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 9150621011627589025888) (lf 130303739125901) (lf 130303739125901)) (lf 6107603027) (lf 16712130791)) (node (node (lf 14027071633) (lf 8855274923874838855732) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1103489671583268896) (lf 101716973625493) (lf 101716973625493)) (lf 1843407) (lf 3195163)) (node (node (lf 14832279693) (lf 8412724203990356328502) (lf 14832279693) (lf 14832279693)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 3424615)) (node (node (lf 15503515811) (lf 1053967664244621376) (lf 15503515811) (lf 15503515811)) (node (lf 1053955576194228418) (lf 6493974571253223391252) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 13503521126143398363182) (lf 1080962874132037643))) (node (node (node (lf 1122439) (lf 8486313016404165951532) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 134702523547656) (lf 7449468967) (lf 7449468967)) (lf 1098999269653364932) (lf 2105589)) (node (node (lf 5704687637) (lf 8486421107193269551156) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 1103475378334548006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 141302345375905) (lf 3244331)) (node (node (lf 10671579287) (lf 1116994970222854202) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 5903651732698609958920) (lf 15369609413) (lf 15369609413)) (lf 15638257893) (lf 3441009)) (node (node (lf 15637733513) (lf 9150611993433217990732) (lf 15637733513) (lf 15637733513)) (node (lf 130305886822541) (lf 6494019608349008805910) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055) (lf 116553870213131))) (node (node (node (lf 95117487743109) (lf 1116987273641459756) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381430828) (lf 1103489670241091596) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 794711) (lf 2105593)) (node (node (lf 963870385950048390) (lf 8265123228703135580212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816283967642) (lf 1103489672657010736) (lf 102816283967642) (lf 102816283967642)) (lf 1876069) (lf 3162439)) (node (node (lf 12013838499) (lf 954875276826345536) (lf 12013838499) (lf 12013838499)) (node (lf 14430101703) (lf 6493920523659648335884) (lf 14430101703) (lf 14430101703)) (lf 2040041) (lf 3416479)) (node (node (lf 1400875) (lf 8634085149367948017748) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 8560081973902582349860) (lf 1712335) (lf 1712335)) (lf 9445818464107210014896) (lf 1080976069815566412))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 9150611997831264501844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 891813892429758502) (lf 1695943) (lf 1695943)) (lf 974931)) (node (node (lf 13758472325) (lf 8265096202707324796972) (lf 13758472325) (lf 13758472325)) (node (lf 132503030849709) (lf 1103512759985618956) (lf 132503030849709) (lf 132503030849709)) (lf 991329) (lf 17248952545)) (node (node (lf 188437) (lf 8412724202890844700724) (lf 188437) (lf 188437)) (node (lf 532533) (lf 1103512762401538096) (lf 532533) (lf 532533)) (lf 1603338648727093284) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 1117004865827602496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382981) (lf 7453151215494289850380) (lf 14027382981) (lf 14027382981)) (lf 1630363545428901930) (lf 837764092583575563))) (node (node (node (lf 1597603) (lf 1117012563415990362) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 9150621006130030886998) (lf 3288703019) (lf 3288703019)) (lf 14027432081) (lf 2007269)) (node (node (lf 1695903) (lf 9150666019036560490540) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 1103486372377247766) (lf 12148170899) (lf 12148170899)) (lf 1843421) (lf 3260685)) (node (node (lf 14698373275) (lf 1116992771199598646) (lf 14698373275) (lf 14698373275)) (node (lf 4362477601) (lf 1103492972668338246) (lf 4362477601) (lf 4362477601)) (lf 128108608643271) (lf 3440987)) (node (node (lf 15369281669) (lf 1008926169741606976) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 8560081960708442816524) (lf 1663051) (lf 1663051)) (lf 16175177933) (lf 918833285130780683))) (node (node (node (lf 10000375941) (lf 1117021359509012586) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 9150666049822886068324) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14295916691) (lf 2023607)) (node (node (lf 1812127763) (lf 981883680853590068) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1103473179177041956) (lf 1499191) (lf 1499191)) (lf 1761487) (lf 3178785)) (node (node (lf 1302559) (lf 8855473083357955145782) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 7674512142180183867400) (lf 55530505150531) (lf 55530505150531)) (lf 9076870067985174806694) (lf 3359083)) (node (node (lf 127005875364007) (lf 1117019159478976576) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 6125039690877872898070) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090799) (lf 102263641604154))) (node (node (node (lf 1122437) (lf 8264979109117012951084) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 1103496267042521096) (lf 16040468655) (lf 16040468655)) (lf 1761367) (lf 1941725)) (node (node (lf 14295408773) (lf 8412670159695316156468) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 1103490771497566246) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 3244337)) (node (node (lf 1564831) (lf 8265105217603160948794) (lf 1564831) (lf 1564831)) (node (lf 117111747289221) (lf 6272631650169745866760) (lf 117111747289221) (lf 117111747289221)) (lf 16712016103) (lf 3391859)) (node (node (lf 15637717129) (lf 8043744303011894837332) (lf 15637717129) (lf 15637717129)) (node (lf 8707854107422429315212) (lf 7453205266386399789082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457) (lf 125353386082368)))) (node (node (node (node (lf 286739) (lf 1080980466318344203) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 9150666041026793046100) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192781) (lf 1071957877524906022) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 385055) (lf 8265105209906579554348) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 1103473178103300116) (lf 132503030833297) (lf 132503030833297)) (lf 190221619118106) (lf 3227907)) (node (node (lf 2214764553) (lf 9150593965840568942644) (lf 2214764553) (lf 2214764553)) (node (lf 35738356244535) (lf 134703731900490) (lf 35738356244535) (lf 35738356244535)) (lf 9003074085041039229124) (lf 3457357)) (node (node (lf 10773348923200854310916) (lf 1026937269984591936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382921) (lf 5903633720499123699724) (lf 14027382921) (lf 14027382921)) (lf 131407411962027) (lf 954857684640038923))) (node (node (node (lf 1409359877) (lf 1053965465221333003) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 8486511200076538052698) (lf 3288703013) (lf 3288703013)) (lf 16175079633) (lf 8121147495)) (node (node (lf 10805715085) (lf 7527109350565335220276) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1103509462121775126) (lf 12550824099) (lf 12550824099)) (lf 15101288663) (lf 3211535)) (node (node (lf 10805797005) (lf 9150539923744552026166) (lf 10805797005) (lf 10805797005)) (node (lf 5033746499) (lf 1103512764146368586) (lf 5033746499) (lf 5033746499)) (lf 131407143526599) (lf 3514795)) (node (node (lf 125906229436549) (lf 1080983764853276736) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509478091) (lf 5903633724897170210836) (lf 129206509478091) (lf 129206509478091)) (lf 15906480301) (lf 963869285364187188))) (node (node (node (lf 13221666949) (lf 810742495222071340) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1103464381204840456) (lf 3288719399) (lf 3288719399)) (lf 14698569923) (lf 2039929)) (node (node (lf 14161191059) (lf 1080962874132135988) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1103486373316771876) (lf 105015777091751) (lf 105015777091751)) (lf 6510223393) (lf 3162407)) (node (node (lf 2080595991) (lf 954865381221597242) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565911115702276) (lf 6124994647185017716744) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 66528037642343) (lf 3506539)) (node (node (lf 11208532105) (lf 8265096220299510841420) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104516) (lf 8560009908611962896406) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175194319) (lf 981886979388424203))) (node (node (node (lf 352267) (lf 954857684640202796) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1103469879031496716) (lf 12819226791) (lf 12819226791)) (lf 14430036119) (lf 17248936127)) (node (node (lf 5838921751) (lf 8043744285419708792884) (lf 5838921751) (lf 5838921751)) (node (lf 34638576050203) (lf 1103478677137915946) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3375413)) (node (node (lf 123156108132496) (lf 9150566947541339553850) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027664488512300269574) (lf 8781541966586139164680) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175145189) (lf 3375481)) (node (node (lf 15637880969) (lf 8634040113371674230868) (lf 15637880969) (lf 15637880969)) (node (lf 5436465223) (lf 7453277323980437848090) (lf 5436465223) (lf 5436465223)) (lf 1657386792662138928) (lf 128649974513675)))) (node (node (node (node (lf 1204357) (lf 1026938371845161046) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 9150566962934502342742) (lf 129205167022243) (lf 129205167022243)) (node (lf 1513271053890756684) (lf 1044939579503476798) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 2023651)) (node (node (lf 1187975) (lf 8412724198492798189612) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 1103490770289606676) (lf 3691421747) (lf 3691421747)) (lf 14698569931) (lf 3178761)) (node (node (lf 1269787) (lf 8855473082258443518004) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1103489673596534846) (lf 12819325111) (lf 12819325111)) (lf 9003074085041038983332) (lf 3244369)) (node (node (lf 99517413499043) (lf 1117009263874179136) (lf 99517413499043) (lf 99517413499043)) (node (lf 15637979273) (lf 8781325796003048243212) (lf 15637979273) (lf 15637979273)) (lf 1071986469458493610) (lf 1035922479140667403))) (node (node (node (lf 2483134469) (lf 1080989263955099748) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 8855464099248444571744) (lf 130304007577771) (lf 130304007577771)) (lf 8855446076609906966672) (lf 7986798647)) (node (node (lf 11879456905) (lf 8264979113515059462196) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 1103473178908606496) (lf 3557072917) (lf 3557072917)) (lf 15101255887) (lf 3326223)) (node (node (lf 10805747853) (lf 8855401025763917086774) (lf 10805747853) (lf 10805747853)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 135805726941351) (lf 3457381)) (node (node (lf 10847144912193109417990) (lf 1053965465221333056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 7674521155976508391444) (lf 129207314800843) (lf 129207314800843)) (lf 13503521126143666995246) (lf 1026919677798285323))) (node (node (node (lf 188423) (lf 8043591158634331406380) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (lf 5704818709) (lf 1153058410315284664)) (node (node (lf 14161240211) (lf 8043699249423435006004) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1103496268921569316) (lf 105015642742935) (lf 105015642742935)) (lf 15101206689) (lf 3326247)) (node (node (lf 10805829783) (lf 1026922976333267002) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 7674521149379438624776) (lf 117111747289283) (lf 117111747289283)) (lf 1621361844068098150) (lf 3309935)) (node (node (lf 15637815463) (lf 9150593979034708475980) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082829) (lf 8781388851895389683734) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799) (lf 1116994971229945914))) (node (node (node (lf 1207006482449645572) (lf 1026915279751872556) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1450033) (lf 1103478675124649996) (lf 1450033) (lf 1450033)) (lf 8120885333) (lf 2023615)) (node (node (lf 118209782210711) (lf 8634040095779488186420) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155454634) (lf 1103509463463952426) (lf 104466155454634) (lf 104466155454634)) (lf 15772442819) (lf 3350935)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 6051198665889813790732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712081641) (lf 3473785)) (node (node (lf 1044936279761125512) (lf 9150566961834990714964) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731143) (lf 8781587015776552484896) (lf 7449731143) (lf 7449731143)) (lf 132507191877809) (lf 136347495432203)))) (node (node (node (node (lf 1335431) (lf 1117010364392734806) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204834) (lf 8486529212276024311894) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15101206735) (lf 1071965575314260038) (lf 15101206735) (lf 15101206735)) (lf 1859763)) (node (node (lf 1302663) (lf 9150611975841031946284) (lf 1302663) (lf 1302663)) (node (lf 3691405331) (lf 1103469879702585366) (lf 3691405331) (lf 3691405331)) (lf 14832853197) (lf 3326217)) (node (node (lf 85232590957989897410068490) (lf 9150422830154240180278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 1103509464806129726) (lf 12819292319) (lf 12819292319)) (lf 57731273252903) (lf 3424597)) (node (node (lf 11611185285) (lf 1035945568885194816) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476048404616) (lf 828753600296828940) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 15906726117) (lf 819754091852234763))) (node (node (node (lf 9463472261) (lf 1080990361923141643) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 9150639026026098540640) (lf 130303739076749) (lf 130303739076749)) (lf 6107619411) (lf 16712130775)) (node (node (lf 14027202705) (lf 9150422829054728552500) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319140) (lf 1103490771094913056) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1843359) (lf 3244315)) (node (node (lf 120957017735316) (lf 8486511180285328752694) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161633475) (lf 5903624711100845686792) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3178857)) (node (node (lf 12282355879) (lf 1080989262411497536) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398221003) (lf 828750302298767380) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13503516619794991923246) (lf 1116991672695062580))) (node (node (node (lf 1237127) (lf 8855247897879028072492) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1103486371437723656) (lf 7449600047) (lf 7449600047)) (lf 1098999269653364884) (lf 2105581)) (node (node (lf 12147925139) (lf 9150503893848021368884) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1103478676869480486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214430625952) (lf 3260715)) (node (node (lf 12819095707) (lf 9150503897146556252218) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 6493974564656153624584) (lf 13758931077) (lf 13758931077)) (lf 15638257893) (lf 3457393)) (node (node (lf 12416589989) (lf 8855473095452583051340) (lf 12416589989) (lf 12416589989)) (node (lf 8707854109071898132676) (lf 8781442895090918227990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023) (lf 117656804573248))) (node (node (node (lf 11611021453) (lf 7896125292435443646508) (lf 11611021453) (lf 11611021453)) (node (lf 1369155862660497452) (lf 1103490769752735756) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 991319) (lf 2105585)) (node (node (lf 963870386419851398) (lf 8412697181293080428596) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855786745484361882) (lf 1103490772168654896) (lf 855786745484361882) (lf 855786745484361882)) (lf 57731139018789) (lf 3211591)) (node (node (lf 15235063971) (lf 963882476215304256) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 828743704692031500) (lf 15503843527) (lf 15503843527)) (lf 1925227) (lf 3383707)) (node (node (lf 58827831877675) (lf 8855446078252865290324) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 828755801064947750) (lf 16040730831) (lf 16040730831)) (lf 8892402629997261095088) (lf 1117004866834595916))))))
set_option maxRecDepth 524288 in
private def p26165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189432c476580c633f23b0c3ef19bd019602a8064823301b408c41b380b206ca03dc06b00f508160378204823701b408d411f80da047a1b9c05b06e50dc602d837080eb01ac03a43ad80e20eb21b7c05b06dd0dde02d837686eb016c1ba41b780b206da078c05701e10eae03883aa80ef01ac03b407980d601e23acc40f079d081e0378206823b01b408e47578c4a326a3aac7750ed11cf63ba873c8e6b1dd439a470d8efa1c32009c76d00251d063b687408d9b1db436647518ef2335a344c7790d111cbe3bc87508e0f1de4383472b8e5e1caa390c72f0e411c4639787108e9b1d843a6470f8ec21c3a39bc7610e6d1a3e3bf868e8e8f1dfc3a3473b8efe1cea37bc6f70eb11d1637b87448e371bdc38d472d8e5a1d5a3a1c72d0e851b263aa86c88d1b1dec34646f98ef61be2365c77b0d9518363b5860c8d1f1d9430640138d1e004a346c68d00251a26344801299a701646694d158c7a31d22bbc6830aed196e312865a8a23189c28842c38c560b0a618c0611861072603081c88ca71894329445f8c52117a07cc05f01f103fe02f80fe8203017c08040fd80be03f207dc05f01f5143e313850e8a2f189c28b45138c4e144a28ac6270a291196314846488c318a4230445d8c521172231c62908c50b0631582c0858b18ac16242bf8c560afa32ac6250ca9195e312865698b718ac62d4c2980c230a2689c56b0a7d344634086688db31b641024d0f80be055c07c4d0d82ae322602f8c889a1713dc0144c7d80be31f2665c5af0485326e31f86528deb094437a4c7d82ca03e237ac32504f91b6e64d86da870b018c1c246d58b460912369cccb0da90c4612d815105de31f418886d30eda1bd235dc7790d7507fe63e81ff18bd34260358231006e01d2683c02506d534160ab80aa9a07009c1b54d01870211ca65accb5040d33fe2f584148d67101c2a341b580b206d204ac6b3012933f605f83fb015533ee05f8cf987fa02aa67bc409015533d614480aa99e702dc0554cf18bd2104a677c57b0c0933b6059814499d70a2c0554ce98dfa1a5a64acc950129334e12a8c7c8e131dec384470184c202aa356c055012a1ab43bc869700ca001c640428f851e02aa358c0950d5a1ac43bc876d0d2e1c04669836e99cf15ac29e4ce580c2098c0554ce3831a0c1c13e4ce1884e02aa66eccdd078532861f680551941337e02a837099bb00840554cdb84da088235bc6b70129335602a8cd499b31a6c38b469180aa1a4266bc6ad0129335604a86ad0ef21a5c0324c81990206d2669c00900c91d9e3be87670c19334634d86e6999f0c941404c95992a06da645c013012a322c34646e18e5a1b8237dc76d0df533360bd8244996f032465b47058dee1c12665c72d0d851b3e36780948d5f1abc04a4c8d85de025464681189993099c2fd4cc78d361a92101c2ef04053316037820299871c6c37b86aa99831b8439686a898bb060413482208e4b1df439247738eea1dca35ac6b501291c763be871c8db31b6462e827c997f153461c4cbd87b6022a65dc5650a8532e61ff80aa996f017c0b182d101f132d604a8c8b0db532ce3bc86d89963059c0554caf8eda1b4a34dc76d0d3532b636d8c9b04fd1a8e3bd86a28ebf1d7c13f4cab8af617f2642c60d190a1cc2651c77b0db5325664a86d29927016465146cf8d5a1de435046938096022a345c6cf0daa1a2c34986970e06324a654c6b101291a4604a86ad0d621a2c34886970e02324e6498064994f1db43804ca58daa1cb43814ca382ee06d2650c32f06e1327e1358220993b01d413e86a319371dec3724c9987f202aa64bc5630bf932563b686b08dd71a4c3754c9380120dc2360c7550d81317e62f827c990f321c3674c918ef21b3a35ec77b0d791bf63bc86fc991f046c04a8c8d8d7a322e3bd86ae9913032407c4c878ef21a5a642c77f0ec9320e34986d48e931df43a44c818daa025434986b498ff09ac10e4c7d82ee06ca63dc27d0ebf025437187790d591a5634a875e98f319fc2e4867a98ef18a41ad84a908b931d631285670ca531ce04083e898e318ac15082c098df21a4180887698db05fc0144c6b887e12323b4c7690c191c7e3ba871e98d318ec33d47238efe1c8a2bbc6250aee194a633c60d0e4e1dd43b446f18eea1bc2632c4ad010205b40a04c6384d608624f0c269043505f60be817b05f9277e17c82fd02f611ae135821a81b311bc23580d88e270fbc2f5871289bb0ce426e49db88020ce41e149d993b2276c2a5855113c1276e4f2854d13bd27664ee89db0a9e276232dc6850cb500060038001049e06d4630c27f18bf1b3c62ec7790dc5196631d86588a57149c295862298b70a8c15f4c59814600a20bfc17d02fe188a62bc403078531562fd860518a7099c628c40b0155313e25283e48e270024000836f0e26104a626c4a507d1312e312863b0cad312605d82928e271bf43bc871289bb10041dd44db89ba136c33444d589aa13443344c478c56069428b4c4586660f54621c3f90775066e0d7819b005131062568668987f09b410e4c3d8302086261dc3a90b0d30e63288503186f1dc4399c77d0e6530d6252866898670ea42484c318a7230a220fc41f086202aa617cc2f13fe11dc50d4c2f88f612044f8488b932a0c244454c2d888a111c0144c2b84f617ca614c18104d20722613c43f0915) (q (ReplayFast.packedGroup 6 0x18c431989371346181c18b830112d1181e31886070c5a18cc31789a3144a24dc340867b097e12f42d985df0ba60c044b482a91452122440e82f705f207f408b8d8313a630cc61d8e5f8e9a1ca26c1c0ab0856397c10d80830b5e360a72fc023038a03ec1714d839b06313a377c7470ddd397602f80aa9cb71dc439985009cb3110472bc64d0c45348e1d08d230749395627285009ca705646f54e518cce050409f8047011538fe2748e3e9b8313946e085829c9f0a9c07182c29c9b16d427385829c9716bc04482449c930d541b280289a0f005c6834e478e6a1d72722c0db0571390e0ce82409c8306741624e3f8aba143a63cc64318f1309e1d48c269c7b12b41f24e3b8b8217f271cc5510c6630e2379c7370de534063248d009c6f0fd471ac5bd0e5a1ad2719c4e50a0538c630f82c29c5f0ea42c14e2d8752122a715c3a90b1138a6221849a9c4f199c0a04e25881a0e8a711c02d1aff0fcc6bf46578c7e195a710c5c30c01060e0c181850c45387e05f84369c3b05cc0c64e1b8176379a70cc0bb1c2f056c055423384c208cc0bd82189c2b272c18488a6891b10f42464e138aa2141c61bcc370ca138464468e0f8612265a706c1591c1712e40b74e0987920f1c5c147738ee61612703c5ef1c0b1a543bb4e03821a2dc2700c0bd015e2e226ffc3ef1af60dd26f9c63f1be533161128cc49bfb00b41e480769bf719f46f94cc1845233026fcc04d01d9330603a8cc1198937de29c81c89beb1a146f9c57d0ca537c60a780c7023137be13283209bdb1a8c03b4deb84d602aa6f4c5a10b29379e0ac80aa9bcb01440144de389e6378632586228db7093413e86db198908161268175044a08126efc3f70a360dc26eec5e90501376e0ae80d10201057e0af82f304d60c826ecc2f318c508fe11f81370585375e25680890289375627185029ba70ba41604dd1833a0afa6e7c4a30cd13736251845c9b970d6c2324dc9888631da6e3c44308b937162ce86689b8702cc21b4dc18a0236fe39a874a9b7b16943024dbb8166022a6dcc49d0886117a6dbc34907a536d622184629b6706ac1614db18ada143a6d7c2a3058536b609381429b57193416e4da986c211926cfc0bb02b63152421c6870cd120b6343842f09bd2026220845e8ff718ac33447ed84220bf23e9c4eb0b251ee637c87148f2f1fb418087d3060e1ee415183090f2e1fec0ce82c28ff71fec340882d0fda0c1c3dc867d108603a424088089b33039c231482389de13b401447fb8ff6367c41187290e9a3662147c287051d1fee3fd84a71059369e30786689b4b17440554d9d82da05ac0554d9381d20b0a411c7fb105a20f42598822907f069415f483d80da01c42474835842216523fdcd931b3e01b403887fb0e9e1cac25088231b1212ac40447fb8ff620f46c9807100de16246cb84e1106a1fb418483070f2e1ee40d58d9d0a2215b441f4da389d614423fdc7fb1b26367a6d0c21105ed367e334862b0f720c1c3f647fb9b2601b4038806b095612842568d9d1012208c3fd883f1b12170c394870f07a20f4c20683490bf615b441a4d9d80da01c425584a1095a202441187fb1b1236446cdc70f0e51365615182f69b27364c41f85a91b29364e6c98d989b2301c40358d909b33366441a85ad1b2936666cb883d0b4636526cbc07100de362a6c9c07100d61d3c3888d930b5e36563cb83090fd91dce3b9874a9b271fec6c8c40f07a1363e33b82f89b1b0ff421a80aa9b1713942c44d89887a12426c3c0590e06329c6418ca9001606d26c2c0af0155127e24f849a9b070efc1e183331899360635186fe9aff0cbc6bec3711af733a40324d7982b602f467c4d77806601926bac4f10b2535ce1e5803900f535c625381449adf16bc1f34d3f8b3e34fa64ec22502ea3272685c15702dd14d627c8d0a8a5f14bc29a86229adb12ac3344d6b867a0cec3114d698e0a0dba646c06f04ae323265ac06f04ae0bbc65a4d67888211726b2c7550e4e122a6b1c43d0915358615082be9abf101c1c24d5d80be058c0554d5b998e01da6acc5a10b31355e275850e9aab16742e185969aa712f40554d0580be34126a8c489023d353e0b383209a9b09940b38cfa98a3059c6284d4b888231da6a4c4cf0821351e195836e9a8b17140554d43836a00441b84d41849e14742f385b89a7f13ac2cc4d3d879a01da69dc69700c93186127851d0bce31840da4c5184e6314269cc023036134de06f8193005134d62cc84eb09f206c2699c331070934c6016807499af05dc6488cb30366081c1638cd69a5f05fc0d84d2d80ca321c6694d2b80620192694c62b0c4a0baa693c63b0ca5349626b816e9a470ff41c24d2182c6322268fc4e31871347621786049a3709cc67b4d1982de345e253814299fb10943024c9d849a327266fc5a10cd11c8e391848a99af0bb41904cbd816632f236cc06f044a05d436c4ccf866e0cd43114cad8bd20fc42094c4b8cfa312a652c68118691b761268031044a05d410287790db9327665682049937093c3bac03704621dd264ac2e101f5320603a87790d491dfe641869d00c90b8632682da85b30b6430d82e08efb32941b8477b805a01923bcc69b00c907fe02c81fe8db3093436c477580d632723b6c05919011dae02c8c948d17016c345431180b20c42101c06f04051da61288cce8cb3) (ReplayFast.packedGroup 6 0x3b7476fc3031dbd3c16183830312a93c0e183830312a53c0645a8301118d3bfe183899499cf191467349a9860e26a24d7c307135d3bf618389c09df70c1c4e54ea18c4a3a8277cc44b00513bde183898e9deb0c1c4cb4ef3860e26c2778c28d04913bbe24089088e7302f40a047218e421ce2776c6430a8d06160c2817b0a2138fe1ae8e3e9dd713a42af853c9dd315442f74ee78e921d6c2f64ee580520ac4771c44d0c453b86183895c9dbf0c1c4a74edd91623b6e18088c29db302940b74ed78abe144276ac05107d10d7e1af83e89da706b428a4ed1856e30e2767c7550e953b360d085149d97068428b4dbf9b7e140a763c1a10a213b1613685fe9d1b15ac2a04e7f871607d272dc57b18d1396614582489c37120423a88fa926f129c49b400584a2001269bc1a31a6d32360a88c8c996b054465a4df78a9a396a3dcc5a30f71375605d8d0a9b2300dc746468d80b21a32693c6291cb134761328e1a99fb1a1c68e4c698b4e33f261ec03500ed30ee2568e7e908b055c07d483d8a963752412c2711bed1f4e2cf87d2901f19f469346578d0a195a3b1c67d18d10f4e1348c3c87a30f443b183d30b3a168c2c3479b809206c23ccc5210d150f4e3b183d307a115a6205826d01550f4e18587990ad2199c036807100d6203c3cd85a50f2a365c3a787110e560f4c247834506921e4c6e3878e901f15a4333806d00e201ac2d685a91072365c3a787110e560f4c2478345069220946e3880e8f3321142d487988ec71d8c1e847bd860e1eee18187c88ec71d8c2d187b5860e0c2c3c547638ec60c1c3f74763860e0c2c3b185ad0f151d8e183856900e201bc3b185890e9e1c443958d91060e01b4038848f0f031f9425987e28ec713943f4458786161e6a2b4c30b0ad216bc18387d88ad30c1c3c544938ad219621e8c7630f7a161c76887b707a21e9c2d785a10f0a1eec6cb84e50e963b3c3c043d189263b443db87630f7a161c038806b07a21c2c3a38ec489273b443db87630f7a20f43d3840f09261ed241ec5870ec61ef42f585af0b421e143dd8d9709ca1d2c3c0c22f0e6a140a249c4b30ec61ef42c3807100d601bc3d984930f4e20f4394870f07a217a43c0874d18751e062c387630f7a1e043a78ec59b2e1eec2d1878504f61e9241ec83d0f651e0624987a70cce01c403587110e563b1a249c7b30f021eac03680710b56168463b87b70f7610e46cb874f0e56124a3c0c06d00e23624394874d0f0201b40388d890e521d3438787630f7a161c035806f07a60f441a485e918771edc61d859f0f751e063d385ab0b421edc6cb87ba8b0f161c3de87638b523b2a2c3c7810cbe01c4035806f1d9a1eec7698ec50f2e1d8c2c38d970b1216cc3db84e10c8616b42af853f0a7a19ec0e089e1080e059c0558c1101622e923b1ced300da01c43a7872b091e1ecc25987b50ec61e9c2d78eca9d8b3b4c76687bb00e216d47628e4c9da73b3c3db8ed18b5a3b2a767c5490cbe152c2a887970f8218f43294ecd8b463b2e3c283090f491d8e2078d910be61c443b14ec787a601b4038834506921eac763845c9d93117430c86529d8f10e422184910f653b163a4875b0bdd3b0e30f85429d8313ac2cf85109d7f0a8c17c4ebd86560dca75dc2250de93ae6202826d0b221782345cd7d0d1525d62a8854f12e93ade251845e9d6b133c20a4eb382e6096c0d94eb18c46333c757c4f5005127860c089e09d5b168427b83b10b253aae2538ea98d0e3a12753cea7131a11dc4dc4ea788ea11ec4cb47b98422090a208c3cd00720fbc19587b91a8e1bfc65386f90e2e0d2c24184108f730f3401c847908fa0d2c3dc84109d4b11e423e847f1401396e31784e31cb61942751c0a3012e018c02e8021002a15d42bd836b086e0e7250ac52114293a8634286689d3f12b40a24e9d8952118a74dc5ab0c4e329274cc48909953a5e22986229d2b186431082e29c3b08c40b9824f1d2a1a943668caf1c3a06cc15982c705d53a5611880749d2717a4184827e8d1b01bc0bb868c9d2312ac4044e8f8c3a118a415ce6f10553a36118807a8ed70b1c3b54e8b82e606ca744c7df060e1eba649c25519253a1e36586e49d0b16a43344e83803a0054315862901d933060938cc09cd7191c73545458c3a185c23945418a8a185c2a04e818766164a73fc5af01120fa2737c6431cdd0eae19783aa9cfb19147394e7b85ce19626bec011000e35f273cc5a50a1d39de2908b5a9ceb1a5c37e836e9b03360403b4cd18b5a19a25d8c56707452d3e668827e9683018402f805d16822d3c0898bb09683018402e810d020e2d02739c06300be11042394dfb8c7637ea738c10b16a52efe0818b5296af2d5c084810f17692d5e5df810517952d1e5ab8103168d2ede084810f176d39be03180610b921512736c4a10cd139ae030805f062e0aa41714e6980c2017c15082de9ccf018c0308e6589d2150a731c24f0ed91a2e34581b49cc3187431081869b070884660c2a905f128a60b98a1584ba06d24e9c0ed0ef312ac22e46e186e2024c0da46c38ef21c5a353c3d904070ccc1dd400f8c8e19ea002c2ef0452080c08c8005001e274a101c6c30d821b843538203000e01d24e9c24d1981180e1a086228bff17fc32f860292d305dc3b646078972181a49bc1411ae2032c09546078c62181c2598a148c0f))) (q (ReplayFast.packedGroup 6 0x18842558e7308be117407383530051397e7a18e5f1e8620ac151902a9cbf0c2c183847b10e1123e2c18e5f091d3d0e6fd8f5310560a8c7a14f878c92188c757c4f31d5d3e1627a8fcc905720ac3ce8f849ee70e0427985429c270d147c3482ba05e1e746cd8757095603a44048465068a37dc07482c303120b04255879d1f3e3dcc7c8902703ca384c415483186ae118a415c82b106140be3ce8dfb121e1e746fd8d9b01d20b0c25588331f3e409a816c30710e11e76243879ca05711ec7d6502988f61204442479d9bf61e747dd4f439bf63d0a779cef312091e766cd84870f39404e80989a48f3b03a416184ab1f3e37ec814879d204d40a607482c31bf612ac7cf902706121fd2813c1a303264094616835308c540960c981a30051408e32581c309e60dec2a1502186fe150a80fc44b1bc5403e2b8900ea03b227c18489c09e6f0c2479b501b8cfe17242fe8d4d0bf536fe07281a3058508ae6df875b0e661d24719822b20093c3e7879004a03317a4129875ea02f0a4421985fe9fbb173c2654fdb8612223a6cdcfdb090a366c6fd8fdc9fb7366c7ed4ea79d4e269280ac5a71881366e2418d9aa0270c244484d9b9bf6366a708c3091109366e2438e10879f366c1e750118e461cc2807c897061226ca7cfc0231f3d1d8e3b184caa01b3e144644f7186163dc2805c0871d3d3d3e15187579f0a3d3a3aac2970c721d522b3c5670ead34e60268d38912b22544814ecf9d9e401231fc63f0aed36fe27285ef044e08bc6df9004a0130c1c42f4855860e215243dc87b119d401e1518682a00b13942c249bf860e26fa43dc30b10f5400e25680e91b9540061748c4a8ec7102c3b14fff8806132a670c41919c13ff672f858299ef018c67b4ffb8a92203a7fcc3190ec609b46ca4f518af2203a714c4ab024e38a243bc3a9079d1a0e43b83070d0521de43b88ca9e9b3d347a888c69fef049c7d44f4d860e3d32795cf2b11853fd623e89889fd711ac17e80231fd53fce30281e1073d3fc66b583849fd7009c22981828e431c842834853827e050441fc04701d915c64298feb0ae23f6c242883e9fd7121c41fcfeb054620fc7ee4fef81aa03f27f6c6430cf53fae151857109063fac41f888c9fd7120c1518571107e383a7f4c44b1e253f9e3fa8fe586121e7241fc2e9107d3f8e0d285129fc3112c3114fdf87f20efa7eec89b061226e27edc887061226320d7c0e5035e0b0a429c57310a53f667e08fd78096050a2f8c40f0be13f560e685429fa709ec2f74fd186ca144a796c4030779214e7968f431e5a3d3c2b8848110a53f0e3248fc29e5b3cb47a94fcf87020e8a7e6c1bd0a853f2e0e783a09e5b3cb42408f849f9313a42894f1987023c627e3c64b1f853c962d28f249f8b169428b4f2d8ae23cb27e1c3810a853f0609f8143015e022a7dfc43d1865378631384e91bc13ef60d385168ee71dcc3284fbb9ea63d0a7dcc997060e23b27dbcf2d10a7214c461492d8c6618bc4964fb59f360bda7d9c0bd18e53e6609189de8ae30d847cc867d095615c27d8c403077d3e667cc82a301d206941614f998956359c7cc8fab121e11f447d4faf89ce16d42c24fad90aa0c244624fab890e11fc478485f90be0c244674fa99f2e0be40ac813e9f4f12ac2324fa59f360be27d1c47d11213e867cd80291f3f048c2354f739f06048c7c18f73024203ea7cec09d09953e6e15782b100513e662b98f53090e3e127cbc13f028602bc0b74f119e220f9a7cac1a70a2515ce2b9880e9f2709b433d4f918c6218cc4994f7385520c5c3238f7305c53e3e32f867a9f1b02a42654db18b4a36c27c5c33307793b2622087788ae315c47644f898c96070c274855f0a7d225618588949f0f10e422e4e3f8b5638fa7c2c30b060e21d27c1c2a9062e0be27c0c1fd1eff0aa418b82f69d63190c7584f7d8aea143a4dac30713693dee18389ba9ef307542a04f778b4e19fc6204f758c9613d43114f7393c20bda2a3c61d0c32151a7b7c4a91edd3dc618488c89edf021c1b383e888d70bf423582f89edb0c2c43c4547838a151a7b5c61f05ed3da61a28f5c9ecf13bc0ca85109ecb19243114f6385520bfa7b0c5ff1ebf15040ea83a29ebb30dc72a48538612214a7adc43d1eb310ec50b4c73895a31ca439c30710e52176466830910b93d4e1838f529eaf0c244634f439e8621827a7cf4f1191271e18389c69eab0c2c44f4f53861621f27a8c30b10e53d3e18488589e9b231c18488569e970c1c4dc4f49860e26ca7a3c307134d3d1630786110a793d0e18488d09e831d0c381473b8e761dba79fc18b197f138c3178cbe9e7b0a4430248ab8c5e22aa664ccc90c093cee32582de9e7313a43258f289e6f0c2c4684f35860e245267ac291015521de18588768d070c2442d42e78d060b9a32ac26d05ed19061488cf485cf19042bc82e70ca93c7e3178f1e8c070cfc3014f3388ee120450c4f31885e17ea797c6130cd13cb61838f2b861621ba794c1c30a851bbe37785889e4f0c1c4c34f2589d2156c2884f2387f210143004f219c92143a78fc54d0ca13c7614686049e3728e423a8a229e33192429e4f17867210041de4f15873601141d14ecd86663b32789c6450c453c461e183f907d13c3e3a587351ca93b861818ee09e1b009400d80ec9e170c0445a4f09916e3c1e18088c89dbb) (q (ReplayFast.packedGroup 6 0x120c44d50ad890e1214443402198ea00826f1c62b1bc542ae2f68e479c8e140281cc3c70bd93c8e616845c8b8b3c8c2e28592996310b4658444d889a11ca39bc5390741140e27287370e9a40e42814ee79dce160a854c051208d370e1eb8dc28d0b1a143294c1d8a42147460e50a78e661c7428382b708b1429610a82090ae1428e0aa80bd1931428609d8668a13f09fc209871b0dd9427605c805d02ce33e284dc269015542661f9832f06dd425e195845706952ece08781091765368e2cf85751b4542362e9908c9d8f168c2ba84eb1d8d42562758594a127170c2fe50918b861652744ce8908fa200a3e3ce6b0f8d423e1118074a11b018c0308e8ca11713c441a411986060462842cdfb1006121c842508986021f5a843c3070f7d363e30d81271b1d42163df8307210737ec3fa47c786061f1a7fbc4a11fed420605180a10b4616a42f0507d9d0a15c2419c57f0bc120561b08db0900741f440a86451bf620cc83e88151ce612144014e059c0a1942081c10502062d9283fc345081a0e7283ecdfb08fe20ca73dc57d1cf5416633f800ea07340140c481fd04853a3e2d68e8f0a2920d62d188349bbb094c6ee45cd8aca17327a1c67f1e8533760448cdca047128481c4e378ad6408a6e3c5ad20b1335e24e8dc6908b032442243e380e238da100c25519ad07fe10081fe87c30f8c33383e08efb14843be8a14a0f7210c2b85079827a092283bc6430bbe19ea83ac1c10a7d41ce2e48c790ab635342fe5071a03631e2837c50f1ece3922836c0bd197136962e78da4a0d7099c70c4f95855a0aac3258e6709d2408c7248f951f2d41a607a8544a0cf03d416f42dd85ba073417150659f2e404a2e6c2890b9a17fa831c0ad01150d6627683590a1d4186087810316a1417e277819503760aac0c3505d8376061a29bc5370c45416e3258542a0b313bc0cc8510830b06141104ed981363b6282bc155025541560a28141019637e2829c04f01d94146156812aa09f00a40918fa49fc3112c1a14fa38c9a3f826f1c2a11bc5273e24389ce909b0c044264bbf9f46226a5abcb5716c22efc5a2504d86b211142314ee38c923b8a72bc12301be050a224cf9708910876130821c8893112472b504b84c2099c2ca504982ba03ea69ec0391a79087e0bd821ea04f0a8c1604a2b82ba034407c4a17942e409c5155047866600a219fc33f0775411616f82db2087058c07d50318c42187c81840f781ee0b7a804c4eb0b4a1f4c2cc817b20113d661508e56992b325416c4dd3894211440928f2d093527de6e98f5913ed410630d8e671f3540fe09e82c2a077192c7cb8622a06f098c29f40c5818a323281ac2df202b035431150138c9a3b8a804c5990b8e08627fcc5110c3e13b427782c31fd7037c0144fa1854a0a9c0144f9785563e5a65ec04b19793e5e15680289adf35bc7cb4f9f9c9e0b0c15280289d9b03a4162442993ce10a2750c64d089a0ab43114e39895630b401480e108bd210e25388429c1f022471e4dcb894e3a82066c0cd019e188a6dfc09d014e05ba6b7c15b027d33762568d6e996b05dc65a4c659b3a02ac03f8936976313ac2d182110b2a2ec4093867905f52ec65d885a3042202240d08246989f01fc1224bb1842213ac2d185990b2a101476683ba885310a44cb49e7890a2ec21a8c48513cd007e1a8801e976311fc4c449e788fe279a215ca0f08f228b2214c47913490d4615485710d023dfc18b800f1ea609b4804401f8ae2129c00f86870852137c2b88687202a1854632816b02da183c21485a71e8612f466e842b025e313a00fc01f0ae213ec1a8857109722ec463ac48508fe22125d8c4851762139423f89ee976311fc47089f11252062c71c435185463d4c2b88dbf0d02129c21184df097a05b4215812d05820b0c0f181e503260e941d1835100c63e8227dcdc92075007e00f8dfb1f7510ae17c846b206e0bf200fc5710546372c31584b90856007c5d88021911a11e4448401f85463d4c315863b1ff231d43119035003e008427d4bb19b96383c31582a30856397c31d8bb11fd5383e7078479202510ae72f8f9f0ae218642158feaa01f18a4253900ea07b31f423949178a9a154448b503b894e0d6c2118c7708ca111434084a718af137c09b8c5707c116260fe8588a073049c24d5037803e37aa2c4c3a70b11402680490358d02129c20d903389be12f46ce503186863e6a817c4e50b0540ae21783a2a04f0ea44ea4dcb81d215c431484a70d0219a46e585b0a013007c10d4851860e214267acc790aca33d418c8d8c99eb172463c84bd0bfe0c6467a487ba01221ea807c5b11a21401e81282be887710f421d89989f9b0d146fb4f93914e062c48e4f9183fa3c3a632c571024e319400f846a98cb049c17c82fd18ca12c425a8dea8c7b18f463ac68518e93d4e18d8f4f82420be27a1c3190ba219ea5f2c0ef17c9374e21e843f13e52ec631586230ae2374c00f802100ba018c27d8423176108ae2a585b50455374e09085711ff2374c20d8681094e04b426f442b82421a0430c84530042333c19f842b1aa70c647c982f68857129c20d83e10102354a20dc42b083602aa72fc4b30ae12866255845e905711fc50c4571905615c4807479d88f627aa2b8c79d0ae220ac8034d9b81d23a42415cd9b1e9e20aa6cdce5f1056366c15882af0c36) (ReplayFast.packedGroup 6 0x3ea425683bb170e426437f8703194e1af43968717023a16ec1d48caca28705245158b72a28319e45c6513f94562dcc0a3814902a203fc5ba8b810176383289eca15170944ee0f78b7ea27317942f38b8916fa09943b246c98dea0c940a686c8a26f01fc0a251358cfe02ac6d283fd0c010b2e0b382caa2333c9c46f50af8606253a728c48522312f564b1848312e52f2e43e830110d92ebe2d4828d224522b619d8305061222b2165c539059613248654b6196c204345e54b95821a044c08a8bae97232e44116822517292e465c8822917a931a652d832514bd21961808864947f42b485748639f2e36aa165c67f05950cf621f8b6886770c1c185830310c50b2e04c84c90a7210241c2815b02c228fc0b2833b003600942bd8d33059639443028c691b76448c12181cd067939462fb828d0116274e25683de867b15ec302838f13a62d5a165c099099214e42048271070a009c0e4864702b6058451f81651a660cf46d8801b0596072c16e82a1048a06c2165c099099214e42048271070a009c0e4864702b6058451f853904e210241c28027039215ec69982cb0bee07541d242cb8676006c012857b0c0a0e3c0fd82cb05ca35ac4e990de947f16a42d38e50941b28fc2418a0c8d871b0c85c513387de3ad2898cb3516521484575512f80a20daa1ecc04b0c4e18a419983d8a1730f1c85c4d038c4e18a400c8d02965744bc28e851f165544be576851b15cd44b662a8a4c9987330c209512b83121ee2638c2e518e144a62538d10a24f0d846b34da9894636a279cc3811e71279e63a830913cd3ff633f84250b4e17ea5b4c3a91ffa122a59ec5af18812cee30d861f0a792ce659d8b691672089459e4b69845208b45b44ec383b2150a5b6c61b1d852d9e5bb84ff17051ade38286b696772cec5b3823116d943c632184f121e144962d5850e8eab10fc1d487550e96160a094c4eb004a084415888351a7e0bf4202812907753b4e2d683691da5448e0ce8242a21f443c47651218c4a18a4315891d01ba283a794c6110c1e0e047944cef8cba198c677511f922e24442a78912a21f0d2446f4ce599ca14fa77ac4031da3102c2c94c5598aa0374312862b0906121447d84b9121d315631286290c56315447088ed090e12e44724c5598aa189431484871de9315688f862913d2443c4fd8c550c52189c4fc84e30c4a28043178ed0a23f3154308860f0c4a18a4331862b020e044408984b913e60c2c63a911f13da15ac5898aaf158a29a40b6815703d207640f182eb0486416c29f837f04da397288fc6270c5227ac31289f318aa0adc68f511584e6056c8364c85990a1402887c56b221d12de25b80aaa22705cc883c24f036943fe53490fb83ca29727a5cf4b121d3d267a4890687b30f641b54d81a1320f246c050978bbe14fa62ad0fb21fe152431386250c56443c87c8c551e7a445484b4f3d8c4e1894314911098ab3154052809b21fe152432e8663220d315687f8549221e43e488e91131e7a132487f8c550155447687f911d096e367288ed0ff0cca197426f84bb083d446e6ce841f09bd43e624285490c4e18a488190f9222e153488cc48713f1445e24389faa22b037448a854b1239444e31386250c524444312862b01ba120c4875111940e283c2a58a0aa21f43fc31386110c1e18a430983810a7a150c23981c304e2059420580f9002e0094055806907460e84670836a9ef73dec488510d860e249a885c2890ba217f2884cefd1229441e1448da50bf9440e3138629220644162a785511405440e3138629141328142a68a089e7b197433184331e7944061be83fd074543fe307861300be43f60318472a1f7189487d89a50c560c1c47d50fb890a18a431588e1060e262287cc6650cba198c2178cfd1b3e20b262ac65d0cc602742108c54a1ef10cc30250978c4a18ac06e8918807700ec84b50f58c960b8a247c3a9091d305e2d184f10b292f8e6068be30592305a3b9c4e70b6a153c3b950398b6a40e4726450384ee140a6b6c6291ad9339e27883810ba6339a879c20d05f943c62e9853ca1df199c22e50ed834241ce2d68510a0cb4194014455b8cfe17242ad85a520e617ea835c40b20d543ae17581f2a1d3190c2e9853e8d27189c85083dd0b5a1a4a831c14f02922d323bac32504a21dd2791c4ab1e4500fe01f9062a1cf01246dd5011887a13941a4850107524042671c6d1195e1b2c3738ce2a1cb16ac28b50e3808e36ea6b0c2e51ac14386136906ca1bf199409f50dd8b3e3df286dca2708f2282a86cc6491f0a3dcc014479987ee1e6235bc14d0d6d435e20585e0a1ab15bc76050d3895211923bec3f702e60cac3be46e99c0a17ca364c1690d921ba2738c1151ce12d4608a810b16a143460c18218a19f100c101418d86060632830c32f07e60dc27c5c3f91f152ece0b280fe96872ecc8308b42973301bc0368b988db705d411286da8db32df45bb86d916f5342e05a8d0aa093034482450cd808203b2865c40106720e12514c51d14521b5c3a28552a193361c1b890c7801a4316008876ca1870ccc79650958b3e425276bc4e91dad430632f8242893f0ecc24f50bf819203f285ec16301fd347e3178d1e969f2d3c03250bb80a2340c0d850b987da104a85bc051036142d621783a4a16703a463843418c3a126c1a08f2ca163100c1dd50af911a)))) (q (q (ReplayFast.packedGroup 6 0x3d0406a80d3004629b40e48093170a14cc29d8622812729b406a80d3004607242988b8d06da024c12a8b3708060ff45c38b890e06450a049ca6d01aa034c01181c90a622e3400e91630156024c59b831101722e22049ca6d01aa034c01181c90a622e341fb851901a22dcc036808f0d2200748b180ab02922dd47008e192285023e0118a6d0496096c29b8b8d0eca07240478b7101a60354298408f849600748b182590a6e2e34011825b0eca07242ea80ab0a32095c5c28093011e030c35c80f100d22cdc077810906ea2dfc5ba8705039a1a7c8a48b7681e311a407846b98496008c12d87650392146412b8b8501261ae4382846906e91d9612d8d1b16fa09447c54703970a07240e585191ef22ddc72e8b3684af096412d8a6d04ae2e1c381853717191c0e0128023104a14e42c682ad0ec914de29b825a84af096c3818f8b055a096412d802514da097c12b8b8d16f614e42c78765a0264052381c3a704b2096c1258025002e0074011916314da072441284f11aea14b429d8b8d0fa6166c2d085a31716097c129821917022df47cd91390eca072c0ea862317122ddc59b8c2d00621b0c1b58b8284b3096c12c8b8d0a6f094c73142598816096c125801d0046458c055853704422dec1268b7d0e0609648aa47038522178229bc24b003a458c055825b004a005c0118a6d1f363dd429881c90bc20a4418b870316f914c629885369eeb009400e80171f36035c33c82f884b72de412d8b8104ba45022a3c2ab0a8e3dd28b2c3f104be32a27bcc1ed1ef1458e0b28b7102b645860858b74a2bf0b24759515da2762cda8adc183044142e627885910a7d354611083c305da3542836ce03166d0a0612982809f173e2c5c04e6396fa346e0e98b7e8503179c14045b780c602ac6f5826f04ca2dec5bc8b7d00de05dc68d85b71cc5405620483849d0f058c0804e35817634125b3c271081217822a9cb830656154a188c1d503ba2df43978b8a801b003412ac1d916fd05562f590b8801b405402e800d171205545bd826d1af1055680a800d171202d402e8155014a34920aacb7907fe0554836400da2b640545bc913b171602d402e800d170a102471a8b7b04aa02ac0aacd0502b205545b88b8116e60b241884255a02a2de489d8b8b04ce2df42f5871902ee09545c18b7716ce00f411291471d0e063a80ad01522b744ec5c5839507162e240068b84a02b44ec5c58b79171a456c38c9014a2b744ec5c585e7229540565bb8b6714513ad60f58b7e9c6b102405a805d04da385a68dc51f0a3a2e1468d8b8c8ea309a45bd806f04c62df41388b8d00ae092c1f885e91c69096629c8b850a522e2c04e80990136096459b80b9016a33cc5c48b7516fa17ac126822504fe1bb438d913284b305d40c48539170a14a45c58519013a00c40328d7f0d2e1a6434e8b871966096436586eb16fa09341128205031e09fc2bf8b670bd60ccc5c483d50779096605f8b8904b20fbc1f88b850a722e3212cc0bb16ea02fc5c480310a3201bc75a8b851bfe119c3a8825704b1376e06990148ea30154084875116e205240a68b7317020b5c6ed4eb581762dd405f8b890062019428c86970d3e324438d915b16f214e42968b8d1716179475a515b82ea09540da425984b245045c051599712380405c8b7522af045459b515596fe07345bb51538e322dda679c05d19e545460a682510ea1321e64381b69bcb333c6f2514f82ca03ea8a6c40b1719452605a8d2b166d39760188d7e8e0709445c0400d816a01748a4800d00220cbc5c3914d0e06101472e851f16f209c470b4e5d816a01741f7837508ce11a45b88157209239748358c5116e609c45be8b8102a2398c5bc5149a29245365c6872f2295452605a83ef0e060dc41b7851f08d22de45b8827102ae102c72e4703816a01743818c83081645228a5cb7d03d22dfa8a4c15b0156092c136827116f62de40bb851f036944fe3978b8b227644fc59b5147844a09fa7a0c2d316fd154e28d8b671bbe3d042a94f8b859e2dfa4b4c06f12d13a4e29083f7194e32bc1b88ddd802228526ecc25d0f3135061ea8f8a8def12644ed45b78a3a324c36b86f70b6e15fc2c08b871a82276a3b6c5e7049e01640b8800b0022001c0bb8b7b04d6086c110822305e609fc5b986e7194e1a6c6ef8065170a2cdc031826b080e059c84e8deb171202d41f8901902922dd22dbc5e70a3a093c2db45b9849e01643b686b50ebe05c40bb872d04462dec2dc8dd918c615fc178846a9a83051c0488495081a37747008b75029235026eec40100c6179c28e824f1bd62dec0bb8c9318c21b5c64882250dee1a5c5bb85b90afe3c5c1ea8b831aee2cdc38cc1e316fd12560488b890e5e2e1424a87189a8312645b94719867210042f384dd07860f142bf84131a821cb438c449597121cbc5c2833900c614740488147049e29b424c8b73029e2dc42378497092a432c07d80ff002e0b1c81d81b709e21b5c1a0871b078a33c2397c72f1bba1cbc1298e928e5f146c12985e907de1b8c39785bca2872df4129879916f2450c8a2c1cd16fd450e5be82530bd22ddc01880650d3a1bac13f8309050144fe129879916f216ee0ed8b7e823b051c8a18b751a1e009406180d301a244fc07f8b7316fa119c0a88b8101b238345c28679013602747008b8d064217a425c84c105da) (q (ReplayFast.packedGroup 6 0x2dd4047827104da09cc5bc8b7b17020c9438c8b770db21b6c0ff82c7059203e45b842ef81e22e2405c800d16ea01748b18b8505de10045c683ff015609c4136827316f22dec5c08c93195e1b9c75d915288032e140788b8922762e2c2f38719072a154a177c0b922762e2c02e91630a3e146c5bc8b8d04e232e2078c20722762e2c047916301e22dc4200849505de2e1224ac24f07de147c67f8717194e32bc6a14401801a133c5ba425b970a2de42058b8d1bb21cbc12d43859a36101c5be8401070a11bc701440186622e0c0198339170e101c03286c30bd617a45c58b8d04e21a7c38d86970e0e0fb41c48b831c1200cc361832d19e20eb42f1883317190fd6275851484032e2c1f18b7d16fe08045ba81ef22ad080605e85f507fe100424a8b7b0d2e32cc1008b7904e20fd224ac00d166e019401983931705080604791631922324c6698519058e343c5b882c9170209cc2f0857f040110060068b37017a0ffc1368d051c050fd68b180610a52426c0e885e116f62ddc2bf820487c73ad45c543bd811e458c17743778b460922188cb37011e458c70182ef88de03ea08ec2c70239098e1338cfa84b745745c5425982a60c3212bc59119b5095629082219b0e431c1bb420784aa2de20dbcd771705023e047811f96e241b4078c00d22c1024e68d8b78811f00940788b8d04ae023c2988b84811f024c0788b8d04e22de408f826d16f605dc047809b04ce2df40da851f171609cc5c08cd316fe0b1c0688b7305de458c07f81e516ee1b6c19284b902de2dd208fc09301e22e341388b7900b203445b98273170209b45bd82ef02ee0884054806d011e030c01286d1195e328c35e8ca9040e047c1f9857f036d095e04980f1171a09c45bc826d16f605dc1398b81015203445b980d501a6023c53685190a5e2e1429986d3036903c604980f116fa09841318b7b16f2095c36882590a32324a12cc2570da2024c0788b7d04c62de41308b7b02ee44f404980d101a602a401280d90709095e0688b73012603c45be8265170209845bd82ef04c62de40bb82210152023c061802519461af4103811f0afe16040dbc48907862e1a078c0f116f206dc59b805501a22dcc049826f170209a45bd80c30382096c64641b781a22dcc04980f116f209bc5c0826916f60bbc5c0800d16ea0c9436d81cf16ed03c6047916301e20fc41fb825b17122e1428c846f070e0e3c5c18b371aee1a5c64881b7058e03fa078c0590442024c0688b7300da0354069808f004a1ad43758c8301e22e0412b8b37001a2dd43b485e70bd22e2c1cc8b8884af088402c80d116e601b40478ca9012602a401282571d262e1212bc46f070a146435640f18152026c1358b7b02ee28540788b848443024c054809b01a22dcc06a80d3011e009400e8091029205445ba8b8118a200341378b8d166e2de40788799170903c68b18a6d0b6e11bc5c5852b0709024e06a80d3004a00748b18a6d01262de411080ab06222e341de8b8707c62e1412b8b75017a38d45be80f108de0e1424a852b171503c600e9163044202ac12b8b751c020c445c68e3516fa17a41f880f11702024c5bc80d116e601b412c85b884af0f8c5c283bd170e0c445c6809307ea0fc412d8257171213c41c690e887eb03445b9814904b20ef45c38311171a08840498b7900b201b404780c3004a008c04a86b50d821cb44b485bf16f615fc6a8425987c62e141de8b8701a2034c28c825887c70c445c6809316f203445b9808f0a420fdc1f143bd86222e340498b7901a22dcc04783f5077a2e1429083e387c62dd40a490c887c700343cc8b36877b0c445c683f522c608840788b8101262de402c80d116e60354069808f004a29b41de83850a32190c31184f10a4e2e2c89c83e30b7a05243a98b75195e38d40da876d16f90ef606880d301b10c46078830d8cf22e02110c3eb01e22e04047822116fe0b4408e422187d6024c5bc805901a22dcc036808f0d6a32a46418ca708162e341108401170a14846ee83eb06e108860688b7300da023c1f5809316f201642058b8d1952329c5c38407170a1484197837081e3088420583bd0d8208840688b73061a024c5bc80d501a6008c53683110a3214bc5c2853301e22dea299c151011e030c012817705de25a4649811f07e61b442448b8719460f0c2bf820681e3174c0784311804a08840688b7301262de402c80d301aa00748b180ab06220c3406180230a6603c46468b7a8a670164536857f0ce6188c2c78cb516f50c465368531170a0fbc5c4831107e62e1a188c311085a170c796453188de40521dec22101a22dcc0a8809316f2016403680d501a6023c5368095077a0fbc1f68b85170e11bc29790ca877b03445b9815100da023c0498b7900b2025400e916307d6456405543118bc21634339862284432e340688b7302a2024c5bc805900da023c110825b1952329c188846708de2e1429090c506ed0c4612d80251abe2e145d9809316f214840688b7300da023c0a8876a84b7034c06883f707ea2e145c3825981b2432a110c6430a322e340688b7302a20c340498b7900b20354069808f004629b431184f101e22dec0bb82ef0442081c2c08b8712d2095e012801d22c60fac1f883bd19c22e22110c06d011e030c36f8ca30d821abc08f83f707ea12245c289db170d03c617c82208127) (ReplayFast.packedGroup 6 0xb8a5e9c28519d52ed630d86150c42456a5d3c30711ed166e278859a968b1dac5a24b9d8ad63ca25ccc15b1a4917162ce85c4803f13f400f4b7796ee31e2002c15100090eae1f983aa942b16bc50a4b9387de351a0b1c2d702c516de33f85b696cf14e45b348ad844622b2418c4a910612e4627890e8971b13ac86e4b8ba2063cf25c4c6491ee52e1e1fc8dc2970b15ec80b4b838b3a42425c0c06121352dfe2cf8d5696fb01ac5cc4b7b855a40d25bcc3f120312dde737901a96eb18ac7ac437389320dca5b9c04d18d9246e07380e11d5d129625285ab08460d741ef490b8e0631e247bcdfb123623dc243890a96e309dc20685f296c3128483e4b538b5235b25a2cb3d0ae12cde2d2856d21ed29b61d28d33074528be1b1846091ef23dc48d8df511ee18ec48d458d8aea163247bc4b908fe23da50ece070ca128561ae8a138aea3b2a508c62719a116f631485bc93eb1e6461482f693e705cc118803719c527a664a80f88b37174c6ba859b0b460f4a4d3c6472089266625081271f8125b62b790ec92d30d746d849659b3e181249dc4a908b91c6638c8b91172524c605d816e912711cc064903c90db085c0c34813862e0cea3ccc26f03911db627185368ed7168462047658afa133451f4753860621b21fac59f07e91d463178e050bd91cbe30f82ad0556392473c472d86ba439238cc07317222f4c1188bdc8e0709bc6a746df81ca037c75746db857a37e20b1c16304de0c8236cc06507de39d2369c141008e04fa368cd7b21311b0e0678ef88357208c0d582208d7b170c35cc6450cfe19ea353c599048e101435346b58b423a022b0c56120e11ac60b38c788d5b208c28946918b460844123468b881e17b22dfc5a70d0e30d22dec6871b9d149e07285268b7716a40cf8ef08b7303946d745b78b8619ea2c7c67f221516368378f67104639247de45818b8e35122a9cfa1058514ee71885128a6f0d24280453386ce3a72200c4e90aba3f42099c62f080228bc319893b0c622844099852e880304cc25c86310c6624c431686810cf610044cc4531851607d2297c3810a57070c7464515851a16a467e4495870239921f2c19d1ac10f8e2d7824882670f8c1f286790cda269c099863312760c1c184830111fa224c4b682a11efe08ec6c98494826718cc49d863114221454401830706120c0447e889312da3afc6ca8de30ff60834099904f0a4f06a46d745158882125624289f487cb12e42ef85dd07c9100618b830112c90f9634084bf094e18c4409911a87c718c43178a2f0972284a1c2cea5070a121424389e8879f121488b43bd8806385a048c091174e2e741128ba4870b3a9450e8ea5090627ca1b9c1611ffd0c461549050861b0c345da811316a50c36086810716890bbe035824d04521d7a166c54b09c642aa12ec3a9079e309a12dce7116c1096615380df1b6509561ad90d2844316b428a420781d21d5a100c01701be3f020e3c5a3042216620dbc0971f6602f485483e4836b16842d78570823f16bc707411d8c3e185c16d40f18b5a068476b40c184e6379a049c05d1c7102460488c11045a2ff2048c23104522fea047c661028900361bb8c5c800f047c003800d166e023c05d811516e9023e078809316fa06dc5bc824f01e2119c04886970dfa3244047811d036a00441b9408f81e2119c04886970dfa2df40db8b79049e00340038c91011e2e2406083ef06de00440d982c71a1d0246047916301f2003459b80f1000e025c0478a6d0c9a11b4695806516ee00cc048817f1bca2e0a0dbc08f22c63d0407c410188f612044c440f1811e458c07d409388de2e12048c08f22c603e41668b7e800f003459b8e03000e0ef45c24007811e458c0038091023e040423380fa800f03c45bc800717120474049824f001a1a2c59b411d8a420472080c11f00be06dc1f98101170d06de0038b89012603c45bc824f0442095408ec51f04022e32080c0071712458c64c80071712024c0788b79049e003459b8799171a0804136851f16f6324c36b8c910e0a1a5c1b9800900c9001e1b6809301e22de4127800d166e458c6ec825b07de2e3434585190a3e2e2c0808b7b04da02ac02f8b7104b2001c0388b870af63ae2003c055195233543588caf000e03bc0d9410181e22de40068b371bb22e3418680f116f205dc03783ef001a2cdc049824f00aa023c8b1810119521ac4657846703660b2407d8b7082030fbc0068b37012603c45bc824f011e458c0a98b71020206cc36b8c910d2e019400480fb08ce35a2080c15316e2024c0788b79049e0472078c20704e22e3404980f1171209bc5c0800d166e023c8b1913f170a0e1428c8381038e04045b881530ea103c6103826916f609c45c68093001a2cdc2dd8b8b0bce45145bb8c9d01e215fc2c086e7170e1a6c6a081b6840f081c5c4806122c633e2103c0610126458c2dd8b8b0156101c5c2872f229903c6126914681272df41f1809301e2458c28e851f171a2e141338cf683ff00c43bf40f181e2003459b805f1c0503c604980f1171a003459b825d03fe2e141fb868a83ff003418840f1a2c6314a006d14b0e3207fc5c6805d01e22e2405c916305de0fec0558b77040e44ec5c585e7049600345ba851d02e606d46308caf044a1b9c5bd876904d62e020ffc05d01e22e2405c916305de0fec0558277001a))) (q (q (ReplayFast.packedGroup 6 0x18c02f80610142190c2a18545211a203c02e881f108e0e841d18345081a11f440184230ffe12cc12e88268143005440780979082121423f8097100d027e00a857b1cde203c26a8840812f39f440c4015812e203c04b8299002a20ec7f3805d00c60c341d1840d07420d14271851900c2027c0fa819d05d61efc1818e6b0fad027e13b828d10961ea472385f2812f005416c857d1fca0b6418681eb00be017404b832716a1025e00a857d0af6212c18681e503d6146416c80a301421a1404b85e10f72422204bc06300be017404b80db020e044c5a08e7716a9025e04f809702de129c186806100be1e443c187a317762f5c5ed8bdf026e00c470e8b968f47017c2da88470b460924688813715111e0e02f805d0f062d6a3c8c09f012e05bc253806300ba04343c18b6f08d212e440f478380ba16d442385a3049234443a8c13714991a1628c830d00c6018402f805d0d0a3a0c3a88bc9178e2d345e68bc5006238742908b8f17a204f4840866d0cd11d46031805d021a2d8c234881f1cfa12e43d1468580be01745ca8b4d020e2cfa14cc575002a0b64031805f00ba0e841b0880f0fb6207c2a290ed1fc9005614c8575002a1d4473e87828533005434280a3012e018c02e83a107460a643a8835b086e12e43c1c47f102d1d46242880485330054342829900c6017416c862f0a9e19443bb86950746103461580a1012e01843a8829303ea06943c1475180c601741d0836100be43b42a287c28d0b15ec26ac4d500c60174815429980c6017441b857507420d84242880c802b0054031805d1f9a0a641d0839d0af61ff421184d5890e200a14ccf1f0ee21ccc271854d078a14dc14c44d181d23e9a14cc0a3012e018c02e83a1073a15ec21b880d17ea007623f881c802b0b641868f1f0ee21ccc271854d0c9e018c02e8501068a0054175801d04f60e7420687510b6a121c401847f0d0212e43e187911036128c2d187fa803b18bc3424015861a3c7c3b8873309c6153428083450c5e018c02e839d081a0b943a885b5210a39ac031805d073a025c00a8423003a18a466b8dcd08722e64268808b09aa168c3ea88f705321d9a268c09f126d007600a801d01da027c04b8b9909661344095813e8f5f18bc3d747c78b6a23da3d7c5b514391ea62a8854b10811e0e18387828f47018402e81f51d460f8e04483e28e4315ac1d046858a9e018c02e8df720fe1ba2257c5490aa2399c40b44558d023fb2186c05f00ba007400a84af0d0a1154076830c8d0b12bc16c86850e4212bc73e87a308fe1eba3d1c30705b11c8616c84af1896421a342c3070f5112be02f805d04b61a143158c4b013e025c031805f00ba05bc25387a301b61f1c40887df103e327425782bf104e2e6426c8189087a0e741d18669068a14342a484590e4220ea3efcc4b0d0a1f1c3edc47910211f1e34287c3013e025c70547c3890a11fc40047a380be0174186468580be0174074830c8cb303a4230862105810b6634282d918961fd216cc7a30aea1f9c16c87f10cb21fac2a784e30f8601743428061031207c43e38501068a09dc3178063073a103437447c78c5e0b643f8854f186d1f0e16c87f10a9e347a3d1c2d90fe219643f5854f0d0a028404b806300c201743d181f9031209dc14981a10fce20f4399875b1c4a17ca32cc2d90fe21a14050809700c6018402f805d0ad615045b685b303f209dc14980f10fce19643fa87c71e761f0a3e3c5510c66287216cc2d90fd6158c03080630a821a1402e81f90bee0e8a3d1c68500c201740fb47898b521fea16cc57b05b21a14030805d03ee07e4146878900c6018460e47898f12420c2a687e7034a1f6a16cc7df0f860b643e387a285b31a1402f806105b219d473447dfa1061a14030805d17c615242a681f703f21f9c14681a50fbd2f8e33c86850af6018402f8be28fbf1e243edc30b0f451a1634287f50fbe191425c87db10051f7e6ab87de9ad316d42f64d578d0a11fc3fa4d5186c22e32342c63b0cfa37cc34247db9ce612043ed46858afa0ba43428e889a9f138c2a58500889f18842278d47842e0bf26a2c04f1fad350e2d182110fda0bec30a861f0cd219bc41a4d418b26166413690d09a6709ac5da40d781ae3f02692c5b50b07160c2f64887a052223c23b88869a37009400e8c711a6e3582006c00d04812e6e62e8242892f01ac0388b9a867f125c201833e86eb0fdc1ba4d0f985a118a67fcfa320c933e621f898a99e333c42654cf78d0241da228c623089f1144227802892f725344e5830f12f533c6340867a99d7056c26f4ce389ce16d45b447738c5e1dca5aec1c7080a20d25a5c2772255290621a8600945b30bc5208a2d08ea283a0a5d06316ba052c5a54cd18b4613e410785949973084436a4c8f80da323a2c1c3c70b0532d6022836a984b0b5c3cc4c1d984a30746064929925211e42428938925324a423f892e91470c24214489f9146229c2a5889e994741ac33d4c9d8c36188487e4c998cfe424a64ac621088a111c8128d92992702242d78f10990715ec67e4c6d841e13e482e4c61863a41da629c5651c7531062b28b76986b174c6ba46d986561b62608c40507752ff66e38f2097ef06440cf802897eb11046e64bc19782040c5e74bf397ea2fcc2f38bf697eb17ac2f28bf4939f12144e74bfb9482120c5074bdd83b2) (ReplayFast.packedGroup 6 0x3d0c2198cb09bd711ec24089ec9bcf0ff42fd4957860a255a6f2c2a90c560b9462d902707ca068c0c9883b0ae213dc67f4de386a62f1a6eec301061221aa47ac30711e925c6484830312e1376e2a485a9051e18126e7c81d0c45371618f831d13f1370e31484430c4536d6314881d193936ce0e7839e93f3108421980aa8f3b1e744fc4db1863a02aa189c313062a02aa433c30910cd3676331865d0c0933d68248ebe970b209c2fd49bb81d626ea48dc4ab1235280e5b984629143228422549c5890a11fc470482d894e211c41648a1838615242e48c79063e0c742a08407170a02aa295c1670155112e295844b0aa215344e285510a9a0c1c48b83e50612228245ec353005114ae45e85491b0a18740e1838116da14bc5ce90690a56177c2648cf50156019c78a83a1017e280a4bac54d12e9366615486471b071a047a98d531437107c5e248bd889615342a888bd08fe28924bac3071389256e1b18d989237187448d845e91d7121c23f8a1a917b112c2a889751179233e77f88ea917b070c3258913119e0c1c18088bc919f256c18188ce92230c1c47c444b922212e42254a0380a207d24ddc0e300510bfe154831705c612fc82480fb05fe008c6c14911922211fc51049119b3a153c4dd830712220b948598485140536762258cf718e1363677b88e698e32f145c4c4bf083d26fe0738bc692270aa47c1831720920b8a225c44b122631c40748485140907160e2905a92eb192c150854918e2346c1728d61038620ec16d82df1712410a489c44b1226112c4df489d895615246c645dd8bbe1774055444b9b3a0a84315854f18e2346c1f28d6101ca20ec0748e37113a280c23c8a1f0c9a112c18289750f5e15c26cecd9d1b0e36746d2c307060222e26cfc0e11a1d361e6c389569b3b153c7bd82a90a92070c3fa852b1efe3e0c7a98e371b3936366c68d849b3b15c4852812317ee02ac298c0690a61363648d88089abb14ac71b81c30c96019c0348b9505b60b7c18e8d5c9b0f0c0c465452b86fe17742954b7b96f641126c2c1c31f8d35ee3618f649af3112c67a4d57868a2fd2610c0e9192a3ada60dc089095a05022ebcc9508bd17562ea85d7015530661548f4e8f23170c2ce86bd0b6e186c30b879105f10dce35e837292cb20f44b240a196a618a425580a09673170c2fd47198e32043459c4747a1ae19ea398c7310e8e40125d6c81d08bd06a6231805d088e11140d4819700512eae0ab80fe9753131c05543cb87962eac1e483c717512eae60c83cd17550f2e5d68c210796306a6aac4bf025515162a2814299db02ac4238ced17893536074902696e32dc461d4cf7863a33da69bc0e918e1347e05385e0978b129c401444f897e2f1200ac015089d343e00a8d0e8ad300542b44451802a114267fc01519fd2dce00a8b72992b005464a4ca3802a328a5fbc01517ed2f4e00a8bd297fb00545fe491b802a246a68ec0152229259600a89648c83005432046ad802a1ab2397c0150e5d154e00a8552835700540d543bd802a0ef2361c0150d8533ee00a8eae99eb00547c346df802a1b7a2b0c0150ac1160600a858099c300546f24cc1802a42a2131c01504c5030600a80c090c700544314cb1802a44d225bc015096d327600a903a904700544114c99802a3b922adc0150ab5319600a8f2298a3005486c4c37802a4382616c0151f6930ae00a90f8983b00548514be3802a36925efc01520d5163600a858c97b700548274bd7802a40c25e8c0151ff12f3600a9046889300542244bc7802a38e25e2c01519e92eee00a8fa08837005420d4b97802a3e7a5cac0151f2d2e3e00a8c6496df00546704b63802a40925adc0151f352d5600a8fa496a300547584b4d802a39225a0c0151ca51c0600a8700967f005470c493b802a37aa49bc0151a390a3e00a828e909700546c24847802a3672420c0151b1920f600a8d789077005469b4837802a3142413c0151a99207e00a8cfa833700540cd40ab802a02aa20fc015083d00a600a8028903b0054616481b84221b621b9c5c3106a084430f8d5506e60bf240cc5a916ed205e33f8647062e33047ee867a902316bc652480d824e3e0a403c4f71fd1201629a8834900700543409032900318ac6e242d185a242f229bc6090a6d1ffe00a867f167a0a3472586110c1e169c2e185b70b8a082c65886008ffb16bc04482468a071a5428185ee8feb070c5c846d99aaa1b645c147f1875237023f5c0150b3a170c33f85fb0d0a164c6a686170b6d1f9e14686848fbf00546a6800e8fb73fec808459ba1e22e4426e859a8faf08447b581c68fab188481147c38f860bcc24f47c38b420ecc33c85968f7f062406d8dae8f5f188c29ac0150a691ea62e9908a8f470054803479186e6164a3c1c3190bb619ea36cc4f721611a162ce8c988be7168c3344545a0ae05121abc3571275135600a80e51fd512be3438f30893b032407d430d9bb603ea16cc0330db1017602e82c2853303a46c9862108c1097607480a39b26188422f40a19b8a15c204fc5a30b29025e31484a31a21018e24e8db480c316d47e9405f8a9e1eba02ec62108c500760ce8d92802b005400e857d0ad6025a00ec06300ba0e8c051806300be0184050809f0c86150c2a2908d1cce15042d9805d081a007423f881b102e12bc1d085ed068a1d6c3998e548147)) (q (ReplayFast.packedGroup 6 0x30a41214185830a10b22ddc0850b7521e604c809d086619fc6ed4815973607d22e5c67f0b5215241478be30bf910b62e58815085a21e42558549085e200c2e882890bfd20b626480aa902b224c2d2858d002e2054313882c8d7313245f186b89127172c44984b910b6153440b48938b9621e62b880f30a9a217e6ee88788f3b3ccc3ce484f8c6622aa12ec62f04b920562a4884e885b1694255881506c210b430e88a11045213e0d28bd0909b1214495482da0f60cea40fc0e9192a286240cc43d1c590f3e1e7854d1ca11f7e24289908baf3bbc47445cb8a92175c21785ca8d8712ac24a45d78d8612ac22580e90bad19661828954858303a432c82c10e5f0d8c1a98bba892b19241c0844111262022162c2c50346064c24a46c38d8610bc2a485cb8b9a20b42e5837f1ec11b0e03185490ae2172448585410702040418488868a2f144c16180e50d86224a289c621054e40f2162c2bf058a03945dd449589aa2eec160444b8ae20cee19d88ad109a213a21ac86f060a253a1b4c47f12cd0d66324849484bb18c43198934833712ac074904d04ba117c223819a862312cc6aa41858a922062079cc6f0612255a031c5490896189c323831100c613ac2cf8b7f06b20da45ca86231ece2072031c31108960d84509844b030a0c4421a836109da144c0ca81a70a2e346c22583110a2606540d38517103a14ec0c2843506c2191c397861f10460b7406480f308c6018c3308f8d0e8d1cbe22583110a2606540d38517103a0d842768185086a191c31386230552217a28bc4e91c6e36d2289c44b06220d842768185086a15247e485130a2e187433384631a363f246f580c9229d12960528f8c886b0d8432385490b4a156c33f8d870fbe1cbc7e28359202a3fcc6e289f902ca0b72188c6470896189c2a4831109d6167c7608b7f21da3d9c0d38435004a0ab4311845101aa0b7418b8c63212a34fc2ec835d077510d62cf84eb0c4e29b2188c44b0f462da42258a03086a207c0d08d1b0c8e06145018681097e12cc225843516d21d1c0df8311103e069c4b8809b03421524252808b1a2d0c46824831105c5207e501881f0896280c21a868116d2191c33d874704da099c6cc8d410b5a090a6a0ca03089610d46a0481f863a12fc2a48bc5213a207c16749718c4e37e44b880cc9a832da442f44358d0212fc2a48d87097a10d40554d1b862e217e19d885e96d3112c7c485490c8e070c27481850c4e280c25f830d1f2a19e487a4a03830a193c1c24897809201340a247df8cfe15242fd87df0bf9204e2e785fa874b05941714185889637945018813030a06940d0885e830b112c3d1844b16d215241d2831d063e0c5c44b85ad030a090c1458ba8912f204c6f28a0310bd0e964098de508962da450184b9074a0d541b28b950c8e35046d982e31b56197c0dd81d903a6225c42fcd1b10bd218e23682e29027112c40983171b4a204c18b831f063a152426380ab00d20b3c145833a9027112c25c881306ca0d545ca86471a820b744314d418c4e03d4411846d1e25218e2258a031bca2da425c881306ca0d544318b950c8e0b8c0ec81d3037636cc32f8d41112f225c1214d4193c23502409c44b1426379450188131c0538161e7854f17f90e96701831f063a152487284c7015601a41678e1f07490b3e0fd82cf03e9380e5b486470a92380c07a858d0cbe16ac3a3846f12b20e6a701cb690c8e15246f581a705ba187c5ca912506f23f846fac4c11f6137ae28985170c3e197c6d94de5889619fc26484c71b0e02ac59bc291166d280e501844a9b67191c17181bf0e8d10d632084351b7936960d0833a9b0f0c742e890589a833dfc19d4d1b8a9e217229dc361094614ea276c1a509d914ee2a4853b1a36117269bcdcd0a76346e222844713b5284e2d68a1297fb121424389fe96d31934313854909d6167c7608b7f10d243b47b38a6d93b63304670833505523502501c5491e71276e0d38195005112961ae8423094a2dfc4ed839a819f033c829453b8a26145c30e90ee89db1524289853b09da13bc4dd49a78b5a2ff24b8c61f0c2e208c06482e292b3026c0548436919b36cc289442d802e0da4216854906b2189c287861d0c2e280a450c0e108c1225e2a481f503f60b3c5ed8c5c90d3189c2758ea08f4706946b0421b8436098476245118a922d34411850e820304044cd8477131910b62a485170a220da4411441d885a1074055444b8a92112c45087a3097a21a421784bf0c8217fc5f1806914d90bfe3238f7f13c20bfa435c4e716d121a625c87a290b711fc24289ea902f121423f89ec8f47216c3d189b3060e241c18483e5112d1e8e450885b0896153443588170f4625c242dc44b0cfe228442d8d37014221a445ccda51b0d21a62a6867f16a63804466830312b1216e2258deb1c06216c40b8da50f47191c2a4862b05ca0a8468d8d610f46269c0c98ce11ad63f2a42dcdeb0896131c32384c90c82380c18383090602216c1f28de510d1216e33f885b1bea22e2701cdeb090a263a6f5c8a10a9a21ac6f54817862e306440b4e01860e2172435c54d0896228470084c70992191c1848301060e380c1f28de510d5380e33f88bb10ba3d0c4fc8dda9c03112c26388a10a9a191c26486411c0223341f28de510f321e418289589c0319fc185830310f225646fac5a91bb6) (ReplayFast.packedGroup 6 0xa6e49e8933092a359c7e6893e81fb248c25c892480c3018407e847f090a0a6c70880fd00c20c2425c90ac8537121c24280fd0c9e26ca07ec06108fe121c07e829b0782128c893806108fe121c07e829b07820c1c6108fac87833f6c1b08ec8853703f4243847f00c20a6c251912710e20c2c40f88c4853712ac50140fd903e0f0425c83c108fe0a6c32782eb09f603f21e0c06108950a6e243847f00c2061414d881f0c6619443b88733119a27ac5fa4347861621c214dc99b1b36403214cc3490fe101861a38633053611fc24283c10972129c0c286510eee1a543b887490e66207c3158ea9053201821e0c935103e121c24281850ca21ddc34a87710e9239442728f5d18720d140c485410532273c4fd8d25137627fa1a3c64f0536207c2148485090e267214dc8cb05360a7c18384b913890a7e2438485053b0c1c472429b919612ac14d829d06c236a46e680e70c3a31940cc8220853b449c502429b895611fc0c288cb0c9e0bac51284fb097203f63198185060e03f4479829b13e503f631981850ca21dc439280fd060e23cc46a87ad0f6213944f98f5d1872182c14f829d068a00f41a38dcd19ae004c22288ef0d7e0f041d48c331be22f82512c4870c6619443b88733140a110422e8345060e39544834a05860e3eaa501d1271335232e24384850c9e232c4d9c429133b12e44c648cb890e11fc2e58633030a26cc4ce8297119623146ab8f5c933b27cc25c899c93e719443b884e51eba1d9c1a289f2936726cc4cd8f691d9127ce21c8dcc9047039c070882293e330ec5e6811e93db2dc41f149eb868a395434149cd92fa0ea44c549bb833a0a345d785a90f1215ec124813d0b1e36bc5da82c28f1319fc3c449998cfe3a12289c61b0a260de45dd496789922ea2396c575034a1cb2454c307115124d60d28575110b16b449a406193e227b427380610ee6017c44281fd04ee06746659123139a16b46928e5513d5258603f80aa92af27e43024935988e0d945e848cf9426112a466c8710616231245ec67f16a50c5618a8c18911715ac6c2445b8d0e2902067c45b019d14562bd8514911312846d64865817a2e6242ec0251ba5125e036849690630bc46994817888a20c2353c24f13e506de3538594810302040db47df805a3872049c04501251a4e01986d08c93205c86d4589815e1a4a2afc3ef1a9115063fe858919b910d621a830910c90a861508d608a2f157c7e44299853219240ce83e50ad60e0428b42998532207c4f342998a82193c0ce8299070915062a0864f184210a4180848508fe2582356c47f1341150615186431b05020e2d780831cb10d0e1a186190a8514ee66784ed809e0daa216c847027d0e0e321838288030d8c1a98e4f0c561cbc5cb845b16a1035e06b8dcc870733ec6e742df89e63fa2150c2a10c960b940e182df0c5603d480f8b6286b30e0c289425989be0e1210ec31b03570c64055418799f2262206bc36306a626ec40e8eb6819b199c31180cd01ad061621681850356061c43d8a1306c2121446741878a9e06ac2168627030a018c2a4864f05d6087429d84a7030e07dc2d68d1083ef38047b6885c830f38fc07884010676061c158904101da0d541bd899914062f5a0c3c0f11c7e13a40c38fc913be0964090812706f6280c1a186190a86070420f88cc830f03c4274835504b2061c23581231699061e0de81f303ee061c1308069052509667cc89da843b06ac2168185089603c450983611c0906ae21681850a9213b44ab821d035e06ac242888a843b10b42a4895709da153c0d781ab043a1f7c1848485111108762a4842d12ae069416180df035e1ab45a68823035613b41ac81bd030e087412c8570843b30fc10e8e7f0a8110b60c2842d117a281423f891112cd22f645e8c21030a10b425c892a885b28142a8893508fe10b2502c4b91179145e7c28516926b22f425c8551117a308442d490b837a24d245ec185117a2814243890a940b061445e8bfd030a018c3618a04917b22f42a884871e9122f60c288bd103e2ff2510c193178d22f62a88a21033a394414cc01d0532393c1528363117928862b880f2940b23ac2a8882a940713a47ef83bf119a10142a049a389461252415c48710550d664ab81a505861004274862706b206f46bd49718c86425a12cc5490d5a0d543138b510966114a0d5cdc704b22d340d5496788fe268a4abc61f054a0a9c5a68fe289db0d8427640fd81fa42fc2238eb6928f28842a68a24926b08340c34401834e1002495c47f090a27c2426c4871099242e51b854d147523e603189450a9a251a473c48108ee23c2455c47f11f1224e50284771441172e1b08a12885b23cc183899c830b10b42e581850b7712ac07481a906c60d4c0ce8b96830b10b414681850b9616a4031864f0a9216ec4558892915b13fc51445d78bae2f1a455c191103a28640708bf70baf0d4c63245cb885a15242e585a9051a175a2e5c421086610bc2e5842d0b521524146819d175e0924455867f0b1e1fec5da903e915721e418d893a91430e0462848799d7e365409090a50155172e21680630c9e152445088790b95228614685a901e2068444945cb885a152414685a90b96175e33f86048b9715242168515030a172c2eb854d120e120447345cb8a9210b428a84210b96040618381008b9713242e54893a1d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c7a9816d01ae0c6425e80aa81af0a8c7a984a71b2a085425e8cec8117129c01f8daf03463f040918b48807f129c02e803f032606940d181e31f82022c01280d706d6348a01fc4a700ba0b0c1538d550a8a3f047ec803f0036348a09ec1c90f321afa095cc430bf501761bb82e901d607940f5805d02561e2409e89d70262130425c82bb003a152449a8bfb13a20bf44fe8a0d134216d45ea8301130e265c14c89b093af017415d812b05d200740f281eb0f1204f449a80eb06ee12e472189d183fa15245fd87fb134228347d785b50e923c3c3ad8d6913d60d2424189d68f131e242d49078827b274402e82e902560aec00e83770a9203ac315842b141204dc098813d070a1a04894823d05fa12cc50bc4291406192412c84e3081a27fc2da8ee70602285c50dc47912c52826174812b00ba0aec00e838500ba079409581eb0492199c72181fd05d2274415d801d06ee152407589f313df27bc21584290c9227fc2da830114123c3a4f9cf530412107c40149ef940e277623c8a2293a324d409547fb940e120c51c460b8d022e2412c4553897e0c82095c57b01d60ddc174812b0ae2140a095c3770c5644a42ba85b080bb0ddc0f28daf00ba19fc2a98baf0c160b0a02ec1e51b5e0ddc0f5854905ca0ba4075855305860a94153805d0e5e274426084c90ff604ac09f86670cc2150489149d181d60ba42a4837703ca36bc2a9805d070a1cbe34084a7097212cc508842b0852028c39789d108f22752397c9ff060225bc80889628147281c4ee8a33148a290c7ad8ce280bb079416182a51b5e07ac05191230e5e1504330805c8ff7186c82b84c91ade05bc330809b0b2f0c843a3455383ca0ed66d784f086ef07bc0f581e50c56165c2d189f306ee083c894807f010a154c15d813d01be13543c487fb0a6a0ed421b866b1ad627ba2a9c2e903d607942cb82c313e6082c1bb807f0b46187c0428553076a02ac153862b22522d2426483849413257c1a489628b2f076c0f2862b09e20a8c6d785b901be14d443684d5100e165c17482a303ca364c6c183848b2f0ba40f284f11b5e0a8c6c981db0b72037c29a886d09aa18ac40383851ea6165c33b82f68b2f085450d44f185d20afe075850280fb16542cb84f70775011e02381d306ed011e2e98cd109e2190c315807d0576011c228407d8ba6305c2a9807d098a2e02075ca0901d60f940ce8a3b057e39040728512947703ac1f28061033a18ac5048a3b0576039406f88070a6a1354789820f1cc2074c4f94a3b941203ac51d8a6d898e13245e94a3b81d60674161861f07ca01842d1824913e601fc042820b0aa60ed44164a0981d60f9431580610b4644a43278a0907090ed61da8ed0941316ec07547a396862ef45af8105179103ae07587a301d606944a2cda300c1250e6678e968e0710741ef44d1872e1172079c56b0fe903ae07580f30582279a1e0c6430ba613c42688d1281d7193c50480eb0781134627885d30c860f4c2ca87031f1d10064a2854f128503ae07982c081c7110431582bb01c603ac53640f394760b9403084d101e6170420040f39476134459d864f141203ca42fc04b011503ce1a280f31bee217a5a4c4d101d20d4c3978b6305852cee6108a3a94db14d47894a418af63ff251ec57b095d28ee4f3864f078228244f3c4b913cd28de07280df0a6a0af4151862b0c86174c49e8d6b1dda076c29e4a298b423292512c4f70c86174c6b58eed03a214f2504ca091b5e27ec505871c9443048c7d449fb8346064c4fd4a0981d22824505c309147d2826074871c802b363c09380150c4517060f281cd172115962b285c109e23c62502c6410bfd280e1808976940313446c9835306c628824ffc9c9060225e24fec97706022702485c4f5121527ee6f184d08147199c051493d927a1352450c56b114124f6278893c925724ac21549f38b46448a49ec1bd10d9040e49e81031691140e2818bca92bb35ac62c8ff08117151404580990255140e182830912b913ce2a58502868713cc1a149ef999e0e724f5ca01141e103c4e848f391e607ea4e7ca09141d228e4518020937b108c2d08c4c81af207406b43598c360d624ddc0a501320a4a4dbca2b1a420be24d9c37b0ad62cea4d1c3b11ab126865058483147926761a48a0e927f3434239493d9782043c0848bb892673b8c6bc8028924b15c410b8d948207040c5ac48f38a5207c2473c3ed07920eb2470c137048123360868bd89197232c28e851f183d232e603851b181d21d61688cf490cf14d42ca483182e61a9c883465b817a10da2bec57d0cb5207e2ba83611a6d1cee39d86508f5b26041a4898c8e3b121c242898c8d7f09c433d46098e661c74280860908b10d062508127068119662d48c408a6f14dc853460b854a150221ac0f113210f0621a848107820c0443345418c36336c418867a8877239c470847b11c9061e21d8186832f065c2a9449589ca1404709868e8783196443a429b8b5a163207ec4a304aa372463b835b0846111462b406180c2121414d80fd090e12e44fe429b81fa121c030881f11ee0c1c255844108ba0d1403089b71346449c4e18df7137903f6242847f00c226844f7881f174d018607e80610c9e24a425c884c81fb018423f848701fa12ac40f829b224e22a214dc81f0956018423f848701fa0a6c25c847f1151) (q (ReplayFast.packedGroup 6 0xdb40068da3089506a60d4856887cb0034225436d894e1a045088da3057e2514006868106da0cea1f0c4a71082200a1e0c2d303f50ede5e98814876b10a418389c486db191c1548369862e003c32a874686b3187441184608687197c2c643118956005c073854485d30d941aa8bda85cb003419d42df8aea41ca162c4ab0442208c74742c386c2145a15fc5a50c4e210a15dc4c517c5080e25e8c350966080a153c5c321290a960b080aa854701fc39c41b7841e06da150c5290e6d08065b783a283bf191c052831f0e8d06be00a8bbe835302647ce41a58e6238ca0d1c98713920ea44d8412589420494100419d8bb61764055419781d206a41b18353032e00a20cdc5b507523b9a0c9c48706d10396446889108ea226a06fc41f09bd033678d8a06807f127c30e866d0d69007600e89390c6a252200ec6370c72289a00ac48708fe223a006c00d054600fc315801505be00740ce890b09aa36ba00ec62b007e0034151801505be00746d7893d0345007600682c5054600fc5b185c11f31005601f8643001a0a8c315801d0dbe0394066801508a2064c4858e5e819b18ac006803f0c860a8c00e86df0c46037c074894308a635ac0668dd10ad63b0c1d040cd83360034066857083370034151803f0c5628dc5128c5a819b18ac00682a3007e190c30180271ea6113c34091291aa6066c0d28a250199066e00682a3007e190c3408d530c5644a42278f5318b6145c51b80cd88d616c4098841b07c1007601f8643001a0a8c31590271b5e064c0ce85c103ca07344ef812316c633846b586030685003601f80cd001a0074150803e801b003401f801d057e37441ac82c4801b00fc00e862b001a0aec16f80df01ca13540de88a081d712b4649400d807e007415f819d0586187c2b583811e322db426384c90bbe074c4b0800c81af151442f8fd8803b00fc00e80cd85d2124a00ec01d01d60afc0ce8ecd08520c0450d896a808f174c60b84550416154a00ec01d008e400c1c2404781d6007431591290b5e140a00ec047003a0a9c0ef401d808e0afc00e8384808f00fc25e84a7019a011c15382bb09660c442a2842d010a177c4d98bba808f033400e842901d600fc172862b0d02129c0668a11033a011c00e82c30c8614ec2598681094e28444fe84bd077e2ecc4ff830112d6258c4b7895f123e0ea41a48be4819b00fc17280d70c5644a425383c10b62069428b80cd054e0aec1888fd8819b00fc17280d70c5644a41e085b10336069428b84e90c8606bc06684b31285011e01f86430b46174c60b82a51aea15ac85c83b70772011a152c56b0b35035e63c84bf064210bc2e6403fa00200fa041c6411cb500fe01f82a5010600fc15280d703460a8c256862b0b4228a4403876b06da2d8c41d8a2086db36bc2dc80df09aa249410b866f10cd0a9606b82a3007e12b47a982a5033a149c04483e30ffa395c5e9820d083227c2152c0d7054a03ac1b6803f003e40721bbc0890d210db606b862b007e28a41c282a314010a96396803e81af035c01f82bf0107067404183e3050a259a06bc0d7007e18ac15f85af194a0e1206bc0eb007e03a464a8533102e2e5c0ce85028147180c1f3408b8522116a01fd001007e022c1518dd1058a18ac05188070345028e04582a3007e37446a688a28117400401f83771c8203946e882a5033a3b3406b83e506da03ac49a808b0a26028a045c4a70d0212e42598541085612fc25e808b17a6238450b436d807e0ddc1f28dd11c820394289836c81af37442bd80d686db0ed41b680eb2002028e753830101450ed631591290b460dde07590010a050db601f82c0847f1d9444d40e38976107a06cc26f0d71028e4b5897308ea258a02ec99d13c900fe172805d007e03640ce80a3054636bc25c80e313ea14c42638967063221e2071c20d05fa0bdc098831904820a2c4b340a381d60ba406c803f097216ec051830117a90366278803f034618ac07582e505d200fc27882a301b20af407184b9100e26dc07280df09aa14d410b886d05fa074c0ec813114161c6443e40d989e200fc06c81a3897215c206cc23f09e236bc0f181a3034a0a8c01f805d0c56201c5b1836b024603641d0423f89e227ec6d740a3932e120c4dc403f814600fc17480e90709028e051803f01d20aec174823f094e27cc17e82f7025a0c64305423f807e03a417488a2814700fc07482e9070a12cc07582e909e200fc07482bd00ba22142148a0305d200fc07482e501d60af402e84f1110a18ac75591290b4624a432486370856129c34082bb0a96138c50b89ef13fe08fc0fe85b51c8609dc0f485ef0eb61d74399873d1a9e148c1a2836d074100fe174803f033a0b0c15380a303bf2d241c240d7851a16a45d786850b1e2ed2051c03f033a36bc02e888505d203ac3158eab225212cc2d18c210e5e022e21586490a96028a01fc03f011613c41518ff6811712cc01fc2e9007e0ed44fd8384807f017434084a7007e0a8c6d7819303be022c400842f043617fc33c82f681170ba401f8daf034a022c25381a31f82048c0ef81e3032621d4151862b2252017407585b101ae35c48738673073e0ddc4ae4673807e129c6d781a31f82048c3159129034a16c407582e900ba022c06b8d7121ce077c0f1819310ea0a8c67083778ce6040c21587a317e617ac5db8b4681af) (ReplayFast.packedGroup 6 0x5265b5802d00d63352095cc03022a2dac022811516d602dc600825102362e7c0358467012a0264088810b17862f642378c89180e2e5402d83290589046e05680af0e722daa04ac09516d6046c5cf80af0e71046e04a8b6b0172302c04c811b180a233408984111786301c237849c823704ac04e809b02362fc459f809516d6026457088cd02262f0c24e80c908e211b46678b730ea504ae05c8c0b078a0f241e68c09180a0ccc86190cf012a2dac57088cd02262f0c027812b019214d2095c099009e0324095411b812a04545b54095815a2e7c05c8c0b023630141e68095180e02d45f884cf016e300469e86ab0e36105c2f583911819046e04a838b180d02560568b9f00d602d45f880b7180202e46058ae10eba3014022836f078a0f246048333067e430c867849909122fac0a480950236030c06387af17b211c48a7409587de016c26786c50d821aec38d80950d8e44cc13c816886df02e460583ef016a2fc40568b9f0132157c38b8715194e1a8c61e8bc30eca00241b7846708d212745ec4765815a01dc5cf475d816a2fc40568b9f0172302c1e680390abe37b438a475398022fe43a98cc71b2116961f885a48ea72dac6958bf88e7b0e2c5b540b981722dac05e8739822a2fc222fc45f12751cde54d86688e63189433e8b448e5f0ef441e811e863b049c6a141df83420b0a06ac1df0c8e02ac31181bf063a035474a44398872126c4fb472d927615a467842e1972a0b82187c0611392252c18789788e3b271c38e401f841a085c00f435f8b5e2dbc1af89f08e3b003448c4719860e003447b4499893242c2380c3fd0a5517062e089148dbf0d141d045c78c9e018c17545a58bca104a2c0cf55122915b63e984dd1dd511260308f810ee5087e25e84bf19ee02aa10dc4a30c521a0466f84fa836f21344978483128104ae07d844901f1049602d807107e632a206bc24f1d1501362a4859d16ed01262558db914323e9c22380d6808705ec02185a7084a06dc0d889690ada13ac10d40438af604940d8804300a242d436f812503620134024821f1112006c095442188421602095c67f02561faa119c00d1f75087e1198685043d049631385a5108615b40bd86df16fe1c0409290a505d2059c4fc4359821604345b241258e02439c0bd856d0dbe2dfc5a685a506b2171c8048661188a049443290548e031b7c2b685a504151b7e2b8821e825716742c8812a8b8f05ec10c8233043e171c2ce85fc836305ec00681b087f316743f58685041602fc1fc86df0e022e0c30b88270b6d1c0626287008dbf1fac2ce820b07f21a1405f85c3188601f401382610e02086418d879089e716d4279417f88da11c40bf445f81360264190425b805e35fa0ddc0c904b5019e3148067175a06ec22f85cd8c321732359c40b0d65143e011801703610d661b083590a1d1afe42582488d6f1874769881c855b1934156464b8c963b8445f46b58c4a19f459e46738946037a2fdcb8d1b4621a41aa89da8b0316742c085fa8cab1884155895b0bad192e180830311a118de27b81230a6a2fdc0428690855b0ab4833460b8af6255a2ffc5d90bad150615585408bb3039c51745cd8c3a18845bd4367887e35921abc357178e0d9c07384648b8324742a58918860b17044308305117d1706185875286d30aa42d883688b77272c183891c8b73243c70d88ec8b630aa418b8da08a830644636453b809a06c226dc47f1189124e4338599080a0302229c0530bad0c460428310883b185442143b38cfe124c2db81670839014e042819f00ce0d8c0738052841719fc59c41b7895a021c76a4015802a01842d083b3036e0ecc00a80610846003461d811f075e114c0b5820a88a702242568dd70a7605021d9c0610b420ecc04b80148767003400a84b908a50d7e256808706bd06de31483570a82136c61d811f1ede0ecc5e3819109f206da2a0c3571bae15040708bc717ee083c3fe420b908e2f4c1058e4a8b3706c40bd8d348b1f048c17e43b1876200a200ac00d002a018414f8357095a0d6c63b82550b06039c3fe820f10390a7e14f871c8b0706440cf8d9f17ed154e663877a802b149c6a580148a6714cc33785028a5314a428bc4811e0a3c1c28b45299dbe3b6c28b403f8b4212b401f8f2f0a5100fe093803e8a8b109c639454181ce402a29dc0cb20a514de78690531e2114ce7568de9042e00a2294c3b32045149e3278a3f0616121424388e48a47032442945038a062f6a28bc8b7090222c2289c5c31481140e10b8c2c89e3170c7fe44d58766071c3eb861d0f8512be2ce85c3095d132e33f8492893f1a0425f819d001e12f46d844938b3a388222cc34908b1011e3d4804688d716746294015802a11861858faa8803018c200445b8ee21ddc3a486950b05114e63a830b1389114627b89a286af11141ab42ff89720bfa216c4a708590e0e3148382889f00346974081895a0202215c6471225106e44e86c281270d4c04943e7897e2e3a1ddc14709950ede0e38b5d07750db639983490a6d0b1635b836e85870b1407882c505862514162864b1e4a13a432785170aba3b5c32f86670386222c4b88543070e0e2c0fa8c4904b10b161f3836d06c20b121b6c3e71426106c1f385ad06da25143278da30aea1634839838520d2131c1c584c9076d106e1f385ad128a3e0c091858c87cf))) (q (q (ReplayFast.packedGroup 6 0x18ec0bd8577121903ee3ab890f0c5e07cc06886510ee21ccc07d88d90eda077c48340fb921e18bc32887710e6605ec48687570b5228542568089120e0a3412484e3002a062407d41f382f6243445e875681f7361c32385051c660d1447b85c30b6e0ecc07d831f075e0a3a0bdcdfb121e05ec48381df0ead05ee3ab8f091bf6243c6fb8f1f197e0d143b8877703121ccc0bd88d90eda03447648faa82f716bc1bb84f311ed05a633e863b06d104ae46c812b0b6a242446c81690c8e05ec78441698b6a24242d9816901a2130480888fc82d30e043148547088217fa095c169095639ec314890f025618b4318862f11e22424220891b0caa188a095c4e50afe194422d812a82d30344184834910b205a478441e18b5215244098dda838f003445b830712a9069606a80dd034906b643080dd111906960319110833b01847dd4155920a055447d41998f8e24720cac00d1de505560aa88de82f7070c48941698b623dfc7c888f682ab309c47b400f8d020c5c25c82a91b6612f400790d72092026c13683131ec50546334861505ed05263ea82fc803f007c09dc20906bd04a627581c7033206b409483b9005104e609c8487121904e625c88aa825723dc0c28f5c823b16cc0d2411b8b3e080c5bf40fb9b0e41642d3831f0e0503e6317873b0a49035688f85c081a7021412240d1931a003414e40cf93f20a3c6de40b989420c72056c09b04ce339204cc2f3193d02563b491510dc5024e24483c280cf0674402405787de0f340a44045887616e2020c40b015500d606480410131005e26084dc800b001460580b910ca2fc2002c00501722fc409b8bc301a2001405c8bf1026e2f0c00b810717b1005e05c8bf11a1612e400280b917e2342c2be8157027604dc04a8ae101fe03ec033802501a6005c0f6856b0af6300449585e9181e228c26c8679081617cc08e80d4802f001405c8bf1027604dc0338017081a2b841cd84d9027619a42c483dd1969005e00280b917e2005c09b8bc3020e2f640ab8d0b097203fc07d80251aba357a00bc00501722fc406881371785001605c8bf102b6005c5ec8093000a30145cf840d01722fc44668b6b072e30341c58045006a300a022cc0708d2015c035815317be303c4659165194e0dd201ac265178a24c200bc01701722fc40ab9049108a025468c401781722fc40ab8005180a01146448bc3002e044c39e4017973e02e45f88157008a32245e18035012604ac2338c0700b6005c6c08c08802f02e45f8815719122f0c01a8a2b17d603e40618025002e008c04a80cf180605446468bff04c22d5405640cf84ca0ef2022c467012600146028b9f01722fc432682ad019e2f0c01a811b181a018c02289371baa195c1be8c0702723e146c0871d18121014465404582362e7c0028c050126033c5e18035055a119c05c8bf102ae27a4155813906620b8402280d08273303404a8c071b0230245e6804516d637fc4658267080a341208dc005180a033c5e1839701a3044c5b540cf800a301402782ad0126103405c8bf1019e009c19a833716ea175c82940cf809e0b841328bc51ba9024e6008005180a033c1cb81f301a22f6405c8bf1000a30140838bc30716301c23483ef00b60e5c60685eb001a2e7c570812d17d6053c1778bff02f6024c786811b196a0f143898148823704e4286850921da19a402184d917fa312c5fd40d1800a30140678095072e30340f980b917e201140068ae102ae046c0aa850d0a120654876851101a205a40b7417f97fa2fea0b4c35d094e3f020aacb9f15c202e45f88005180a0034067839703e6303408d8bc3006a055c1c58c0707de30042f58149078a055407d80230126341a0aacb9f000a301460080cf072e30342f5838b180e0fbc5e1803502920f140f984671b0230241998e91225d052666180768237011442280c901da05fc04940cf800a30140068b9f01722fc45708b6b03e207e4016806500a2142c34c86a3119a044c5e188451a1a033c326908f089d00165cf800516d635dc08d8698800b2e7c00283910822301a002cb9f079a00e4606800503c22fe427f8149181e17942d287170df61d041a784850ab1052605c8bf117be0012095c3f117be303a002cc0d173e0f341a28c010bd600145f581490256104a0a4c40d07e20fbc1f68c0f180e302419c84990dee12b42c583e8800b17ac1e680b917e202540958155195a104c6048c0f07d6030460183bd04da00145ff412b8e2a046e3518d3c817302e408d81111785046e08a8b6b012a2b8402080c9001a4334255811b18fa453c73d846d1d9213441a98c0d00c6106c170871d106e232a08dc4ab0716117476485cd1fdd02b6035821904ae088c607807504be1b3a04cc00d01d9025608d8bf1015a025430f861b01322b84085830d17b1046e05680950c3e186c04c8ae1016a2dac18688cc815b04ac05a8bf1015a301c23780b982162f62056c11b180a02b45cf80390172302c1e6846717261bfc35187648257119c08d8c050172302c5b5812b05b2301a095c46f1199046e05c8c0b02360fbc603846f071623345b5411b823602540958b6b022a23340898bf105aa34345e1412b812a186c310812b071611ca095c0950c36188416a80d308de40f208dc09d0136300c08d8b9f02562fc405a8b3f16d63004128814902a22fac089812d1785) (ReplayFast.packedGroup 6 0x8f46b690a106210d3e3f6821105620bec18d8066862301b4038806f1f622fb45f3823517de0c9c3ec87e30fba1f6c3f742d9860e1eda160c00d0f4904d633e81350c4a0b0433442c5801a0f446e542c1801a0f42103c00d0f81071e1e88e6c805318742238443088a0c341db8311005101f623f807c832f0c0c462407d832e01f4243899a832f01f432782d9032e071c13c82c11151071e16c864f04f20b0423d82c4832f0d3c0cb800d0ead065e10381c702460d3c16c81970589081e1a7806105b2071c1ae8357095600541038fc086af08441ac434f85b2071c030836106ae0b640e3807d002a0d3c091847b10fe065c18388d486af11ec1ab436186b2085c2eb835d8956039c2ec86211f510d6617e83590c4217621acc2fd055e175a1abc07d069e0d5c006885486af18cc16c81c7095618a403e801500c2193c2d18211017209e418682c106ae266448843578aa2103c374827701a6175a0e3c2d900fa193c0e3830104f20b0418388b2838f0c0423d81c685b301f40068307002a007c29382d908f6235216cc30700c200542408edd01721ea440d835c84bb0d24240801f04ba071a0fbc00d1db901f600a8061001a339c0fb829b00fa007c16c83070f590b666fb89b480fb018400a835703ee01f414d8ce7001a0d641ae830300c2005403e83610902018427e864f125a265416c894f1322103c65f8b4b0dd10d860068061002a01f4183835d80c2193c4278203122e103c24086e911d2230c13b8cbf03120c043dc88b086b3018400a835703ee01f414d864f09fa339c00689d906b22304469884f0406237432884e3197e1dc43bb81890d2a0c0445784c104221ee446b8277087a17bc3b385b3052a027c31b82fc86b307dc14d8015060e12044be407d8b86131c26086bd099201f440d845e83ef01846738359001a07da1acc015069e220444c8df7068a0d2476480d086af018400685a30eae00340308ce70b4607de0fb8df709020d147648fb686ab12b42d089d307d2021c1d8434f890e00347b8434395322a442f48a9c867f0f4c165429b83061b0c14d4339999a092214dc4b9117a0ce40068ec906c60d4c1b083451a96060c2208a1901c200a419f83070602007c14d891500c21304186429b84060d0c38e88df081e1304166829b03310d0e0308df7061a02e445d433f83063b241b0800d06720d8c1a983451a962f1c260829b00c2272438e85bb130e27044d885b50a961fc219cc67d1be50c760069108861b009c14dc5a309f2083c14d42ef80522d6c87941839cf6193422086291d22366c07085d91d920d4c01484b903063dfc17784870c950bbe782801e85d32cfc0a0429b8b2a30442cc42139d22349c27c84f7137d07161c5844c82570d6417740f581ea04ac1fa800d119d04ae09580f5001a13ac467412b81ea04ac1bc8fe10bf63df42d58df48257189c09540f585d20a6c0e2836506aa2e543238b4d01ea0b8c0df8966838b0714323862706ca0d545ca84ef0c460a6c2fd905f18ba218a0e2c1c505360c342fd8f7f0046191c10983430e8d0ba60e2857305360c342fd800d0c8e189c04d87470cbe15d42c68f671d42142416182e8838b0d941aa8b950c4e0e042ae84e9038a24ca186c67f166e1ae214dc36506aa2e543138317061a3a8467f905f053617ec63f430d862e00342b985090586192a174c2e90c950bfe54986688083056c02042ef96b204545e742b5868a21da0d7c9371945064e0c982ef035e0ad400680610d060cdc45c42b5812e1a04251800d058628442868dcd0c321884030833b1aa60bfa0d7c00d0c9e20ac7d582c3061606840d741938326003447b83070d59064e006830d00c20bbc0c98307060211fc19b88b2832706141778193061a0ad4318800d00c22314181833712a10ad600684a309ca194461c87710ede1ccc24a82b509b50c360c9830d0bc613f417784fb201d064e327831d001a3eac03082ef03260cde2158f7f0302114a186c2ef061a23ac45e830d066b193c18ec1af001a11820d4c6471f060c5c7bf8161035219ea186c4e50c9e0bbc0c284a3061a181c3288c390ee21dbc3998495056a0034101430d80c212fc6c383e085df003432783b483270c0c0c942e1801a007a06ec0dd05c10bae77e80d485c3003406a8efd0e3a152c00685ba81bb003406a80dd05b2036c255880905c211fc4a3854f143d0b8600680d50aa225d2077c0ef0aa20b8447c40ef85d610040778a1e85d715342a7840105c303bc4a342d9939e441488842d58aa21c72168ccfb0d650b16183801e8293049c0a442ad849a05d466242ab824611443b585350b4230b43378594853b38341684279801a0baa130c4c70992361c055425f80c6194212ec7330c121efc2834257894e284210cc4ab06ad065e2558196838b13d40e2420b8b3a082a00ec25d0039080e09c891c80af39443fd40398072015a0f9c4e3069232120bdc0310efe035a095cea113b503ee2738e2e803f007c33e80fb1a2a242200fc0fb121205ec47b81f3121a007c4648757121e0614030812b040505ee3ab80fb12121ea4784401f9e1208640bd89070eae3dfc7c182a91ea6048c00f42198432005448742198d6a1d5a101c0f1120d07ce3ab80fb0cb224220bdc0fb121203c43ab40fb81f615243ab817b121e153c0c287e7121905ee7fd80fb81f6)) (q (ReplayFast.packedGroup 6 0x43520c1c621052a39142314095812a064c12f863103060c2c181830710e216c44a8418384be02540c98631001a23147d683010b6222ca04ac183001a12e414f400380060252159c00319150a960018cd4851f000c5bc428780061a22130c0030d5d08b60018ca88027000c009420780061d7a0d4c00318f5027e2d184a7096644a46d381390c22027c0cac4bd0e59046e0068fb680bf017c08d808380be020c7a88194826b19fc13084c90522182a099c2bf07c903d633f85d1050e17f2041c083001a3c0c7804083810603d40d58014810703d400688950cfe144c030831720b2173c18a808281eb03d4099411b801a046a099c00d1e9903d600680f5026604d408d8f7f04120aa418b867f0b5241642e78f53051e182a09ac07d00c2206c5184133801a04cc2d8831081eb189c2d68135225203d209ac00d0267018440d811a81eb003407a81a90cfe046e4d7890280bf046c09981df023604cc02f81351e061a0425382070c520a6c2f9833700c1081e25c83508273026c04e8b8e826b017c4d4805f00fa04d409c82070b6208b2103c207045b0c1c4a9420780fa3dfc1548f83041a048c18389ad090211244c589ab00a60e0a0d5cf7f04120834094cf83055204a209ccf4700bd04d6181805e826737ec0ca41299ea6048c1af411b82360c2c02f411b90e6017e0068dfb120a046c463805f04ee09ec42b81df11fe04a403e80610d0212e42d181348253046c094800d03be23fc463813312023c7c6fb87710eee1d2434a8139035623da09cc773207207f466588d6826704a4006856b038614c410f8487003d04a600681df11fe062465f89010ad6011c71b87f517ee064c445838120d1011e03e804700c1046e00681850aa2153c08d88ff120238fc321856c80bf37ec006890500be121c099405f801a231c6fd8905143a16cc094806111ee191c02f8901038614bc1808913116904a60068dfb120a1ba4463812910ae168c09c88d7002a06ae2d88f0a82730034207801f0d0212e409acd6d11de11dc4714129801a3d5a08dc00d030a153c2e9890081e703cc116823115dd03ce56482291595026662a8a92812f055c61b408d858e09e2038c6db057a34e2037c17f079e015c2a5871c80db01b460a85eb184501b62f285e7182501ae6fd8278809b0ff4152403f90b6288a005c4ed0795000e001800b0ee200fc12f862f0f2e03cc16c403f80161dc416c8003011a013401f86330ca215242a78797064e01ac3d490f10702354471f811b110d01ae193804d000600fc00587710c6619442a787970aa2023416c87a90f290136026803f8132003401f404d8006002c3b886330ca2152416c804d09e21a14257828d07f10136001800b0ee201343cb8f1f05b2003441c81391d8e161a026c08d05b2013400687a910f5013616c800300161dc4319804d0ca100fe183879e801700340d583590016000c006803f003e0a6c23d87b0807f0b642d1809680170b84005803f05b2000c035806f00da01c400682c10422005403180891c962e940f58ba080e30b6426a808c80db01c403687251b120b643fc800d0f4e0c0c05c87ca807f04d404c83090f1a081c038806d0e4a36243c982d9060600fc3c3400b858a002c04c8327001a0d5a005c07100da1c941708d8902520b6400182c3104202e4006800a82530f1404c800d060e1c9416c80990f6e0acc18081290f410c9e1848098858b1c3416282e0826b1e3c185813485c30264183813485b30c9c16c835d105d0b6616c8003030a365c3a587351caa064c1a283271d92000c04c8307026a1204170435d800601840c984810306202a1acc307013106ae0d5809886af0c1c3c242d9800601840c98327000603d416c432780060c4625c819285b3121c41442c580e201ac6db42c18e4a01b403882b3058a0c0c16042c58e4a1f3418182b2858336243e742b380da01c43d58d890f65026616087b505b21dc43a4872505660b143f9800300da01c40068099055216c47bf880d0fde112410687e31b2e1e5c6c487e90fba1adc6f042d980060acc03186510c621f8425c81830fca12043ee42b385821ed4159800300c20b643f48bb10f750b6600187c50c66018416287f300da01c42a886510ee21c9404c80b90fc6362424887dd087e0a6c3f042c580060b1400687a505b20184185878b051a10bc26542d9801a1e941628687094e0b642ce830b0f1617cc20e8611051a02642e28cb91b4201fc18942d9801a1e9416282bf0fd21a1c266806d00e21fbc1858d970f161d3c5a9872b0fba36243c042c58fca121c0014207801a1e1209ac00d0f55000e0018135040d071e3ff881a826b000c18387f680070b140068003026a06ae18487b50f0904d6001878b001a0c2c3d240998f920c0c3d24003811a1cc4001806b00e206ac0378ba3041a084424b80990242082409a863b1ea219f43b185670e8d06ae09a800308060efc65c821116fa04845e941358c4a003433e81c68007000c046c00d0f7a1e9418087a080171f4418187b6800719f409a807f010a022411186250016000c046806d00e201bc1a781ab1f622fb411e8239046a0b648508be917de13f45f3818f0d9a1b9c193827c85b3189409a867d0356003418882d90fd106ae03f84c51cda08f426181ab05f50c46042807f069e19f4044862500da01c40378fb117da) (ReplayFast.packedGroup 6 0x2b414980b701620e047e181d303962c4452e8a79159a2c3401b8dfe815b184430780a9015902fe4dd86110c1e02fc13190370525057e5ce80f783be07ac0eb81ed03ee05f40af80f714ba24c40f9c1151575057e31281a70c1e1974315815f0992061c0f9415f8cf207dc0be86650c22198c2648def098e259c59f8bd3016205042b8815f0b2907de307865d04ca099c33d417d82fa12ec11981f6833b18a40ce425d8616227a12bca5d02122aea119c28b050a12da0fbc6650cba312406f41f397a63eea0efc625034e1c740be86270c56077c06a8efd0c4a18ac2a585ba83bf2c4c0f48625034e1854315864b1f763d4c8808bd2838f19e458440f78c1e185407b41a78c52011a0bec28d02fa0a2430a862b13f23d4c19d417d8af60a4426386630cba33244164139851a18ac3128fba813f295c531852114d50216118827c80d70abc6a34047808e0184035859f010a00942c64085808a027c0238061027202140e3817d00d6189c27581a70c9e32641c24085808e027c03e8139010a00341618682838f011c0308139024601ac2cf858c80d7011c04f807d027201ac042c06100cf08442d18085048e32e4145819f00cd021603f808500cf0d3c091812100cd068e05c81c6808f011c09c85b1013e06760068526827307dc04f800d0a2d04a60c38bd2808f011c0ef8138808f027c006852905da3dfc7c1880d03fa045c09480471e9212046c64047812a1dc43a4809f001a0674021830711ee1394023419d833a02543b8872500c6003412e848d11ad067604a877100c60c1c1b68481130104a6006809f027214a47bf820d214a04a20ccc28d0b52313c658413987ca027e4f3809f02720c4204fc9e700c212e404f85db18e1027e34084a70be6184441a84bf013d04e62d884bf096604e424f411b9f5a0c2c816406b801a1a0a022c60f001e1a040cc8233008a01ac006811b0c8a11dc7d6404580d6003431d88d103320c0445f80451f7501ae0cc800f0c1e28a40ce811b001e12cc00686470c86191431681a308ee017c035843d04ae1a0c2a68307124625fc14b81f284af066400786810c1e08ca0d1c1990346003a0cec00f033206740d1c59f0c1e44a20cec199033a16742e18a3d001d067631d8647221a046c00784b30c7619144fb86430e3a0664340862d0c1e28a414b8f271dfa07cc2a582331c290666323806104ae003c259863b0c8a27dc321871d02361a04006862d0c1e06742f181a3122a241447b88d1033203541848861167a443c3f888de8347018477e80610e3a0684259800d0a960a9c14b8c8506923eec40881a313c50a9e030910c833b003c30782a710220672153c63b0c8e0184322811b001a0a9c23c88fa854f003c32380610c7612cc321871d04ae068432289f70c5a06741538a49129a28d44f2829707523592153c515001d067631d800d0c8e067212bc00f057e003431d85bb04ae3a6c0074257854e003c31d8681057a095c45242bd8c76003c25982a70c8a27dc321871d0c8e18b425982bd221a068e27382970c1a1d340d18e4c857b1a04006825710c10a9e31d800d1e6d046e006863b02363ee2119c4a70be5046e00786810c8e0184253860f0be6046a022c6170c3601120d1c3070345068627184e7148904062b88304808b368433a8834801f0684080863b0c8a00340228307001e3d2a0d0c233034208cc30b82de846718ec11981018c8a18ec00681010089003e007847513490a7e290800484bf1e6c29d8006830f102c33d41698ad63f0a051cccf014503d66df8d04819f15bc2d6896d0c3e097c2d6856f01ea19fc7a980ce81f319fc2fe8b850cf50346323831f074901ae4cf800d11e9011e46988f71c56238a021c0f913220a9c078800f80862654035897d008e003c4cb80950eee1a543b8874900c60a9c07c8991131e05a4068868b0b6600344618303129e422c4c98f7f101a07f44e68d8a82d3003c4cb84b90326011c15380f913221a0463085b1096612f41f3406b801a0a9c035898f01f210d2035c8c3008e003c4cb80950ee21ccc03182a70606253c044806b068a141c72a81890d22264a035c043132a011c0078997012a1ddc34a87710e66018c15380f9132230ec4f6840d031217b4719806a81f305a44cb800d1f6e03e40ef898e81f3011c1638043132a138c2a5800d118605a44cb8095197e0c2c3bb8695030e03e477480d7049e317a0c3c00d1186010c4ca8047061621bc2da89930b6242ba0b4c00d0086146402381f702d23eda023c0471bf6265a023c047001a077c7db40479bf6265c4c78043132a154449086330ca21dbc03e800d096612e44618187052e0c2c347886f09c6011c4c8400f8086003c4ca406b8b66422c4c9404380d6265c021898f057a01f46c3829f001a230c0c5886f0b52034409a847b131101ae33f82bd00d5010e2b78043101e265a021c1df00850a7e15e829f00fa265c068863f1fe90a7e14f82e7132d0a7e14f8cbf13210af628a82a7801a3caa14fc00d053e230c185851510dd0a7e00688c3053e31e418b90ae853f156c4c7807d132e15842d48fb6801f003476e867d0bc60a9c007806b853e0342007cc4b0c7a003c03542a78c7619f43c182a718e20342153c67d053f37cc7fa413384be19fc0558be30bfa099433d4043808604ca12fc67f0b9e379a021c2a70086)))) (q (q (ReplayFast.packedGroup 6 0x457c06182c718fa293a0afc2510dea021411190e31495053e0a7815d822a2ad20a7c1151576076c55b8119815205ea07fc0370c52044c5308a5308ae31a402140f79516045452640ef806e296c08a8ab881530b1c694403b812e029401e8037107a135c4ac83c50076296c0898a91026e29dc6ad877a80770e3404b80a5007a02a4569803b159d02a604b80a5007a02a403286990d4620f426b8959078a0e346c880f701de29fa07bc83d09ae25641e28097014a00f405480650d321a8c6c880f681530e3404b80a5007a297c01d8a62807b02a4530803d14a900ee41e84d712b20f14052809701fe295456880650d321a8c37c803b151a01dc083c13714e103fe41e84d712b20f1412580a5015a03de07b80ef8112135c31480470c4a189c31585810c52189431580ee81ef0f143128097006e18a4331862b049229f4525832b00ca1a6437c834d033a03be7c9823f04f6032e0c588d0815b364435486eb06460212052c3870726025c01b8a69160a2b6458f8b290062026c41e84d712b201941e283db0d322a143518d90813729a40188037160a0944562814d01360fcc59683d90eea2a1204dc2a514d1025e04b861100a2069c3158627013602c4331859b0b32084431586250c95026e04b8387015a07940e686250c1e18442a181a70e3a03341ff86270c521784052809b01de147c53180cb00de2a5c08684b9093a2aaa077c097015a073430781e50c220e1c2a186270c4a026c0d3871d019a0ffc2f080a50c52295c065806f018e043425c849d1541026e0568097039a183c0f28611070e150c31281a70e3a03341ff85e104da026c01b86630c5629a4077843707b6091408040ef89ae045456240cd965644c2065c5490c4e189406680dc818f2a5c28f8a8e812f031c2a480ad0c4e189431483a107f6025c0658a4d18aa0374083811108ce3a945278a53175610c410f40cb806e1994313860f0c2a18943148663039a1b6c03880c90196293c151810b14a604dc1228b4105c609e204bc0370c4e18a40868097039a1b6c03880c904462a8c550824f01dd025e08a8113021a18943148a9515122a2c0e680bd053a2a3c04b84d70709025e0ab80f70c4e185431286290c560e0403780d517161c74211851d13b22a741818349012e0bdc4bb40f780c630ac1c080fe81df03bc373869b1aee03d60868aa881df183c30a862504fe179c13c82e3021a04545588d1d153d031e05686650cba18a433180c7071a29a407787370db603240868aae81df031c1c6811314d1031e06383a0819b18443078fd4818f079405640b18c4e18a419983d506d502b605880370c4e198c3158a5d1616031c0e88179162642dc1c38b0d015a146428d8b8b162a0ffc13885e1019a0f6475c8244819b29743088663161e166411c8a79005a11e436840ad96160e1c58686650c4e197431486630c5602b48978333161e096c78682fe815b2c2c1ea80ad1c462c3a063c0b1161600dc1c981f8817f093c6438064816f183c32e813c816302c401b86650c4e1974331862b15f6297458a8253006602dc0fc8b1302f2179c5a782230a76044c17f40b794ba02c40e88005071a2c546ec8b0c816300dc05b81f90162183c30a8afb14ba00145868033049e0cac032856b0d3219e416d8b09017e3ae45788d2d0d1a0b240618c7d154902fe52e8033161e0fcc34982a508ce051c23480ff154902de05881d10dbd02c601b86650c4e1974331862b071a07e429c8b6702f202c453c8a5d162635dc5c586990d46115c17f853b04461b546b98eb9161d02c60bc86270c561e6c0598b670c22198c11c8191104a166424f8b86815b2c2c1ed8a78815300cc0188ad0814f1e7406640378152029c01b81ed03d62974332865d0cc604340898aa5108a0bfa054c0a703d607b452e80370cca197433180a905fe02b405840a9821e2aea053c0a7015207a401b80b714a6031c82480be818f02a40f480b7014e294c01b90df015a02fe0858a4e816f029c01b8115016e02b40868a9e816f1994545813f020a412454f40ad8cca18a431590490a4502a605380a9015a297455d86650cba18a4331862b0162043c0ae852305fd02b658980370c22183c0ea8005015a2c3428f85430c4a18a432440ad8cca19743128629071e0962054c6251626029c01b80ad015202dc0ea8005017e1c740d7817c817f00dc0538b13015a02a431386110cba198c031818501fe412c5528cf3017e03ba056c0a7006e02a405686110c1e07548108cf281532aec332865d0cc62974058810f093a0bfa053c6110c1e02ec07a80a702fa02a428c837f161a150c7a281cb03aa10145668a5d1cba2c3a054c0bb01ea18940538b1301ee06140be83eb01521c740d78005039607545668a5d018e27e40b78b11099a34ac66c815e818f00dc33286270cba1894331862b01aa037417f8137025a211453c8ab3154a053c063877b0d2e1aec08c41af8a3e14745868409162905f60fb80aa814f183c32e80a7035d03de3088663209602ec07b80aa81eb18940e9827902fa02ec307861512623b6407a815905c505f6307865d097a06ba0afc6250e3a189c31584150bc6152c17541398c4a18a41c240f78c22198c77a40bf814e027421040b184ae2a9201bc0f702be00dc058856500c102c609c803781ee15ac53689bb01ee14642338611017e) (q (ReplayFast.packedGroup 6 0x18a404b80130a92008c1d0801514b602140fa803b05420e0453585e71126291a01dc097006e004c2a48023002a296c04281f50c4e189431481a7148e179c5358271171201ba00ac0130a92008c04b803d006e189c312862b002a2b2c57e84ff00ca1a743a181f5007603540d38efc807715241d086270c22189431486630a320a841bd838103821554053841f030a108c2c984b5216100560098549012e00dc0fa8097004600f400980650d3a1d0c2a483a10c4e18a401d851905420e0400a85e715b62c9427f885b0aa900561c085190c2218a43318557185e07040e18185002a107c2c984b509b900ee04b8023007a004c032869d0dd6189c312862b01aa00ec18382808077004c0d386250c4e152401183a1012e18a401d804b04d201bc071892a809718943138a47006e184431486630c56090c4538f93009e2b4456d805d16ce0f5c2cc403b8026025c01b86250c4e18ac06a86290cc6012c01d804704860972025c54b05a900ee5c586250c4e18a41348c2900c601bc88e89dc8047012c00983870166189c31480a51a0e008c01d809b07fa01342168436813718a4315905280970294681804b0136025c0098387016203bc5698a71005a02da077c03100ca1a6435180b71a1229fa05bcd7f0da2146423c8b8a8163025c00980230076152401b8aff159600c43688d7f08d2146455183c103910296025809b012e004c1c380230076152401b86270c4a18a41e2842308320f6c1008147014a2bfc56580310da235fc2338a2d0a96029a052c0a515a629c41f9802d054a094c1288adb0cf22b3a052c03100ca1a5c34c87070d46364453f8d7f07e60cbc28c851b075a20cc543404b8136025c01b804b078a0f541ed8ad516020294540404b8136025c0098387004600ec3138629016202cc1ec804b164e2b541b5803100ca0ca434b86fd1bbe2cbc1ff8437108e045456040b18136025c0098387004600ec01b80b115aa2c045408d2b198e3422058c6650c4e18a419980b08137004c1c380230076199431386290136299419983d907aa02c605884ed1a8a30740a2403b8a92184430782710a7a00ea04dc09b006e296c1fe80b7016632f421b80ab044613344238a530d92059c52f40b7870e298c04b8a55006e296c31286290cc6092452582311a121a94653909908ce008204dc38714c60cbc1f983fd012e295401b8a5b0046004c1e283db1496364435286a1194e1c1c6ef9061075a29ac28c857f04e21782042ca5509fe2982027c03701e629dc538822514e900ee0dc81bf016d008e0098549012e0212009c3fd01fe004c04b8023009e00ec1c9803d024a019434b86fd192204ac01b809b15fe2b7c57e832b01dd026e889809b15ca0cac1b883f70cf22bb2092c097002603fc011804f00760e4c01e812503b607cc05e8b40824b34ec1c986fd025604945798af506560dc41fb867915f104ae5698ad106560dc41fb867915b5049637e8cb300aa00dc0ba812515fe2bf41958ebd050e119c23480c315460b5c74341258c1e189430986dd055a15fc17681630ad611cc0c9871c807700dc5828ad9006200ea027c02301fe004c04b8037071a0e1c5828ad9007a00ee03286970d323244351911315d609bc56c8037160a1c040598d091509008e04b8023070e00f407f838d00ca1a643658697196614640098ad9006e2c1416781f518521e6457b8171044a00ea011c0ff012e199432e8663024a2b641d08b290062008c2338c550da21cdc596804f0161008e09280970a32004c1d08037059e07d43cc826f0046340c1008e8702b204aa092c6250c5204941c28125012e004c1c985190cf2184430786630c26119c0b3847318aa069c0af8c2505ae053c0c08594829f004c04b80370cc6053c4ac8437016609242b8832082bf00dc0f88cb7152e2a3454a8a8f0efa2a720a7c625002618ac213821d0c95049600986790862059c49d87010972198c30885950c4a18ac0c983190c9503fe009867914d20e3407f80ad013d03fe53486250c5215ac023871c81ef29a4056c1db14b9026e01b8aff22262b9a009c013012e026c2b58ad88137004c04d856b14d1026e0568013013615ac594409b8062004c05685190c22183c07b8393163e150c7a2809b04e2019405e86970dfa0ef48308b2c81ef004c056872081df05cc37040ad8026025c1c6803714d207d408a81c1107a2b12052c5531b21021601b81f480770634156401387fa025c01b80a5007a004c5918a69160a2b6401d80bd09ae10dc1e280650d321a8c37c8d91150a2e1c596832d0696199432e866308ae016e09b8736807700dc0098a69012e2b64052803d158a019434e86eb03ea00dc5828b1f064a094430a8ebb0dea021457b8223150a09a41e980b3009a0be2009c097014a00f41c6803b01de004c211805b00ca1a5c34c869b0e0e1a8c0ae83c507fa36440568251022a2af455f8a6f07ae2b0434983ab024a119c24483ba815b0f14307865d162e2c6453d832b07ae2c6c1f9869307560eb423384890afe12943a3405b806e0f141c68097007a29845298a5f14c629546348251029a02b402d832b14960f5c53283f3024a000c13081a9194e1bec3849061069a08ac1d64013812e00f41c680ef006e03fc07b814f14c2294c52f8a6314aa31a402d832b14ba076c52b817302be1b9c65780131d66) (ReplayFast.packedGroup 6 0x401b86650cba189431486631d7229640118a550486089400b83e9007a298c8658467147e31543a884de807b198c00086650026005c1f4803b14ce17ac534856b0bd229ac75c8a59080a002452b805907de00f405781370182293452f812f018a294201ec00114c20cac0098a6707de198c332801707d200ec2f58a690ad617a45358eb914b2008c52a8225001200dc121803d14ae05dc12780590c5218ac02e8a4d107e04c406180c902960aca02ec6250c5218ac028c0470359012e1718d28802f00ec0098a670bd629a42b58001073a005c86540238076004c53385eb21fd00060098a67007600042f5805d14d1000601d802300a2012c52580770012295c127801314ce189c314827f0dca1a8c03c819100020f141e48d0719822992000c0370cc6012c0098a670076008c525805100ee002452b824f04fe1b9435186ed0e3601e4122909f00f632b41f6800114d6299428c8eb880f318ac313862921760f1403c40778c4e088c11481b114b1012e01190ff0096004c53383d914ca0fb4011803b0012295c12786270c5217ac84f827f078a1b9c8978ca70662298c28f906080bb43ec011404b8046014401d8627044606c41138a588047004c01d800914ae093c02c8a67006e189431481f50712298c1f78023013e012c03b846700ba24ac13d842880ef0f6453286290c56315484c8a4d194e414c0988137045a03240a5405d806e199432e86250c52198c233846904b2008452780af02ae01562b48242809700dc0048a5514ae00ec00986650c1e197431286290cc6184c1248a4b04621a9c51f802101ae137c23382c7127e44b2011c037001207d41c48a6314ae29540b9803b220e20c436b8a4b0e0a008a01dc013006e2c0c52d803b0d321a8c01b804b02262a42025c0370c4e18a43158f0d009629dc0168d3d00ee2bf41e284ec809718a43158037107e04dc0648ab902122a8a01dc0370c4e18a43158d7715fa34ac3bd8065159629dc0178a9115f601c4786808909d900560048013006e299c5748b0315ae07fc88940098012004c01b86270c4a18ac0258b0300aa2cc406a81a7007600540c58a4704f6270200ac0370026005400486270c4a012c02a8b3100ba00ec695869d0dd6073458186290cc618ac0528249048630a416781a5163a2a6437a813715850176009804b162101560ed8b10809700dc00a80090c2a017402581db00aa088c0488c2907a60b3c16982f9012e2c1456c8231150a04c40978102812f00dc31386250c5218ac0d381a5012e2a8c5488109025a2ae204bc6270c4a18ac2f58a4713963e4c5678a8d064a04b455a409183b600dc31386250c56024406a81a7012e2b2c2f58efa812f069c1848096812300dc5828ad9044a2bda02ac04b03b6017401b80150012189c31286290cc618ac0488c29059e0b4c02a80d5034e02940d28249014e17ac04d89cb151a2b3c19281371569029e01b8a91154604dc0848ab8813734ac34e86eb0bd6026a02ac03700aa2c1456c8b1f155e00c41288153051e2cd475c8b2d07da0a92048c04b03b600dc004866300ba090c0528b0515ee093400a8ad9006234ac36e86970afe2d3c65985e901222cd40df90d6814b189c31281a7113d024601b860f0cba2c1456c8af7040a0244156857f166a0bb41388d1f0b2d012e02e8037002a00240258c2915f62b3457880910dba2c542bf827121ad012e0d3804a81370c1c14140978c4e1894315809a80971894566803715f606fc313862b0096025c13d809b8196270204bc03715f617a458a8625159a34ac34e86eb0c56025c13e8fbb159a00c401b8afb0c1e1974331824904863ae458783ed054a051c33c8b09030e0c944258aba812f00dc57d86250c56094458483170c95017601b81cd15f607340e88b13034e17ac025c62b0c4a16ea00ac015039a297200ac009015a29a40d386250c4e00dc52d801314ce17ac52388490c56035433181fb14aa02147c9818b0492090c1ec8c2914ca0b3c16983ed14be293c1288153040d002600480f70ad600dc009805d002a002428c86631662026c59a853916520e7c58981cd0095017600a80090026025c02e852d0a722cc459a809b81222b640e68b12812300c42f48253045e2d3a02ec0370026025c0de801500121464313862b0ad62cc45948f45073e0fbc2d98345216e35f456c803100ca1a5c34c86fd0d96418459683d900ba2bdc04886dd1b82063a04bc00901ed012e1248ad907b200c40328b2d19d2328200ac009006e15ac5824009802a00dc00481cd15f5005600a80370012296c2a48519159634ac34e81fb0e86012a00ac0370012296c0098b030a92146433185e5160e14e457f839f002a07345658d2b00621a646bf86a316020f6453b824900ba013c03a405d8b22278200ac03715f6002600980090bce17ac5998539002615241d14009802a1464009809704a601740e6804b0a321cfc3a286fd0d3e0194695800900762b6c3b0853915a5017604b82530a3200540098b1100ba2c5439f87450a721bf434f8b0d00ca00243b04097802a06f40e1862b006e15243138d2903f601743a087450dce1a7c13f80650ef6088c017825e80bb146431480470aad012e2ab862b0b8d00ee56b81cd162100560098a670bd60052011c3d920c2299200ac549002618943148fcf1255004e01b86270c4a))) (q (q (ReplayFast.packedGroup 6 0x2c4c00080370c4e183c31286290c56184c1c284670132433406484731a020e3c6ce806e800b000430786250c5218ac3098391070a119c239809901924332001c005162200dc57d80010cca197431286290cc618ac0018b1307220e5c58684df19d62c2c05a856915e2069c2088a79026e079c17f8acd048608940d64003806e2bec0028b110bd6000c00086650c1e185432e86250cc6137c67580b50ad220dc0208b0902a209c416d897b030a1754615400580021844307862507320e3c5898b0d002200142a1851f18561c72008c00107322c4c1ca8b0b0c4e1894314862b039e09c4566841f09fe12ec42d8f350851000e01b86631905000600b80010af6000401b865d0cc6181421986b90026000400886110c1e005465d86650c2a197431286290c56184c0018433084a005c17c80470b6e19ec00c871d087216cc5f1849b01a2020c011830f10d64462011c0010006005c307865d0cf617d431280110c22005465d8629008e1c7458c8ae30a3e2c7a00cc0170002000c21284330c1e19742db867b05763ec200bc001006e197433186791955004e000803719de0584000801308662f8a00ac6290002000c2178425006e183c32e86250cc600540238017188204f4614801902f2090c6dd804f01c9005e00080030866132406c89f8802b000c0df80010cc604d40048000802300042bd8037002a101c000860f0c2a197431286290cc618142fe8cfd086600440118a4f14be005c52b82e3059206da00bc01514d2101c00080370cba198c30284330bfa008c00880170c4e183c30a862504e227e44b282cb14a630c463482dd00c602144e04017800200dc1c383891b39005600a8003070e03d400a8037002e043455140178066101c0008003086600dc331865d071a17f4011801700c9008e139852a802f1a7437580150006005c0118251021a2a9a011c0010bc609fc00080370cc619741c685fd04e210cc20382230156000430a8f53067d005e30a860f05c604346948aa4802b000401b8cef00230594000860f0cc610cc0084013806e000432e8663195500461c6813280131894314842f0709000e000803719dd000601580310026000401d80090006004400a8625021e2adc0258ab4802b079400a85eb021e2b1200ac10f15850046001802b0062004c000803b0c5218ac00881e5002a2b0c54c8df90192042455640158cca197431486630c5617ac56287371bf203240848aae8023000c015800100760024314862b00222adc0168ac7151e019434c86a31a1229cc41f80c902122a82008c11902b9000e015800100760024009862500222ba400a8a99000604dc56b87df1505005600a803b002600240088ae900560004313862501ba2cc40f2804b15ad0056009800900222ba401580010076146400a8003002e2a62001c6270c5201c409b822300062a0a008c02b0062000401d8009006e1994308860f0cba198c2f580110a3205a42b5853f0a860dfc09c81f515d6005c39b816d018200e200bc625005e023405f4011807600c42f485eb0056000400486250022005c0118aed00962b6a011c0650d321a8c02c8ac700a234240114051958e00dc31286290cc618ac6848a73015e017456e8243044a014202cc0650d2e016408c8a71015e324402d8ac900bb09b4020405b8c4a0234669405980ca1a643518625009601cc03a8dfd009e3ae456a404b811a05ea008c6650cba198c0f28aeb166a004434b877b00ca2a14017805a80231c1c648824f03ca183c32e815b0cf2102c69482c719a606cc57b801104da3ae43a3884b165a15fc4738a848073183c30a86250c5218ac6fc80c905ba09e2015c031006e004c000803b0012189c30786150c5218ac0f88b110bd22c5401586990d4600e433c82db009637e409b850f14f2088c698404b8cca197433182ff00b2012c5d54059820a2a9201cc02b0d3a1bac009800900760004018803703e22c442f48b15000a093c313860f0c2a18ac01c8abb04fa088c287867905b631f40848aa480570004332865d0c52198c315877b00ca29e4015802f05fe03b409b81ba8097119c04c403984f61a743758b11157617a437a81c7162900c6315862504060c1c312862913961214021402d8c4e18a4315802b005e00cc0168031151e2b945398ac701da04c40388c1b1a0d008e5398137151d005e017802d0062041c5464003805a3202000c023149a0004530803b0012295c12780590026299c314862b1e1a000c53583f100ba0f141e383cd14ca292c8588499107e04dc2448a51018603248318c8e8007002400b862914ba183c30a8625000624ac23786790095000e0098a670012295c02c803b0002298400b8023149a298c1f780390cf2292c52f81370006294a02eca5d0046293400b803b0012295c127801314ce189c314909f0826088c38b8071195e295405480d68047005c0008a610c4a18a422b8047141d005e0098a670002298400b8a65078e0fb4331866507be00ec2f58a690ad617a4535800914ae093c02c80370c4e18943158a5d03ca295402e8a4d0046294c33c8a5f18d205344c28983130e230479f81a880bb189c31286290c560adc46d803d808e443a011ca550026299c0008a6114ca0f1c331866507be00ec0048a57006e18ac09b8249149608c44288c9a802f00ec0098a670bd629a42b585e914d6) (ReplayFast.packedGroup 6 0x16a403540338b8612e42ce83c5096601d402286d9011600ca03ac59d0b7900862d780208013002418d8319033100e6158858e80130a34179826b001216a401c82390282198418d860a807316a4124807f06360232004c28d0012004e006807480130c64009800902b216a40b78dbf015e00e41228cb9031207f4027867f03c2033c300811d002d02362d483191961004e0ac80bd0b5219fc009824504d632c2004c68709a60022043c05b010b0c1c02b4083860e016a03ec0f100ed013e38c804e802f005c18e4035802e00d203dc017034101e600b815480ef005c38e4075802e192a039c0170b7501c600b8fb880df005c7a5406d802e27da035c0171f7501a600b88fa80cb005c4dc4063802e265a030c0171395017600b888280b7005c46f4059802e275202bc017130d015600b88d080a3005c476404f802e2722023c017124d00fe00b888c8077005c43e40298886017a00bc029008e172c0068017117200a4033804700520a6c0c94029802e0034341800d0676011c6a8881f0ae1005e0238017088200fc01d80290325005e00b803b007e013c023806100fa17642d185d7061a083c25884b517a6090a00bc03b008e005c2a085fe802f011c2ec80470ef2018c04a87710e660d1428084e1001a395447b8df7008e0d4c1838016809f00ec0c8819f0bae011a025c3411b85005e00b89c2809312b409181270a6d01060908123011216bc7258339027500fe00180468077011c006803b097211fc08d403b801a0cec03e844b0552084c19a403982b224dc35f4037887e31ac31a8c66806b31e433d871d0b6621aa011c5a9004500ce25984bf032900be6fd802e806321741a089a6805f269402380030956064c00688c5068e00a44ad85d7005e0c3405c8950805f0bb4243899b032600bc43880291d6e03a40cb402f84460c2c46280e90091000600080a2805b0004301402b800244a2013c00116c1008e0008e6c804300046524019800216fa00bc001193900560008b3c80270004850401180023dda004c0011d09001e0008cce800b000433440039bf6086c254835b08ca000c10c802706b612a4002820f0b061ff2002c00501d20cea001c0031b920864013835b01d203ac0308100800b3724002800700020d6c0da854509522d1423188170c3a111c0048d0f00220224299857080233a7c7888503042e124a004c4a906b606d42a280872016050c090816e800f00146e482190002039c1ad81b50952009c0038f11042e0aac0354007811204c40358570800b0d6c27d8255084626f40708355026201aa001c0031b92017a001c00309f60d6c0068489089603ac02980270bad000e254835b000615040298cdd1a1e03841d84003800a1064213800305c9001600684a906b6001461d83df075e1514001833a800b00342d785a10cbe03f4225400385520c4c17b82f9042a048405540018c26198c31486250cba183c33280010006001c1cc838f1e8a001400080070732000c1c78f45006e198c32e85fd0c4a18a44958649019a076458a8afb0bce2c4a003c0010012000c33286110cba18943148011006a00541cd80131e320dfc0038259108e0e12009c6290002004401a8015000600dc32e86630c020024313862500262c1c5928b33166a2c542f58c2b03c6291c27f8ada802718a40008011006a005400180370cba198c30086270c4a005c0bf806f0025005e25c80090c5200040088035002a0e6c3158f0d1abd005600080030c1e1894314861303de0e442b581dd162a2c3423980168023000400186250c520044233801503de0e442b581dd162a2c3400bc29f0c9100560008003006e1894314865d0cc61804008846712560d0c1c2866519d601a400486270736101c055800701ba2cd4009cb050bd22cc2008c0010012000c01b86650cba198c62a8099153a2a541a181e303b207bc5468a8f115a1cda004c001072e000c1c58f450cca183c32e86250c52198c3098009000b119c2398c55006a2a7454b873718560012004c001072e000c1c58f45006e198c32e85fd072a1894314892b0c9203340ec806d1625001e00186110c1e41d2002c51b0e39000e000800303c6001462a8467000e069c0018001006e189c31286290cc618ac1c2811108f223b450381ef00d22b64562818b02d601540d64007800e152400180010c22183c7618011000a315423386270c4a002406e4011800a001c2a48003006e189c308860f0cba189433186050022150c06e401183b20002003c005034e00041c7838b0022152401b865d0cc61814312862908ae001c5078acb0bd62b5a008c549006e19743318605034e2bf459085eb2241001e31386250c52115c27f8a06800b000c00081ef000a198c01b80110492069c00180010cca189c308865d0c4a18a439b8007147e00840ec8cfd02d2227a008c625034e189c3148011002600540028a8d09fe281c02b8479097200fa002c0010c5200d400240158002199432e86290cc61cdc09b8035158a042c557401180021994307865d0c4a18a4331862b072a004439b8137219a00d40e28258802700043148a95026e00d455e810b15510046000800303b2069c01b86650c4e1844307865d0c4a18a43318395071618142a1806f0e3a137c09b80c6800f00dc5468a910462001a002c0030002183c30a867917ba34a2001c003000a)) (q (ReplayFast.packedGroup 6 0x834002801b000e3192005c00300023e0c01181170c8e0c5c00780170096139400680110cbe00f2002c001062e3dfc1068bdb00023e0c001802b0046003c00b800d0012004402580530031000e0d580018006000433880148007000418d83190ce2000c2558d6d000a002c0a086d3027e08f44b080e105fa100c20382ef06a62f5a005c0030536003c00b804b09ca0034008802f00450016001829b000a000418d804b001a00440078017003e3a64011800a803f00e4013400b863220f4255829b0cee0c6c025857f001a004400780171d3225840558b3f005202d401990c31e2e3cb41cf802d0a920bc412081891c661bcc0c140038002001418d8319001e012c2bf800d002200240018023003e009c4b081410286196c13c8f0d010e3cb4005400580020c6c18c8005094e19c406f4005897a211a001c019002d00060078017009600340088009006a08240008237046a00ac0018021000a00640114005806a000411b8209046a000c007801700960034008800514da00e2002c01f00090086025800d0022003c00b829b095600e40118005804e0ba2001c04b0afe00340018015000a306c024808e800b02ec3974001806a0834104804b0afe00142d7808907c600c401086450002131c0128966800312b404485af041a306c44b82f500022f6a012c83d010238f4012809280430f8c0188021041200dc397815b013a3a6201bc041183500c62d7820d0412008c17c8c1b056202043974005806a08240fe804b001a00440078017000a00dc01d8023003e0be431082950c3600cc33d802700620e9c32f80ab1b1601fc3a5824902861bc40c48e448077005c01cc4e5005f0c1c0238057005e0a5c1d4863906cd00de004800d053612e403a8019860e015c0218349007d001601a81fd001e005c02584e5001a00442d985850e9e1cac002811700460c1c02380570eaa00da002c66d001e005c02580350b6608242bf800d00220be430d80190072007c01880050bba08f411d8e27016a09e4479403989ca07f42c2874f0e560c1c02380570eaa206402240379f7e011201ac00f002e012c272800d002200e417d82f7022e048401182950c3600ec725803d0cbe4304069824500fe04bc09880090cda013413a80ab12ce0b4403b8037006a0162026c1cd039e017201ec67b0b6600f201dc2f70c360bec090803b0cbe04a201dc2fb007200ec0e981cb03aa091c097813100b900ee015827705ee187c30d829505f6008c090800f002e012c272828517a60a2c08b8009001a013420186b312ce047c03b803b006e0162025c067009d00f62478084801f2ec400680cf009e004401e8a15010a16b4015830701e201dc0308065081e16d4007404580860a6c017403f875201cc0388d630e5201bc3878758807b00340088bb1009e2854011801f1422009c01886710cda19ac17d82f903fa082431082950c3e02ac019807f074e3c5c86181431dd6088406d807703120ae427386ee807700ec07d87490eb601cc2f8806e807716d4039403592ce00d42da803a806b139c19e803480770c1c0304035860e00ba019c49b00bd00c6262805e804f130c02f4023824e017a00fc4a100bd0066004874680230044010801f0032120c02840198006004603380090022005c00c801f004600c414d80268063016c027805f0752080c2078051007a10f443b87230e15008e26080690032007c011847500a1008e01180310b66019c22186432046012c4d98f2c80630024101805b0032007c033804f0022005c2728031205e1d3c3888759068a00f414d8069067a335c02f403180b6006400f8067009e0ea402f84c1004f11f403440238012080c02d8019003e103c033804f0022005c272807701aa16d4166819b1dce00f402f83a71c510066008801700b6019c0278009040612cc02f801900ee03542da80fb05321d3c028872b053601e200cc0190bbe31c200cc0670022005c0158667097a016c259805f0d0212e422a806906320c6c21f80ab00f21c9c38f8847226e036c339845900a1004603e85ad00b600241018067009e16d4015801f081e003c02f80111c9a3ebc1d381fd02910046033804f00b6002410185b50b5a00ac00f840f001e017c3a4875b0d161524018400f81f61d3c38882b5142500260078579001e0234004800f0a92006433f800d0022028400e856f0046068c00b805f009e01c48088082803b00340354009801a3d4402a8009061600ea004cf510cfe006404580a100c601140088057004600240d1805f009e10f401a400f8116007433f800f0b523c7200ec00f041600ca007c03f003219fc00784c9063602441b980cf1ea6009c0508121052a186c15482fb0cf607f42d98653009e01dc00b807b003a01b47674091801e02442fc85f701f2186c7a9409180321a142b8400f803219fc4fc8f430142003a046c5790025022e7a8801280eb130402f403f8cfe172401f80750b52325a03ac03f003219fc006846b0895017663e8b56807f158c2e48c79104e1ac432084071ebd00ce006844b003300646fd800d0066016c28a830b00b900ce01984b300be37ec02783a900ea12e4036808b09161c9c39a84bd057e005c006808d202238cc01f8050811b10bc25f85491409022e6fd84b300be013c03a80450cfe12e40368679006900fe0c58515007d01d66fd800d0b7a) (ReplayFast.packedGroup 1 0x6fd801d0026003c00b800d0012004402580010c8e0aa47c180231efe000c005802b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26165 : (runProg 6 (evenMask 217) (s26165,get4 s26165 0) p26165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h44 h64 h69 h78 h84 h96 h100 h108 h111 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4554,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,Z5772,Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z7578 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2928⟩,⟨⟨(R u78 Z288 78),Z5261,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1207 u8 8) u20 20),Z6078,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,(R u44 Z2254 44),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z545,Z5392,Z545,Z545⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6510,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2581 u54 54) u58 58),Z3645⟩,⟨⟨(R u65 Z849 65),(R Z5601 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1799 100),Z6892,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2735,Z3911⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4627,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u69 69),Z5804,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z2062 100),(R Z7754 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z328 71),Z5304,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z6182,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 (R u78 Z2384 78) 126),Z3372⟩,⟨⟨(R u78 Z628 78),(R Z5433 u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1600 u96 96),Z6610,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2632,Z3713⟩,⟨⟨(R u84 Z903 84),(R Z5621 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6972 u28 28),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u126 Z2806 126),Z4259⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4702,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),Z5850,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2112 121),(R u121 Z3048 121)⟩,⟨⟨Z386,(R Z5341 u96 96),Z386,Z386⟩,⟨(R Z1337 u94 94),Z6326,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u127 (R u111 Z2439 111) 127),Z3446⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5492,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1704 65),Z6735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2662,Z3795⟩,⟨⟨(R u84 Z950 84),(R Z5641 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u69 69),Z7080,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2852,Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5998,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2186 u108 108),(R u126 Z3202 126)⟩,⟨⟨(R u78 Z473 78),Z5373,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1392,(R Z6410 u28 28),Z1392,Z1392⟩,Z2507,Z3524⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5542,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1752 100),(R Z6783 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2697,Z3830⟩,⟨⟨(R u84 Z1008 84),Z5745,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1972,(R Z7251 u28 28),Z1972,Z1972⟩,Z2874,(R Z4435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4571,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1051,Z5780,Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z7591 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z293 78),Z5272,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1215 84),Z6102,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2295,Z3317⟩,⟨⟨(R u12 Z551 12),Z5398,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6534 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2596,Z3663⟩,⟨⟨Z864,(R Z5608 u96 96),Z864,Z864⟩,⟨(R u100 Z1847 100),Z6896,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2744 u54 54) u61 61),(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,Z5811,Z1079,Z1079⟩,Z2070,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z5318,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z6202,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2391 126),Z3378⟩,⟨⟨Z644,Z5464,Z644,Z644⟩,⟨Z1659,Z6646,Z1659,Z1659⟩,Z2646,Z3738⟩,⟨⟨Z907,(R Z5626 u96 96),Z907,Z907⟩,⟨Z1879,(R Z6993 u28 28),Z1879,Z1879⟩,(R u126 Z2813 126),Z4274⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),Z5869,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2121 121),(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R Z5345 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6354,Z1358,Z1358⟩,(R u127 (R u111 Z2446 111) 127),Z3472⟩,⟨⟨(R u7 Z707 7),Z5501,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z6746,Z1729,Z1729⟩,Z2666,Z3803⟩,⟨⟨Z969,(R Z5648 u96 96),Z969,Z969⟩,⟨Z1928,Z7191,Z1928,Z1928⟩,(R u127 Z2856 127),(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5229,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u71 Z1167 71),Z6022,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2198 44),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u78 Z485 78),Z5377,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1435 84),Z6430,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2535 121),Z3548⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z5556,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1758,Z6795,Z1758,Z1758⟩,(R u84 Z2701 84),Z3837⟩,⟨⟨(R u84 Z1013 84),Z5754,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1976,Z7314,Z1976,Z1976⟩,Z2888,(R Z4447 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,Z5789,Z1058,Z1058⟩,⟨(R (R Z2052 u8 8) u36 36),Z7641,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z315 7),Z5283,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1227 84),Z6126,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2320 u46 46) u61 61),Z3322⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5403,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R Z1579 u63 63),(R Z6550 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2608,Z3677⟩,⟨⟨(R u84 Z891 84),(R Z5612 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1854 100),Z6903,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2761,Z4218⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4662,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5825,Z1088,Z1088⟩,(R u100 Z2074 100),(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),Z5330,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z6230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u111 Z2429 111),Z3385⟩,⟨⟨(R u78 Z683 78),Z5473,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2652,Z3775⟩,⟨⟨Z915,(R Z5630 u96 96),Z915,Z915⟩,⟨Z1903,Z7040,Z1903,Z1903⟩,Z2821,Z4279⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5966,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2128 121),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5350 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z6370,Z1373,Z1373⟩,(R u111 Z2482 111),Z3500⟩,⟨⟨(R u7 Z719 7),(R Z5512 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z6753,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2677,Z3818⟩,⟨⟨(R u84 Z1000 84),Z5715,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7201,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2860 127),Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5238 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6046,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u111 Z2234 111),(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨Z519,Z5383,Z519,Z519⟩,⟨Z1484,(R Z6454 u28 28),Z1484,Z1484⟩,(R u121 Z2544 121),Z3566⟩,⟨⟨Z811,Z5567,Z811,Z811⟩,⟨(R Z1788 u36 36),Z6884,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u100 Z2706 100),Z3859⟩,⟨⟨(R u84 Z1017 84),Z5758,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R Z7413 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2902 u54 54) u64 64),(R Z4458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u69 69),Z5796,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2057 100),(R Z7742 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z320 71),Z5293,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z6150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 Z2336 111),Z3352⟩,⟨⟨(R Z620 u14 14),Z5410,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u127 Z1594 127),Z6574,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2613,Z3694⟩,⟨⟨Z897,(R Z5617 u96 96),Z897,Z897⟩,⟨(R u100 Z1863 100),Z6920,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R Z2770 u125 125),Z4239⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5841,Z1108,Z1108⟩,Z2083,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),Z5334,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6306,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u127 (R u111 Z2433 111) 127),Z3430⟩,⟨⟨(R u78 Z691 78),Z5479,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1698 65),Z6717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3782⟩,⟨⟨(R u84 Z944 84),(R Z5636 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z7051,Z1914,Z1914⟩,Z2848,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5201,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5982,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2161 u46 46) u58 58),(R Z3121 u108 108)⟩,⟨⟨Z436,Z5366,Z436,Z436⟩,⟨Z1388,Z6394,Z1388,Z1388⟩,(R u111 Z2490 111),Z3517⟩,⟨⟨(R u71 Z739 71),(R Z5516 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6762,Z1746,Z1746⟩,(R (R Z2692 u20 20) u36 36),Z3825⟩,⟨⟨(R u84 Z1004 84),Z5738,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R Z7217 u28 28),Z1957,Z1957⟩,(R u127 Z2865 127),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R Z5242 u96 96),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1191,(R Z6062 u28 28),Z1191,Z1191⟩,(R u44 (R u12 Z2246 12) 44),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R Z540 u76 76),Z5387,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6490,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2551 121),Z3633⟩,⟨⟨(R u65 Z840 65),Z5582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1793 100),Z6888,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u84 Z2710 84),Z3866⟩,⟨⟨(R u84 Z1021 84),Z5768,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2007 71),(R Z7491 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2920,Z4523⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5774,Z1044,Z1044⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z7588 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z2929⟩,⟨⟨Z289,Z5266,Z289,Z289⟩,⟨(R (R Z1208 u8 8) u20 20),Z6082,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,(R u44 (R u12 Z2255 12) 44),(R u126 Z3301 126)⟩,⟨⟨(R u12 Z547 12),Z5394,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6514,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2582 u54 54) u58 58),Z3649⟩,⟨⟨(R u65 Z854 65),(R Z5602 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z6893,Z1805,Z1805⟩,(R (R Z2740 u54 54) u61 61),Z4190⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5805,Z1076,Z1076⟩,⟨(R u100 Z2067 100),(R Z7762 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z329 71),Z5305,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),Z6190,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2386 126),Z3373⟩,⟨⟨(R u78 Z631 78),(R Z5434 u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u30 Z1608 30),Z6622,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2634,Z3733⟩,⟨⟨(R u84 Z904 84),(R Z5622 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6976,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u126 Z2807 126),(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4703,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),Z5855,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2115 121),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z387,(R Z5342 u96 96),Z387,Z387⟩,⟨(R Z1339 u94 94),Z6330,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u127 (R u111 Z2441 111) 127),Z3447⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5494,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1706,Z6737,Z1706,Z1706⟩,Z2663,Z3799⟩,⟨⟨(R u84 Z952 84),(R Z5643 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u69 69),(R Z7097 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u127 Z2853 127),(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5222 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z6002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2187,(R u126 Z3204 126)⟩,⟨⟨Z476,Z5374,Z476,Z476⟩,⟨Z1393,Z6414,Z1393,Z1393⟩,(R u57 Z2509 57),Z3545⟩,⟨⟨(R u71 Z748 71),Z5549,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),Z6786,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u100 Z2698 100),Z3831⟩,⟨⟨(R u84 Z1010 84),Z5748,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1973,(R Z7255 u28 28),Z1973,Z1973⟩,Z2878,(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,Z5781,Z1053,Z1053⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z7592 u28 28),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z296 u69 69),Z5274,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1220 84),Z6110,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3318⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5399,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6538 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2602,Z3671⟩,⟨⟨Z882,(R Z5609 u96 96),Z882,Z882⟩,⟨(R u100 Z1848 100),Z6899,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2748,(R Z4203 u96 96)⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨(R u30 Z1081 30),Z5812,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2071,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5322,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1276 121),Z6206,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u78 Z2393 78) 126),Z3380⟩,⟨⟨(R Z651 u69 69),Z5466,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1663 1),Z6650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2647,Z3739⟩,⟨⟨Z908,(R Z5627 u96 96),Z908,Z908⟩,⟨Z1893,(R Z6995 u28 28),Z1893,Z1893⟩,(R u126 Z2815 126),Z4275⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,(R u121 Z2123 121),(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),(R Z5346 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z6358,Z1369,Z1369⟩,(R u111 Z2449 111),Z3489⟩,⟨⟨(R u7 Z710 7),Z5504,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),Z6748,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2667,Z3805⟩,⟨⟨(R u84 Z997 84),(R Z5650 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z7192 u28 28),Z1931,Z1931⟩,Z2857,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5230,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z6026,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2226 111),(R u127 (R u111 Z3243 111) 127)⟩,⟨⟨Z486,Z5379,Z486,Z486⟩,⟨(R (R Z1443 u76 76) u96 96),Z6442,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u121 Z2538 121),Z3550⟩,⟨⟨(R u78 Z788 78),Z5557,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1763,(R Z6808 u28 28),Z1763,Z1763⟩,(R u100 (R u84 Z2702 84) 100),Z3839⟩,⟨⟨(R u84 Z1014 84),Z5755,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1977,(R Z7322 u28 28),Z1977,Z1977⟩,Z2897,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4590,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,Z5791,Z1060,Z1060⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z7692 u28 28),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z316 7),Z5285,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1232 u96 96),(R Z6130 u28 28),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2321 u47 47) u61 61),Z3326⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5405,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1590,(R Z6562 u28 28),Z1590,Z1590⟩,Z2610,Z3689⟩,⟨⟨(R u84 Z892 84),(R Z5613 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1856 100),Z6905,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R Z2766 u125 125),Z4223⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z5826,Z1103,Z1103⟩,(R u100 Z2075 100),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),Z5331,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z6254 u28 28),Z1288,Z1288⟩,(R u127 (R u111 Z2430 111) 127),Z3386⟩,⟨⟨(R u78 Z685 78),Z5474,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1692 65),Z6686,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2655,Z3776⟩,⟨⟨(R Z938 u20 20),(R Z5632 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,Z7042,Z1905,Z1905⟩,Z2825,Z4283⟩⟩,⟨⟨⟨Z87,Z5198,Z87,Z87⟩,⟨(R u7 Z1139 7),Z5970,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2131,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z427 65),Z5363,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z6374,Z1375,Z1375⟩,(R u111 Z2484 111),Z3501⟩,⟨⟨(R u7 Z722 7),(R Z5513 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),(R Z6754 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2689 u20 20) u36 36),Z3821⟩,⟨⟨(R u84 Z1001 84),Z5722,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7203,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2862 127),Z4403⟩⟩,⟨⟨⟨Z247,(R Z5239 u96 96),Z247,Z247⟩,⟨(R u71 Z1175 71),Z6050,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2239 u108 108),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨Z531,Z5384,Z531,Z531⟩,⟨Z1487,Z6462,Z1487,Z1487⟩,(R u121 Z2547 121),Z3568⟩,⟨⟨(R u1 Z814 1),Z5570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u36 36),Z6885,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u84 Z2707 84),Z3860⟩,⟨⟨(R u84 Z1018 84),Z5759,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1990 7),Z7439,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2904 u54 54) u64 64),(R Z4459 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4606,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u69 69),Z5799,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2058,(R Z7743 u28 28),Z2058,Z2058⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z321 71),Z5296,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z6162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3353⟩,⟨⟨(R Z621 u14 14),Z5413,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u127 Z1595 127),Z6578,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2619,Z3696⟩,⟨⟨Z899,(R Z5618 u96 96),Z899,Z899⟩,⟨(R (R u100 Z1865 100) u108 108),Z6926,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R Z2771 u125 125),Z4243⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,Z5844,Z1109,Z1109⟩,(R u57 Z2086 57),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z368 71),Z5335,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R Z6310 u28 28),Z1317,Z1317⟩,(R u111 Z2434 111),Z3441⟩,⟨⟨(R u78 Z693 78),Z5481,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1700 65),Z6719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3784⟩,⟨⟨(R u84 Z945 84),(R Z5638 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u69 69),Z7052,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2849 u63 63),Z4299⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5202,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5986,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2171,(R Z3123 u108 108)⟩,⟨⟨Z440,Z5367,Z440,Z440⟩,⟨Z1389,Z6398,Z1389,Z1389⟩,Z2495,Z3519⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5518 u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1749 100),Z6763,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2693,Z3827⟩,⟨⟨(R u84 Z1005 84),Z5740,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1963,Z7226,Z1963,Z1963⟩,(R u127 Z2866 127),(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z5244 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1197,Z6066,Z1197,Z1197⟩,(R u44 Z2248 44),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z541 u76 76),Z5388,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6494 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2556,Z3635⟩,⟨⟨(R u65 Z843 65),Z5584,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),Z6889,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u100 (R u84 Z2711 84) 100),Z3868⟩,⟨⟨(R u84 Z1022 84),Z5769,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2010 71),Z7510,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2925,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5776,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z7589 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2930⟩,⟨⟨(R u78 Z290 78),Z5268,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1209 84),Z6094,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u44 (R u12 Z2258 12) 44),(R u126 Z3302 126)⟩,⟨⟨(R u12 Z548 12),Z5395,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6526,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2584 u58 58),Z3651⟩,⟨⟨(R u65 Z856 65),(R Z5603 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z6894,Z1817,Z1817⟩,(R (R Z2741 u54 54) u61 61),Z4191⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5808,Z1077,Z1077⟩,⟨(R u100 Z2068 100),(R Z7768 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z330 71),Z5308,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R Z6194 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2388 126),Z3375⟩,⟨⟨(R u78 Z632 78),(R Z5436 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1614,Z6626,Z1614,Z1614⟩,Z2635,Z3735⟩,⟨⟨(R u84 Z905 84),(R Z5623 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6980,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u126 Z2809 126),(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4711,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),Z5858,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2117 121),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u1 Z392 1),(R Z5343 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z6342,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u127 (R u111 Z2443 111) 127),Z3449⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5496,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1712,(R Z6738 u28 28),Z1712,Z1712⟩,Z2664,Z3800⟩,⟨⟨Z958,(R Z5644 u96 96),Z958,Z958⟩,⟨Z1924,Z7188,Z1924,Z1924⟩,Z2854,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z5225,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2188 u108 108),(R u126 Z3205 126)⟩,⟨⟨(R u78 Z483 78),Z5375,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1422 84),Z6418,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2512 57),Z3546⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5551,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1754 100),Z6791,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u84 Z2699 84),Z3833⟩,⟨⟨(R u84 Z1011 84),Z5750,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1974,Z7266,Z1974,Z1974⟩,Z2884,(R Z4443 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4578,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,Z5784,Z1054,Z1054⟩,⟨Z2030,(R Z7595 u28 28),Z2030,Z2030⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z309 7),Z5275,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1221 84),Z6114,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3319⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5400,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1553,(R Z6542 u28 28),Z1553,Z1553⟩,Z2605,Z3672⟩,⟨⟨(R Z885 u20 20),(R Z5610 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1850 100),Z6900,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2757,Z4211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4655,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5814,Z1082,Z1082⟩,Z2072,Z3018⟩,⟨⟨(R u71 Z361 71),(R Z5327 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z6214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u78 Z2394 78) 126),Z3382⟩,⟨⟨(R u78 Z679 78),Z5468,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1666 1),Z6666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2649,Z3756⟩,⟨⟨Z909,(R Z5628 u96 96),Z909,Z909⟩,⟨Z1894,(R Z6996 u28 28),Z1894,Z1894⟩,(R u126 Z2816 126),Z4277⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5958,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2125 121),(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),(R Z5347 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z6362 u28 28),Z1370,Z1370⟩,Z2454,Z3491⟩,⟨⟨(R u7 Z713 7),Z5506,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z6749,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2668,Z3806⟩,⟨⟨(R u84 Z998 84),Z5708,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,Z7195,Z1937,Z1937⟩,Z2858,Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5233,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2228 111),(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R Z490 u76 76),Z5380,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1447,Z6446,Z1447,Z1447⟩,(R u121 Z2541 121),Z3551⟩,⟨⟨(R u78 Z799 78),Z5559,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,(R u100 Z2704 100),Z3854⟩,⟨⟨(R u84 Z1015 84),Z5756,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1981 7),Z7337,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2899 u54 54) u64 64),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z5793,Z1064,Z1064⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z7696 u28 28),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z5289,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1235,Z6138,Z1235,Z1235⟩,(R u111 Z2323 111),Z3335⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5406,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1591,(R Z6566 u28 28),Z1591,Z1591⟩,Z2611,Z3690⟩,⟨⟨(R u84 Z894 84),(R Z5614 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1857 100),Z6906,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2767 u125 125),Z4231⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5835,Z1105,Z1105⟩,Z2076,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z365 71),Z5332,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1293 30),Z6294,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u111 Z2431 111),Z3388⟩,⟨⟨(R u78 Z687 78),Z5476,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z6710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2656,Z3778⟩,⟨⟨(R Z940 u20 20),(R Z5633 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,(R Z7043 u28 28),Z1909,Z1909⟩,Z2826,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5199,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2136,Z3119⟩,⟨⟨(R u65 Z428 65),Z5364,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z6378,Z1379,Z1379⟩,(R u111 Z2488 111),Z3505⟩,⟨⟨(R u71 Z733 71),(R Z5514 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),Z6757,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2690 u20 20) u36 36),Z3823⟩,⟨⟨(R u84 Z1002 84),Z5723,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z7204,Z1951,Z1951⟩,Z2863,Z4406⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5240 u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1177,Z6054,Z1177,Z1177⟩,(R u44 Z2243 44),(R u127 Z3255 127)⟩,⟨⟨Z535,Z5385,Z535,Z535⟩,⟨Z1490,Z6466,Z1490,Z1490⟩,(R u121 Z2548 121),Z3609⟩,⟨⟨(R u1 Z817 1),Z5572,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),Z6886,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 (R u84 Z2708 84) 100),Z3861⟩,⟨⟨(R u84 Z1019 84),Z5761,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1993 7),Z7443,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2910,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u69 69),Z5800,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2059,(R Z7752 u28 28),Z2059,Z2059⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z322 71),Z5298,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),Z6166,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 Z2380 126),Z3357⟩,⟨⟨(R Z624 u14 14),Z5415,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u127 Z1597 127),Z6582,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2620,Z3708⟩,⟨⟨(R u84 Z901 84),(R Z5619 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6957,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u126 Z2800 126),Z4246⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4695,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z5845,Z1112,Z1112⟩,(R u57 Z2089 57),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),Z5337,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,Z6318,Z1328,Z1328⟩,(R u127 (R u111 Z2435 111) 127),Z3443⟩,⟨⟨(R u78 Z696 78),Z5488,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z3787⟩,⟨⟨(R u84 Z947 84),(R Z5639 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u69 69),Z7071,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2850 u63 63),Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5990 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2183 u108 108),(R u126 Z3200 126)⟩,⟨⟨(R u12 Z456 12),Z5368,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1390,Z6402,Z1390,Z1390⟩,Z2500,Z3521⟩,⟨⟨(R u71 Z742 71),(R Z5519 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),Z6764,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2695 100),Z3828⟩,⟨⟨(R u84 Z1006 84),Z5741,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1969,Z7227,Z1969,Z1969⟩,(R u127 Z2868 127),(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z285,(R Z5245 u96 96),Z285,Z285⟩,⟨(R (R Z1203 u8 8) u20 20),Z6070,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,(R u44 (R u12 Z2249 12) 44),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z543 u76 76),Z5390,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6502,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2560,Z3642⟩,⟨⟨(R u65 Z845 65),(R Z5598 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1796 100),Z6890,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u100 (R u84 Z2712 84) 100),Z3875⟩,⟨⟨Z1023,Z5770,Z1023,Z1023⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7520,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z2926,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,Z5777,Z1049,Z1049⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7590 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u78 Z291 78),Z5270,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1212,Z6098,Z1212,Z1212⟩,(R u44 (R u12 Z2261 12) 44),(R u126 Z3304 126)⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5397,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6530,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2586 u54 54) u58 58),Z3661⟩,⟨⟨Z859,(R Z5606 u96 96),Z859,Z859⟩,⟨(R u100 Z1845 100),Z6895,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2743 u54 54) u61 61),Z4199⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1078 30),Z5809,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u100 Z2069 100),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z331 71),Z5310,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z6198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 (R u78 Z2390 78) 126),Z3376⟩,⟨⟨(R u78 Z635 78),(R Z5441 u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u30 Z1620 30),Z6630,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2642,Z3737⟩,⟨⟨(R u84 Z906 84),(R Z5625 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z6990,Z1871,Z1871⟩,(R u126 Z2812 126),Z4271⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4714,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),Z5860,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2119 121),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z398 1),(R Z5344 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,(R u127 (R u111 Z2444 111) 127),Z3469⟩,⟨⟨Z705,Z5500,Z705,Z705⟩,⟨Z1718,Z6743,Z1718,Z1718⟩,Z2665,Z3801⟩,⟨⟨Z961,(R Z5645 u96 96),Z961,Z961⟩,⟨Z1925,Z7189,Z1925,Z1925⟩,Z2855,(R Z4370 u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5228,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u71 Z1165 71),Z6010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2189,(R u126 Z3207 126)⟩,⟨⟨(R u78 Z484 78),Z5376,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1429 84),Z6422,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u57 Z2518 57),Z3547⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5552,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1756,Z6794,Z1756,Z1756⟩,(R u100 Z2700 100),Z3835⟩,⟨⟨(R u84 Z1012 84),Z5753,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1975,Z7301,Z1975,Z1975⟩,Z2885,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,Z5786,Z1056,Z1056⟩,⟨Z2044,(R Z7596 u28 28),Z2044,Z2044⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z314 7),Z5278,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,Z6118,Z1224,Z1224⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3321⟩,⟨⟨(R u12 Z557 12),Z5401,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1554,(R Z6546 u28 28),Z1554,Z1554⟩,Z2607,Z3675⟩,⟨⟨(R Z887 u20 20),(R Z5611 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1851 100),Z6902,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2758,Z4215⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1087 30),Z5818,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u100 Z2073 100),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),Z5329,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z6226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 Z2428 111),Z3384⟩,⟨⟨(R u78 Z680 78),Z5471,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1672 1),Z6670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2651,Z3763⟩,⟨⟨Z910,(R Z5629 u96 96),Z910,Z910⟩,⟨Z1900,Z7038,Z1900,Z1900⟩,(R u126 Z2818 126),Z4278⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5195 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5962,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2126 121),Z3071⟩,⟨⟨(R u65 Z422 65),(R Z5349 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z6366,Z1372,Z1372⟩,(R u44 Z2472 44),Z3498⟩,⟨⟨(R u7 Z716 7),(R Z5511 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1738 u36 36),Z6751,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2671,Z3808⟩,⟨⟨(R u84 Z999 84),Z5710,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7200,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2859 127),Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5237 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z6042,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u111 Z2233 111),(R u127 Z3246 127)⟩,⟨⟨(R u12 Z503 12),Z5382,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1461,Z6450,Z1461,Z1461⟩,(R u121 Z2542 121),Z3563⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5564,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1787 u36 36),Z6868,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u84 Z2705 84),Z3858⟩,⟨⟨(R u84 Z1016 84),Z5757,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1984 7),Z7347,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2900 u54 54) u64 64),(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z5794,Z1067,Z1067⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z7739 u28 28),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z319 71),Z5292,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z6142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u111 Z2332 111),Z3351⟩,⟨⟨Z599,Z5409,Z599,Z599⟩,⟨(R u127 Z1592 127),Z6570,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2612,Z3691⟩,⟨⟨Z895,(R Z5615 u96 96),Z895,Z895⟩,⟨(R u100 Z1860 100),Z6916,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2769 u125 125),Z4235⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,Z5840,Z1106,Z1106⟩,Z2080,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),Z5333,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1305 30),Z6298,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u111 Z2432 111),Z3390⟩,⟨⟨(R u78 Z689 78),Z5478,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2657,Z3780⟩,⟨⟨(R Z942 u20 20),(R Z5634 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z7048,Z1911,Z1911⟩,(R Z2847 u63 63),Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2151 44),(R Z3120 u108 108)⟩,⟨⟨(R u65 Z431 65),Z5365,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z6382,Z1384,Z1384⟩,(R u111 Z2489 111),Z3506⟩,⟨⟨(R u71 Z736 71),(R Z5515 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z6759,Z1743,Z1743⟩,(R (R Z2691 u20 20) u36 36),Z3824⟩,⟨⟨(R u84 Z1003 84),Z5736,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1954,Z7214,Z1954,Z1954⟩,Z2864,Z4414⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z5241 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1182,Z6058,Z1182,Z1182⟩,(R u44 Z2245 44),(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z538,Z5386,Z538,Z538⟩,⟨(R (R Z1495 u94 94) u125 125),Z6486,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3613⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6887,Z1791,Z1791⟩,(R u100 Z2709 100),Z3862⟩,⟨⟨(R u84 Z1020 84),Z5766,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1996 7),Z7482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914,(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u69 69),Z5802,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2061 100),(R Z7753 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z327 71),Z5301,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),Z6174,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u126 Z2382 126),Z3359⟩,⟨⟨Z625,Z5429,Z625,Z625⟩,⟨(R u127 Z1598 127),Z6594,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2623,Z3710⟩,⟨⟨(R u84 Z902 84),(R Z5620 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1867 100),(R Z6961 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u126 Z2803 126),Z4255⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z5848,Z1121,Z1121⟩,(R u57 Z2095 57),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),Z5338,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1336 u94 94),Z6322,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u127 (R u111 Z2437 111) 127),Z3445⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5489,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1703 65),Z6733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3793⟩,⟨⟨(R u84 Z948 84),(R Z5640 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u69 69),(R Z7072 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2851 u63 63),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5205,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z5994,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2185 u108 108),(R u126 Z3201 126)⟩,⟨⟨(R u78 Z472 78),Z5371,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,(R Z2506 u108 108),Z3522⟩,⟨⟨(R u71 Z745 71),Z5540,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1751 100),Z6782,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u84 Z2696 84),Z3829⟩,⟨⟨(R u84 Z1007 84),Z5744,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1971,Z7247,Z1971,Z1971⟩,(R u127 Z2869 127),(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5259,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1205 u8 8) u20 20),Z6074,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,(R u44 (R u12 Z2252 12) 44),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z544 u76 76),Z5391,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1499 u125 125),Z6506,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2576,Z3644⟩,⟨⟨(R u65 Z847 65),(R Z5599 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),(R Z6891 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2719,Z3881⟩,⟨⟨Z1032,Z5771,Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z7568 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2927,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26165 ok26165)
