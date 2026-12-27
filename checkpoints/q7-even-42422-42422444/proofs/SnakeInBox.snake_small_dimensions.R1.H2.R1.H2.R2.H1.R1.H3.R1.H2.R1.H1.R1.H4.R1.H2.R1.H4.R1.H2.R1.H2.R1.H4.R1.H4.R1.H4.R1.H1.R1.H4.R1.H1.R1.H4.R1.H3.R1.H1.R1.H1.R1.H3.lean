import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s24217 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117004867103031372) (lf 155653) (lf 155653)) (node (lf 1324114368627269666) (lf 9150666034429723279432) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121510062301325) (lf 6272640659568023879692) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647)) (node (node (lf 614411) (lf 1008900884732313644) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 1117018060370149476) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 936831191771381782) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3490077)) (node (node (lf 14161240211) (lf 125354527146084) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1103483075184492586) (lf 12416622745) (lf 12416622745)) (node (lf 123160269340878) (lf 122052099637296) (lf 123160269340878) (lf 123160269340878)) (lf 3342673)) (node (node (lf 15944730714125) (lf 9150548929844295155764) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 6272631650169745866760) (lf 117111747322053) (lf 117111747322053)) (lf 16040681643) (lf 10201579531))) (node (node (node (lf 1335431) (lf 1080981567373705302) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 8855401042256591503444) (lf 101166211170440) (lf 101166211170440)) (node (lf 778319) (lf 855760900920426508) (lf 778319) (lf 778319)) (lf 1941693)) (node (node (lf 112711552966797) (lf 918834389742878774) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 134699301928968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401623) (lf 7010591495007622332442) (lf 5973401623) (lf 5973401623)) (lf 3178801)) (node (node (lf 99516071190661) (lf 963856090620674076) (lf 99516071190661) (lf 99516071190661)) (node (lf 855787295844221082) (lf 134702523154488) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 999913472794493008) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 121506572181645) (lf 9150422830154240180278) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229559387750466) (lf 855758701897170952) (lf 1468229559387750466) (lf 1468229559387750466)) (lf 15906480301) (lf 1116987273641295883))) (node (node (node (lf 4630618117) (lf 1117015860944044043) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1080981565830021206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 8781397857995132813332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178761)) (node (node (lf 1695889) (lf 1026930676404617288) (lf 1695889) (lf 1695889)) (node (lf 93696104703966975552176150) (lf 1103473178103300116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 855774093315014692) (lf 53332287332425) (lf 53332287332425)) (lf 3326265)) (node (node (lf 1252047977422446610) (lf 9150422824656682041388) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11732696719070564040734) (lf 1103512765488545886) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15906676901) (lf 3424627)) (node (node (lf 1843345) (lf 900822188511789114) (lf 1843345) (lf 1843345)) (node (lf 114912455598217) (lf 666609713886167052) (lf 114912455598217) (lf 114912455598217)) (lf 16175194321) (lf 900819990092513334))) (node (node (node (lf 1237127) (lf 810733705034629148) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 125352782102618) (lf 4228243499) (lf 4228243499)) (node (lf 8855378520966094717072) (lf 936830092259754004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3326223)) (node (node (lf 14026940557) (lf 117657945456726) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 1103475378200330276) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 828753596807315494) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 101715094462601) (lf 1035922480751755308) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 666607517547266056) (lf 15235326147) (lf 15235326147)) (lf 16175128777) (lf 100065759813686)) (node (node (lf 55528894275619) (lf 963880277460566088) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 6051225687487578062860) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 1116994971498381370)))) (node (node (node (node (lf 286731) (lf 116557561413716) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 8265096220299510841420) (lf 12282290339) (lf 12282290339)) (node (lf 8707854109071898132676) (lf 747674509863337996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781975)) (node (node (lf 1663115) (lf 94568201568300) (lf 1663115) (lf 1663115)) (node (lf 12550840499) (lf 1103458883646619656) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 8781650060673777647638) (lf 117112149942421) (lf 117112149942421)) (lf 3227943)) (node (node (lf 46732801187861) (lf 1117024659184746608) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 1103503965905731626) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 909828285704781880) (lf 6510338129) (lf 6510338129)) (lf 3473749)) (node (node (lf 10537361557) (lf 8855446060660679245876) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 7231871349203642138632) (lf 117111747289221) (lf 117111747289221)) (lf 130857723052202) (lf 837755301926486044))) (node (node (node (lf 1597579) (lf 117657073336406) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 8855446078252865290324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 936825694213242892) (lf 14966989007) (lf 14966989007)) (lf 1040505)) (node (node (lf 7527046286980976582794) (lf 1116992773347541046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 1103464381473275916) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254830145746) (lf 828746999737548826) (lf 135254830145746) (lf 135254830145746)) (lf 3326257)) (node (node (lf 117108525670533) (lf 1008892086894460956) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 1103496270666399806) (lf 12685107373) (lf 12685107373)) (lf 1859779) (lf 3391845)) (node (node (lf 6375596059) (lf 8265042165009354391606) (lf 6375596059) (lf 6375596059)) (node (lf 5436416069) (lf 7674755336560062316552) (lf 5436416069) (lf 5436416069)) (lf 13503584177088541343790) (lf 819754097288069172))) (node (node (node (lf 9463472261) (lf 123154631475296) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 8855446079352376918102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132505178595533) (lf 7010591491709087449108) (lf 132505178595533) (lf 132505178595533)) (lf 3293449)) (node (node (lf 1695879) (lf 1008918476918358092) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 1103489670777962516) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210438565960) (lf 828752497295687716) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506491)) (node (node (lf 100615582834835) (lf 9150485875051465343020) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015844192430) (lf 6051162634893771505672) (lf 105015844192430) (lf 105015844192430)) (lf 7449927719) (lf 3449251)) (node (node (lf 2886000675) (lf 9150593969139103825978) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (lf 974931) (lf 100064886997046))) (node (node (node (lf 1188989885118226436) (lf 954848893110747164) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11745452199) (lf 8855464099248444571744) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6272631657866327261206) (lf 1728595) (lf 1728595)) (lf 3326229)) (node (node (lf 1204243) (lf 1117010365533585494) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1103492970386636836) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 882796792335859750) (lf 1826911) (lf 1826911)) (lf 3490121)) (node (node (lf 828746454143238280) (lf 819754096684089396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 675614714117668872) (lf 1613893) (lf 1613893)) (lf 16175112393) (lf 116558434197588)) (node (node (lf 15369281699) (lf 963880279876485192) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 6789095450437302304780) (lf 114912724082885) (lf 114912724082885)) (lf 1108019663920054450) (lf 1035937874518523976)))) (node (node (node (node (lf 548899) (lf 1117009264881107028) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 9150593979034708475980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 765688908372852748) (lf 1695823) (lf 1695823)) (lf 8121147449)) (node (node (lf 81000833945388945089052676) (lf 963869286505037876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 1103473177297993736) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 738675007189975066) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162411)) (node (node (lf 83418980840616371454885892) (lf 774704906270769180) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1414164371814629418) (lf 134703328297008) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305041) (lf 999900278654959672) (lf 15101305041) (lf 15101305041)) (lf 3227993)) (node (node (lf 86322065875085) (lf 9150611980239078457396) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 74772696662024) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941733) (lf 1008892087766876188))) (node (node (node (lf 7158066364012550996100) (lf 131950724382810) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 9150611997831264501844) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 7010456383720266088468) (lf 16040845519) (lf 16040845519)) (lf 991329)) (node (node (lf 647185) (lf 1080966175351767098) (lf 647185) (lf 647185)) (node (lf 9002857884217955877012) (lf 134699570036748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254830145686) (lf 936833390794637338) (lf 135254830145686) (lf 135254830145686)) (lf 3473717)) (node (node (lf 7822122132367603810436) (lf 9150666010240467468316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548445) (lf 134703328460868) (lf 1548445) (lf 1548445)) (lf 195719848542244) (lf 3539301)) (node (node (lf 10537345169) (lf 9150593966940080570422) (lf 10537345169) (lf 10537345169)) (node (lf 5436416009) (lf 8191291192222633558024) (lf 5436416009) (lf 5436416009)) (lf 16040911055) (lf 1080962874132037643))) (node (node (node (lf 10000375941) (lf 125352782102539) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1035945570495938646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 828743701202665492) (lf 132506252353741) (lf 132506252353741)) (lf 3244301)) (node (node (lf 1140957193) (lf 963886878691082324) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 1103483073842315286) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 999889283538681892) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 963853893275631750) (lf 8265096202707324796972) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752224440) (lf 7674476113383164837896) (lf 12752224440) (lf 12752224440)) (lf 16577847527) (lf 3383707)) (node (node (lf 15235063971) (lf 8265060189303468556360) (lf 15235063971) (lf 15235063971)) (node (lf 13893214411) (lf 8781316788803793485836) (lf 13893214411) (lf 13893214411)) (lf 679987) (lf 1116992772475125814))) (node (node (node (lf 13490004101) (lf 1035913686403563548) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 9150621011627589025888) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 747680007421476886) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 10134659219) (lf 10201579610) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 1103475378334548006) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 855777391849898026) (lf 69825364451415) (lf 69825364451415)) (lf 3293515)) (node (node (lf 85231410240267290920763402) (lf 900818889976905780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 675614716802023432) (lf 55531042086981) (lf 55531042086981)) (lf 2040049) (lf 10201686106)) (node (node (lf 15369347237) (lf 8412724213885960978504) (lf 15369347237) (lf 15369347237)) (node (lf 121509793849541) (lf 693631314334793740) (lf 121509793849541) (lf 121509793849541)) (lf 2007221) (lf 109960223506504)))) (node (node (node (node (lf 1204357) (lf 117656804606038) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 9150666036628746534988) (lf 1368201) (lf 1368201)) (node (lf 7449747535) (lf 999876089398820876) (lf 7449747535) (lf 7449747535)) (lf 2007277)) (node (node (lf 112711552868493) (lf 1080962876816883764) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1103486371437723656) (lf 1482805) (lf 1482805)) (node (lf 5973401683) (lf 765696602269892634) (lf 5973401683) (lf 5973401683)) (lf 3440941)) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559979) (lf 1103486374658949176) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024067) (lf 8191291225207982391364) (lf 6913024067) (lf 6913024067)) (lf 3440987)) (node (node (lf 14832345237) (lf 1035926878798266420) (lf 14832345237) (lf 14832345237)) (node (lf 8412670172896167501956) (lf 7674674271766769500168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175177933) (lf 85771236130844))) (node (node (node (lf 2483101701) (lf 9329164378) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9150666041026793046100) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 6789140490831622602772) (lf 44535388905489) (lf 44535388905489)) (lf 3195139)) (node (node (lf 9961593105864873607178) (lf 954873082366558280) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 34638441930775) (lf 1103496267310956556) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 6789149506826970382372) (lf 66526426882133) (lf 66526426882133)) (lf 3211577)) (node (node (lf 7822230220957885309060) (lf 9150395803058917769260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 134704133767248) (lf 1564735) (lf 1564735)) (lf 15369789637) (lf 3309935)) (node (node (lf 1843357) (lf 8855473083357955145782) (lf 1843357) (lf 1843357)) (node (lf 48933166948361) (lf 5682263784414951669772) (lf 48933166948361) (lf 48933166948361)) (lf 7584211025) (lf 1116991672963498036))) (node (node (node (lf 13221666949) (lf 131950724497520) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1080987063388209242) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 7674728321559367811092) (lf 123709085524113) (lf 123709085524113)) (lf 3211535)) (node (node (lf 5435957257) (lf 1035944472729141332) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1103483074110750746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 7010591501604692099110) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195205)) (node (node (lf 10268893333) (lf 8855446056262632734764) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 6124985639985762959368) (lf 614467) (lf 614467)) (lf 135805726941351) (lf 85772108652572)) (node (node (lf 12013887651) (lf 8265096218100487585864) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 675616913140924428) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 1008908580441292858))) (node (node (node (lf 7379382255801213173892) (lf 819749700382408748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11216124826914795126800) (lf 1117015861346893920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 8191210135125922136086) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 10403111059) (lf 1117015863091724384) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297241) (lf 1103489671985922086) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025162959) (lf 936856480001851440) (lf 123710025162959) (lf 123710025162959)) (lf 3539277)) (node (node (lf 102265051635850) (lf 8265096207105371308084) (lf 102265051635850) (lf 102265051635850)) (node (lf 117111478853827) (lf 6789095448238279049224) (lf 117111478853827) (lf 117111478853827)) (lf 16040960171) (lf 131951597019248)) (node (node (lf 125905692565637) (lf 9150611991234194735176) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 7231862344203410636812) (lf 130305886871693) (lf 130305886871693)) (lf 8121147447) (lf 1026932871938015243))))) (node (node (node (node (node (lf 286725) (lf 112158642372619) (lf 286725) (lf 286725)) (node (lf 1324114369164197927) (lf 1080973870188331080) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 130306155323533) (lf 6789149493632830849036) (lf 130306155323533) (lf 130306155323533)) (lf 16712130791)) (node (node (lf 1155211) (lf 1026915283241828396) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 1080990362862747750) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522515988) (lf 8191291199919214952470) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 1080990364607578214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280857) (lf 1103489672254357546) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967029966) (lf 8191210153817619808312) (lf 14967029966) (lf 14967029966)) (lf 3375445)) (node (node (lf 156132597514260) (lf 963869284760207412) (lf 156132597514260) (lf 156132597514260)) (node (lf 112713432342661) (lf 738665108900970504) (lf 112713432342661) (lf 112713432342661)) (lf 15235375275) (lf 10201686142))) (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9150548947436481200212) (lf 1400875) (lf 1400875)) (node (lf 909391) (lf 7674728317161321299980) (lf 909391) (lf 909391)) (lf 1810621)) (node (node (lf 6346382602072256233604) (lf 963870386016665654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112755220) (lf 1103503963624030216) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6376054807) (lf 7231952423892539605018) (lf 6376054807) (lf 6376054807)) (lf 3211569)) (node (node (lf 117108257235077) (lf 8486511165991677591580) (lf 117108257235077) (lf 117108257235077)) (node (lf 846779546229620890) (lf 1103503966845255736) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892579) (lf 8781650092559614853200) (lf 1892579) (lf 1892579)) (lf 3342687)) (node (node (lf 8117414155484147122316) (lf 7822320307239519846454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229559387799624) (lf 7674728314962298044424) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 1957999) (lf 1116987274916986924))) (node (node (node (lf 2483200005) (lf 1117015862219309152) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 1117010363385856086) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 7231889370199221420052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211529)) (node (node (lf 1433739) (lf 1080973871933161544) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 134700106907668) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 936838887815643172) (lf 66526963769429) (lf 66526963769429)) (lf 3359035)) (node (node (lf 1252047979033059346) (lf 837764097147093036) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12819325111) (lf 5460866824533992112136) (lf 12819325111) (lf 12819325111)) (lf 15369543845) (lf 3539315)) (node (node (lf 123155772539024) (lf 7822338323837052616762) (lf 123155772539024) (lf 123155772539024)) (node (lf 13490495625) (lf 6789068428839538032652) (lf 13490495625) (lf 13490495625)) (lf 16175177937) (lf 954863185621057590))) (node (node (node (lf 1368199) (lf 819740904289386524) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 131949851967578) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 999880487445659668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3178773)) (node (node (lf 1187977) (lf 1008923974476496982) (lf 1187977) (lf 1187977)) (node (lf 171527639580724) (lf 134701180649508) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832803997) (lf 8191183122324250886182) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 10268876937) (lf 9150666019036560490540) (lf 10268876937) (lf 10268876937)) (node (lf 14161633475) (lf 8191020976244990836744) (lf 14161633475) (lf 14161633475)) (lf 1974503) (lf 102264783069242)) (node (node (lf 55528894341157) (lf 8265105225299742343240) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 6125012663782550487052) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 102263910547514)))) (node (node (node (node (lf 548875) (lf 1008922873824018516) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 9150539935839179931724) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132620) (lf 8191102043237306908684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781943)) (node (node (lf 1155085) (lf 837768496938434612) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1103463281693196296) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 6272631660065350516762) (lf 121510330671253) (lf 121510330671253)) (lf 3260711)) (node (node (lf 10182836931262867980292) (lf 131951596912752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622809) (lf 1103512761998884906) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 8191264197013148352568) (lf 123710025212113) (lf 123710025212113)) (lf 3490133)) (node (node (lf 10537361549) (lf 9150593965840568942644) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 7674593206973476683784) (lf 125907840311429) (lf 125907840311429)) (lf 129757540335786) (lf 918820095219302428))) (node (node (node (lf 1335443) (lf 123151745499147) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 9150593983432754987092) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 999876089399148556) (lf 16040730831) (lf 16040730831)) (lf 1040497)) (node (node (lf 7527046286980775231620) (lf 100065759707190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 1103472078054785036) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060220809366) (lf 8191183115727181119514) (lf 122060220809366) (lf 122060220809366)) (lf 3375413)) (node (node (lf 117110136348821) (lf 9150611967044938924060) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107357) (lf 134702925807678) (lf 12685107357) (lf 12685107357)) (lf 1859747) (lf 3424613)) (node (node (lf 4228112407) (lf 9150485880549023481910) (lf 4228112407) (lf 4228112407)) (node (lf 5973286981) (lf 909801897425715208) (lf 5973286981) (lf 5973286981)) (lf 16175194343) (lf 837768496066019380))) (node (node (node (lf 10000343173) (lf 1080989262411497483) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 9150593984532266614870) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085573321) (lf 7231952420594004721684) (lf 123709085573321) (lf 123709085573321)) (lf 3326217)) (node (node (lf 1695919) (lf 1026932875427872844) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 1103496267847827476) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498068) (lf 7674728330355460833316) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3522875)) (node (node (lf 118209782161559) (lf 900814491930394668) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 6124949611188743929864) (lf 1564861) (lf 1564861)) (lf 13208400242012121219110) (lf 3187075)) (node (node (lf 11208532131) (lf 1008908579568877626) (lf 11208532131) (lf 11208532131)) (node (lf 50033081278531) (lf 7674512144379207122956) (lf 50033081278531) (lf 50033081278531)) (lf 974899) (lf 1008906381418037302))) (node (node (node (lf 145140366778372) (lf 963856092365504540) (lf 145140366778372) (lf 145140366778372)) (node (lf 12819226795) (lf 9150612004428334268512) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 738672805482364950) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 1543675923) (lf 117657945751638) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 1103496268921569316) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 936839987864404006) (lf 53332690034775) (lf 53332690034775)) (lf 3162443)) (node (node (lf 1269787) (lf 7822320306140008218676) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 6789077433839769534472) (lf 46734412161093) (lf 46734412161093)) (lf 1974501) (lf 116558433779723)) (node (node (lf 125906229436579) (lf 1008916274136957000) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301387) (lf 7010456379322219577356) (lf 121510062301387) (lf 121510062301387)) (lf 2040053) (lf 1080973870792310856)))) (node (node (node (node (lf 9518817198302440800260) (lf 1117009263874179083) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12416508069) (lf 1008918475173527628) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 855760899175481356) (lf 5436465227) (lf 5436465227)) (lf 8120901689)) (node (node (lf 81000834017446539126980612) (lf 98966247784500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1103475376321282056) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 6272640667264605274138) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195179)) (node (node (lf 99516071190675) (lf 9150395794262824747036) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414164371814629402) (lf 134704133701680) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958095056) (lf 1071957873766629432) (lf 123709958095056) (lf 123709958095056)) (lf 3277145)) (node (node (lf 103914386186389) (lf 1026919679543509044) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 7010591485112017682440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941709) (lf 1116978478555529244))) (node (node (node (lf 1089541) (lf 136348502523994) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 1026937271729553492) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 693635712381304852) (lf 1712209) (lf 1712209)) (lf 925793)) (node (node (lf 385055) (lf 1116994972370796602) (lf 385055) (lf 385055)) (node (lf 9002857885867424645268) (lf 1103483073171226636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 8191291202118238208026) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522869)) (node (node (lf 7822230220957885309074) (lf 1080949680932519964) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 1103512763743715396) (lf 12685058221) (lf 12685058221)) (lf 1603336999258325028) (lf 3359079)) (node (node (lf 1286297) (lf 1008906380545622070) (lf 1286297) (lf 1286297)) (node (lf 5973286921) (lf 999873890375893000) (lf 5973286921) (lf 5973286921)) (lf 16040911023) (lf 1080962875944468532))) (node (node (node (lf 11074117765) (lf 1117019160754192486) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1080981566769725526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556881) (lf 8781478922788425629716) (lf 123709085556881) (lf 123709085556881)) (lf 3293453)) (node (node (lf 3288473613) (lf 116558433828948) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 134700241453078) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 765703199339659302) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 9150539918246993887276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 630578720528236552) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 10201653259)) (node (node (lf 11476983971) (lf 9150503904843137646664) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 5682272791614206427148) (lf 13758980291) (lf 13758980291)) (lf 1666396739890462770) (lf 100064887291958))) (node (node (node (lf 10268844169) (lf 1080949682677350428) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 1035951068054077536) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 765694403246637078) (lf 14430150867) (lf 14430150867)) (lf 3293463)) (node (node (lf 10403094675) (lf 1026943870544150624) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 134701314867238) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 93464394334250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 7822338320538517733428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 8191029983444245594120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1974473) (lf 123155503964256)) (node (node (lf 12148056197) (lf 8855446071655795523656) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871749) (lf 8191048000041778364428) (lf 130305886871749) (lf 130305886871749)) (lf 8523817079) (lf 112156226453515)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 1515685) (lf 1080976069211586636) (lf 1515685) (lf 1515685)) (node (lf 647243) (lf 7010591487311040937996) (lf 647243) (lf 647243)) (lf 2007261)) (node (node (lf 95118293049477) (lf 1116991673835913268) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 1103489669972656136) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376071255) (lf 6789167515727921758234) (lf 6376071255) (lf 6376071255)) (lf 3457325)) (node (node (lf 117110136283283) (lf 8265105201110486532124) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 1103489673193881656) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024035) (lf 999906875724726340) (lf 6913024035) (lf 6913024035)) (lf 3490139)) (node (node (lf 12684861581) (lf 9150666023434607001652) (lf 12684861581) (lf 12684861581)) (node (lf 6912925769) (lf 828737104132898824) (lf 6912925769) (lf 6912925769)) (lf 16175177901) (lf 1008900880973791243))) (node (node (node (lf 4630585349) (lf 1026943867054456843) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1080980467258097748) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 6789149498030877360148) (lf 62128917192781) (lf 62128917192781)) (lf 3227907)) (node (node (lf 1187979) (lf 963880281621315656) (lf 1187979) (lf 1187979)) (node (lf 31339772698647) (lf 134699570364428) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 7010528450110397169700) (lf 53332287348809) (lf 53332287348809)) (lf 3227961)) (node (node (lf 1237015) (lf 810742499382820908) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1103512764549021776) (lf 69823216705591) (lf 69823216705591)) (lf 15369789605) (lf 3482023)) (node (node (lf 1253521) (lf 1035927978309894198) (lf 1253521) (lf 1253521)) (node (lf 48933703852041) (lf 6051198665889813790732) (lf 48933703852041) (lf 48933703852041)) (lf 62129856716849) (lf 98964502642699))) (node (node (node (lf 13221798021) (lf 136348502573176) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1117015860944044122) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 882786896731209748) (lf 132506252353681) (lf 132506252353681)) (lf 3244303)) (node (node (lf 5436219409) (lf 1080980469002928212) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1103496268250480666) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 7231952430489609371686) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 84122774184073) (lf 9150593961442522431532) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 6789068426640514777096) (lf 680003) (lf 680003)) (lf 1108016365720846502) (lf 94568201642028)) (node (node (lf 15235113123) (lf 8412670170690432434248) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 7674521151578461880332) (lf 44535388921925) (lf 44535388921925)) (lf 2007219) (lf 1080966174479351866))) (node (node (node (lf 106507) (lf 900814493675225132) (lf 106507) (lf 106507)) (node (lf 1369155862660497424) (lf 9150621013826612281444) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134419) (lf 7674728322658879438870) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 12013723795) (lf 123155503890528) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 1103496269055787046) (lf 1515701) (lf 1515701)) (node (lf 123160269340878) (lf 107758045659184) (lf 123160269340878) (lf 123160269340878)) (lf 3178833)) (node (node (lf 837755303000948874) (lf 9150539922645040398388) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289283) (lf 7010456377123196321800) (lf 117111747289283) (lf 117111747289283)) (lf 15906463915) (lf 136349643497592)) (node (node (lf 8412526040113556504708) (lf 1026930674659786824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 7674584201973245181964) (lf 121510062301381) (lf 121510062301381)) (lf 8523800663) (lf 1080976068271767563))))) (node (node (node (node (node (lf 548869) (lf 112159515197516) (lf 548869) (lf 548869)) (node (lf 10847144912193109418018) (lf 1117002667207360584) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121509793800333) (lf 7231871351402665394188) (lf 121509793800333) (lf 121509793800333)) (lf 16712130775)) (node (node (lf 1269899) (lf 1080958478770372652) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1117019159881777254) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 999881586957287446) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162407)) (node (node (lf 1220629) (lf 1117019161626607718) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 1103492970789290026) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 7674728341350577111096) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 1116991671688183860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 738665111585325064) (lf 117111478853765) (lf 117111478853765)) (lf 130857723248842) (lf 819740903148535836))) (node (node (node (lf 1204363) (lf 1117010364661170262) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 963886876946251860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 882782498684698636) (lf 7449862223) (lf 7449862223)) (lf 134156258083004)) (node (node (lf 7526974222789667537028) (lf 100065759412278) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 1103512759717183496) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 7453313352777456877594) (lf 122609976631447) (lf 122609976631447)) (lf 3244337)) (node (node (lf 117110136316053) (lf 8855446047466539712540) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548475) (lf 1103512762938409016) (lf 1548475) (lf 1548475)) (node (lf 15504007363) (lf 1071978764487606360) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 2080595991) (lf 7896107283534492270646) (lf 2080595991) (lf 2080595991)) (node (lf 1468229559387799618) (lf 882780299661443080) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 69826572574823) (lf 94566456066059))) (node (node (node (lf 4630683653) (lf 123154363039840) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 117656200626262) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 828743699055116308) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3227913)) (node (node (lf 1695883) (lf 1117002668952191048) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1103483073708097556) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 90165859450916) (lf 66526426865737) (lf 66526426865737)) (lf 3440955)) (node (node (lf 1252047979033116695) (lf 7822320301741961707564) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 5534653800828964536328) (lf 12819325103) (lf 12819325103)) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 2617548835) (lf 9150503897146556252218) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 7010429357724455305228) (lf 14027399305) (lf 14027399305)) (lf 132507124990160) (lf 954863185889493046))) (node (node (node (lf 145136608681988) (lf 837755302798901276) (lf 145136608681988) (lf 145136608681988)) (node (lf 4228243495) (lf 136347898544218) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 6272586621870053474326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195157)) (node (node (lf 14026940553) (lf 1035945572240769110) (lf 14026940553) (lf 14026940553)) (node (lf 171531867463734) (lf 1103483074781839396) (lf 171531867463734) (lf 171531867463734)) (node (lf 14832738461) (lf 8781478932684030279718) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 12416393365) (lf 1080958477025542188) (lf 12416393365) (lf 12416393365)) (node (lf 15235375299) (lf 8781316786604770230280) (lf 15235375299) (lf 15235375299)) (lf 2040039) (lf 109961364430920)) (node (node (lf 11611185315) (lf 8855401035659521736776) (lf 11611185315) (lf 11611185315)) (node (lf 1495237412451287052) (lf 6272586616372495335436) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 963880280480464968)))) (node (node (node (node (lf 286739) (lf 1008922871206674443) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 8265105227498765598796) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 6789167508031340363788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577650871)) (node (node (lf 42334217805837) (lf 900818891721736244) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1103464381204840456) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 738675004505620506) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3309863)) (node (node (lf 10182981046450943836164) (lf 136349643423864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 134702522892336) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 936849883469054008) (lf 15101321437) (lf 15101321437)) (lf 3539285)) (node (node (lf 12684861595) (lf 1008905281033994292) (lf 12684861595) (lf 12684861595)) (node (lf 125908377182341) (lf 747672310840082440) (lf 125908377182341) (lf 125908377182341)) (lf 130857051963562) (lf 963856091224653852))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1008922873220038740) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 675621313871790100) (lf 14966972619) (lf 14966972619)) (lf 1040481)) (node (node (lf 253969) (lf 954865385785163834) (lf 253969) (lf 253969)) (node (lf 9002857885867424759972) (lf 1103473177566429196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 855768597501820954) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391797)) (node (node (lf 117110136283269) (lf 1026906485403975708) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548469) (lf 1103503967247908926) (lf 1548469) (lf 1548469)) (lf 1876069) (lf 3457381)) (node (node (lf 6375596055) (lf 9150539923744552026166) (lf 6375596055) (lf 6375596055)) (node (lf 4899512329) (lf 8191264170624869285896) (lf 4899512329) (lf 4899512329)) (lf 16175194319) (lf 963869285364187188))) (node (node (node (lf 11074084997) (lf 1117018059967332363) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1008923972731666518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 7453313349478921994260) (lf 132506252353743) (lf 132506252353743)) (lf 3178765)) (node (node (lf 927837190414745734) (lf 1080976070956417100) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015642742935) (lf 134700107235348) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457864) (lf 882795692824231972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3162431)) (node (node (lf 118209782145171) (lf 7822338316140471222316) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564857) (lf 6272523563778688778248) (lf 1564857) (lf 1564857)) (lf 16040911075) (lf 3219847)) (node (node (lf 11476967587) (lf 1080966173606936634) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 666609716570521612) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811091) (lf 1035927978913873974))) (node (node (node (lf 145140366835721) (lf 85772108251164) (lf 145140366835721) (lf 145140366835721)) (node (lf 16040452267) (lf 1026943868799320160) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 738672808166719510) (lf 6107603027) (lf 6107603027)) (lf 3211543)) (node (node (lf 1812111379) (lf 123155503644762) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 134701180977188) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701915) (lf 8191291208715307974694) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 50031738724379) (lf 8265042163909842763828) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 7231799291609604079624) (lf 55530505183301) (lf 55530505183301)) (lf 2040037) (lf 116558434230356)) (node (node (lf 12148121765) (lf 1117002666804461640) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323595) (lf 7453178237092054122508) (lf 130306155323595) (lf 130306155323595)) (lf 2007269) (lf 1080973871060746312)))) (node (node (node (node (lf 1106053) (lf 1117009265149542484) (lf 1106053) (lf 1106053)) (node (lf 1368229) (lf 9150611993433217990732) (lf 1368229) (lf 1368229)) (node (lf 663631) (lf 936825693676109836) (lf 663631) (lf 663631)) (lf 1693419988264353848)) (node (node (lf 95117487743109) (lf 1026919681288339508) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824099) (lf 134699301601288) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653250196) (lf 6789149501329412243482) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244331)) (node (node (lf 117108257235091) (lf 9150485866255372320796) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414164371814563866) (lf 16442392624) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 936853182003937342) (lf 1859683) (lf 1859683)) (lf 3342681)) (node (node (lf 10537312397) (lf 8855473082258443518004) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 7231952413996934955016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941677) (lf 1116978477548142603))) (node (node (node (lf 872488965) (lf 136347495645195) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 9150621005030519259220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 6272631656766815633428) (lf 53331750395977) (lf 53331750395977)) (lf 3162371)) (node (node (lf 647199) (lf 102264782962746) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1103486371706159116) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 999883785980543002) (lf 53332287348821) (lf 53332287348821)) (lf 3408183)) (node (node (lf 7822230218758660702340) (lf 1116978477951549468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 134703731114058) (lf 12685058205) (lf 12685058205)) (lf 1603336999258325028) (lf 3162479)) (node (node (lf 15100780697) (lf 8855464076158700388406) (lf 15100780697) (lf 15100780697)) (node (lf 48933703852101) (lf 1071931485487562760) (lf 48933703852101) (lf 48933703852101)) (lf 1080995317645164718) (lf 1116991672695062580))) (node (node (node (lf 13221601413) (lf 1117024658312331376) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1117010363788755030) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 855765298966937620) (lf 132505178579089) (lf 132505178579089)) (lf 3326221)) (node (node (lf 5435957261) (lf 1008922874964869204) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1103503964563554326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 6789167522324991524902) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 963870386017198214) (lf 954857687458938924) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 565315) (lf 8190984947447971807240) (lf 565315) (lf 565315)) (lf 16577781927) (lf 100064618266635)) (node (node (lf 12013854883) (lf 918844283602698312) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 6051207673089068548108) (lf 13893198019) (lf 13893198019)) (lf 2023669) (lf 954865384912748602))) (node (node (node (lf 13490069641) (lf 1116978479696379932) (lf 13490069641) (lf 13490069641)) (node (lf 1369121227842879504) (lf 9150666047623862812768) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 82469278056470) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 12013707411) (lf 1035951069798908000) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 1103483074916057126) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424395685918) (lf 828755795830571050) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 9150503893848021368884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 8781325793804024987656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2040009) (lf 123155503997024)) (node (node (lf 15369412773) (lf 9150593976835685220424) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 6789140486433576091660) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 112159514902604)))) (node (node (node (node (lf 1597573) (lf 1008923973604081750) (lf 1597573) (lf 1597573)) (node (lf 1351817) (lf 1117004866230616140) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 828739303156154380) (lf 6375989323) (lf 6375989323)) (lf 2007229)) (node (node (lf 112710479093893) (lf 98966248079412) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112869924) (lf 1103492968507588616) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 7010528444612839030810) (lf 52232775720983) (lf 52232775720983)) (lf 3506477)) (node (node (lf 99516339658901) (lf 8855401011470265925660) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911211163) (lf 1103492971728814136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 8191291228506517274698) (lf 1876195) (lf 1876195)) (lf 3539291)) (node (node (lf 14832345229) (lf 1080962875072053300) (lf 14832345229) (lf 14832345229)) (node (lf 1468220762757857346) (lf 8191183105831576469512) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 15906676941) (lf 1008900883859898412))) (node (node (node (lf 1409392645) (lf 1035951068658057312) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 1117009264277127252) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 7231871355800711905300) (lf 62128917192777) (lf 62128917192777)) (lf 3318163)) (node (node (lf 1187975) (lf 109961364062280) (lf 1187975) (lf 1187975)) (node (lf 34638307680295) (lf 1103464382010146836) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 7674611236765148987428) (lf 66526963769431) (lf 66526963769431)) (lf 3277113)) (node (node (lf 47832447049751) (lf 8412535047308448284716) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732412989545260630046) (lf 134705073340504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 125909316706469) (lf 3359091)) (node (node (lf 15100747921) (lf 9150666024534118629430) (lf 15100747921) (lf 15100747921)) (node (lf 12101460473106039078920) (lf 6124985642184786214924) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 7583965233) (lf 98965375664180))) (node (node (node (lf 7231862348606289805445) (lf 136347898544139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 123153758814298) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966728) (lf 8781532965983954173972) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3260687)) (node (node (lf 9731940489) (lf 1117009266021957716) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1103503964831989786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 7453313359374526644262) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 10268893321) (lf 1008900882987483180) (lf 10268893321) (lf 10268893321)) (node (lf 13624713411) (lf 7231790284410349322248) (lf 13624713411) (lf 13624713411)) (lf 16175128805) (lf 94568201674796)) (node (node (lf 8338730055520019054755) (lf 9150539933640156676168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 675616915825278988) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 1116994971229945914))) (node (node (node (lf 221195) (lf 954857689203769388) (lf 221195) (lf 221195)) (node (lf 1369155862660481040) (lf 9150666049822886068324) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1744981) (lf 882787996242837526) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 14161207443) (lf 1080989265095950436) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 134701315194918) (lf 12416622745) (lf 12416622745)) (node (lf 15034212566) (lf 114355115524144) (lf 15034212566) (lf 15034212566)) (lf 3211601)) (node (node (lf 102264984453258) (lf 954862085505450036) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840311491) (lf 7674539163777948139528) (lf 125907840311491) (lf 125907840311491)) (lf 16040878283) (lf 136349643530360)) (node (node (lf 56628540203047) (lf 9150620998433449492552) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 738667310608580620) (lf 130306155323589) (lf 130306155323589)) (lf 8523800631) (lf 1080976070084001868))))) (node (node (node (node (node (lf 155659) (lf 963886877550231636) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 7896161338824648720460) (lf 11745419427) (lf 11745419427)) (node (lf 130305886822541) (lf 7674593209172499939340) (lf 130305886822541) (lf 130305886822541)) (lf 16712130743)) (node (node (lf 1400971) (lf 1116987275789402156) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 1117024657439916144) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 1071939182068957206) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211559)) (node (node (lf 46731190509573) (lf 126454038773862) (lf 46731190509573) (lf 46731190509573)) (node (lf 2039993) (lf 1103496269324222506) (lf 2039993) (lf 2039993)) (node (lf 53332690018385) (lf 882806687940509752) (lf 53332690018385) (lf 53332690018385)) (lf 3424597)) (node (node (lf 156132597465100) (lf 98964502954036) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377247941) (lf 6789149491433807593480) (lf 125908377247941) (lf 125908377247941)) (lf 130857723248810) (lf 819740903416971292))) (node (node (node (lf 1335435) (lf 117656200593419) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 8412724220483030745172) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 7674755338759085572108) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 7527046280383705464964) (lf 1026920780799967286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 1103463281961631756) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 7674674281662374150170) (lf 135804653068439) (lf 135804653068439)) (lf 3309873)) (node (node (lf 99516339626117) (lf 9150593952646429409308) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685107381) (lf 1103489673596534846) (lf 12685107381) (lf 12685107381)) (lf 15504007331) (lf 3375461)) (node (node (lf 4228112411) (lf 900819987072614454) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 8191237149027105013768) (lf 1646665) (lf 1646665)) (lf 13503521126143398363182) (lf 94567329153068))) (node (node (node (lf 4630814725) (lf 123153758814219) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 8412724221582542372950) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 882786895388868628) (lf 123709085573325) (lf 123709085573325)) (lf 3260681)) (node (node (lf 1433735) (lf 109961364357192) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1103486372243030036) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 7674674287159932289060) (lf 66526963769417) (lf 66526963769417)) (lf 3473723)) (node (node (lf 10256777044239291965458) (lf 8265042159511796252716) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819292335) (lf 5682227753418909384712) (lf 12819292335) (lf 12819292335)) (lf 1892455) (lf 3408249)) (node (node (lf 2885984291) (lf 8855446063959214129210) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 7231790286609372577804) (lf 114362699776136) (lf 114362699776136)) (lf 974947) (lf 963870385144250422))) (node (node (node (lf 1188989885118226436) (lf 900805697582202908) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449468967) (lf 8486529217773582450784) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609772716176) (lf 8191048005539336503318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3227925)) (node (node (lf 1712273) (lf 1080981568514555990) (lf 1712273) (lf 1712273)) (node (lf 171531867463732) (lf 1103489671851704356) (lf 171531867463732) (lf 171531867463732)) (node (lf 1008927826794610844) (lf 8191210143922015158310) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342663)) (node (node (lf 12416393353) (lf 1116987274044571692) (lf 12416393353) (lf 12416393353)) (node (lf 1017928978064244931) (lf 6272568599774962565128) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1892553) (lf 109961364463688)) (node (node (lf 12148056227) (lf 9150548940839411433544) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920055308) (lf 693631311650439180) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 1008916276754251848)))) (node (node (node (node (lf 548883) (lf 1008922874092453972) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 9150548943038434689100) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898083468) (lf 7010528436916257636364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2039929)) (node (node (lf 80999653353768227677749252) (lf 954862087250280500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 1103472077786349576) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 6789140494130157486106) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326247)) (node (node (lf 10182981059645083369476) (lf 9150359765465805717532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576050203) (lf 134702925594672) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 8191291218610912624696) (lf 15101321425) (lf 15101321425)) (lf 3178841)) (node (node (lf 14832345243) (lf 8855464075059188760628) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172896167502018) (lf 765686706665242632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974509) (lf 85771235835932))) (node (node (node (lf 1597603) (lf 131948912263179) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 8486529211176512684116) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 6789095454835348815892) (lf 16040714443) (lf 16040714443)) (lf 991345)) (node (node (lf 385041) (lf 963872585039921210) (lf 385041) (lf 385041)) (node (lf 9002857885867424759956) (lf 1103475376589717516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 882790195266093082) (lf 135254360342678) (lf 135254360342678)) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 1035913684658733084) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548461) (lf 1103496271069052996) (lf 1548461) (lf 1548461)) (lf 195719848542276) (lf 3506533)) (node (node (lf 6375858207) (lf 8855401025763917086774) (lf 6375858207) (lf 6375858207)) (node (lf 5973352521) (lf 936823495189987336) (lf 5973352521) (lf 5973352521)) (lf 16175194287) (lf 1008905281906409524))) (node (node (node (lf 13221568645) (lf 1117018061242564708) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 1026938371241181270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 7674674278363839266836) (lf 123709085556937) (lf 123709085556937)) (lf 3195149)) (node (node (lf 1187857) (lf 1117004867975446604) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 134700241125398) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498056) (lf 936838888352776228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3277119)) (node (node (lf 819738705199775878) (lf 918828890439909420) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548473) (lf 630578717843881992) (lf 1548473) (lf 1548473)) (lf 15504007335) (lf 3416479)) (node (node (lf 12013838499) (lf 1116994970625966138) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 8191020978444014092300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 811059) (lf 1116992771199516683))) (node (node (node (lf 10268778629) (lf 1026906487148806172) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 8855473106447699329120) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 6789149499130388987926) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 1812127763) (lf 136349643374682) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 1103503965503078436) (lf 1515703) (lf 1515703)) (node (lf 69825498701911) (lf 999890383050309670) (lf 69825498701911) (lf 69825498701911)) (lf 3244363)) (node (node (lf 50031738740763) (lf 9150485879449511854132) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 7674521149379438624776) (lf 55531042054213) (lf 55531042054213)) (lf 1876169) (lf 117657945825366)) (node (node (lf 11611185285) (lf 109959619231816) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 7674539165976971395084) (lf 114912724082829) (lf 114912724082829)) (lf 2007253) (lf 1117002668079775816)))) (node (node (node (node (lf 1138821) (lf 116557293273172) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 1035940072937799756) (lf 1515687) (lf 1515687)) (node (lf 6376005711) (lf 76971719917580) (lf 6376005711) (lf 6376005711)) (lf 136905708437688)) (node (node (lf 95118293082253) (lf 1035926880543096884) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824083) (lf 1103483072902791176) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8191102050933888303130) (lf 1761367) (lf 1761367)) (lf 3375405)) (node (node (lf 99516339626131) (lf 900805695837372444) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414162721943142426) (lf 134705073340464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 936856480538820676) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 12684861589) (lf 9150620987438333214772) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172895966150788) (lf 7453313342881852227592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177957) (lf 1116978478823964700))) (node (node (node (lf 1409359877) (lf 136348770959450) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1035944470984310868) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 738671705970737172) (lf 62127843418185) (lf 62127843418185)) (lf 3187075)) (node (node (lf 647215) (lf 918844285347528776) (lf 647215) (lf 647215)) (node (lf 34638441930791) (lf 1103489670241091596) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 6272640672762163413028) (lf 48934106603593) (lf 48934106603593)) (lf 3178809)) (node (node (lf 7822230220957683957892) (lf 8412526040109193527340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 1103503968053215306) (lf 12684992669) (lf 12684992669)) (lf 195719848296484) (lf 3285391)) (node (node (lf 1286289) (lf 9150611981338590085174) (lf 1286289) (lf 1286289)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (lf 1974385) (lf 1116991671687872523))) (node (node (node (lf 11074183301) (lf 131950456062064) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1026943867054456922) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353737) (lf 7453367392674450538516) (lf 132506252353737) (lf 132506252353737)) (lf 3162383)) (node (node (lf 3288473609) (lf 1026937273474383956) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 134700509560858) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 828753594659766310) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178821)) (node (node (lf 963870385950048390) (lf 963864886713696300) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 5534689829625983565832) (lf 5033730115) (lf 5033730115)) (lf 131407143526567) (lf 117656804573195)) (node (node (lf 15235080355) (lf 7896161336625625464904) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 6272568601973985820684) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007267) (lf 963872583899070522))) (node (node (node (lf 13490135177) (lf 85772108546076) (lf 13490135177) (lf 13490135177)) (node (lf 1369155862660497452) (lf 1080987064327864416) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916691) (lf 828744800714293270) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 14161191059) (lf 1080987066072694880) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1103486373450989606) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 101160975794224) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490125)) (node (node (lf 85772310036618) (lf 918833288486420532) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926681115941660810297348) (lf 6272586614173472079880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117024664420122824) (lf 131951596986480)) (node (node (lf 15369281669) (lf 1008916276150272072) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849485) (lf 7010501415318493364236) (lf 121509793849485) (lf 121509793849485)) (lf 8121147479) (lf 1008918476045942860)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 8265105231896812109908) (lf 1515657) (lf 1515657)) (node (lf 7449731147) (lf 8191183108030599725068) (lf 7449731147) (lf 7449731147)) (lf 1941725)) (node (node (lf 112711552835717) (lf 900819991233364022) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387139475112869908) (lf 1103496267042521096) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7986683991) (lf 828746997589999642) (lf 7986683991) (lf 7986683991)) (lf 3522861)) (node (node (lf 117108525703317) (lf 9150548916650155622428) (lf 117108525703317) (lf 117108525703317)) (node (lf 855787295844221098) (lf 1103496270263746616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 999910174259609674) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 103914386137229) (lf 1116991672091082804) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229558850879554) (lf 8781478916191355863048) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 15906676909) (lf 1080958476085461003))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1026938369496268886) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 747678907909849108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326211)) (node (node (lf 1433745) (lf 1008916277895102536) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1103472078591655956) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 765702102512386084) (lf 66526426882121) (lf 66526426882121)) (lf 3309881)) (node (node (lf 1252030385236402194) (lf 9150404810258172526636) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11732696719070832476190) (lf 134706147213400) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15906676933) (lf 3391859)) (node (node (lf 1843353) (lf 9150485882748046737466) (lf 1843353) (lf 1843353)) (node (lf 14027399365) (lf 6272559594774731063308) (lf 14027399365) (lf 14027399365)) (lf 16175194349) (lf 837769595577647158))) (node (node (node (lf 1122439) (lf 136348771008632) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1117018059967332442) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 7674755343157132083220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3293455)) (node (node (lf 1187981) (lf 116558434123860) (lf 1187981) (lf 1187981)) (node (lf 1515577) (lf 1103473179177041956) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 7674674288259443916838) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 12416393367) (lf 8855464070661142249516) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 7674512142180183867400) (lf 14161584323) (lf 14161584323)) (lf 1892581) (lf 98966248185908)) (node (node (lf 1351717) (lf 954873080621727816) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8191029985643268849676) (lf 42336231399437) (lf 42336231399437)) (lf 2023635) (lf 1116994970222805003))) (node (node (node (lf 352267) (lf 963864888458526764) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 1080989263351119972) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 7674755344256643710998) (lf 48933972254741) (lf 48933972254741)) (lf 3440925)) (node (node (lf 12013756563) (lf 1117018062114979940) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 134701583302698) (lf 16711622837) (lf 16711622837)) (node (lf 15034212558) (lf 999913472794427440) (lf 15034212558) (lf 15034212558)) (lf 3244369)) (node (node (lf 1286173) (lf 8265105214304626065460) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 693629115311538184) (lf 125908377182403) (lf 125908377182403)) (lf 16040878251) (lf 10201653374)) (node (node (lf 1324087980348203042) (lf 1035937873914544200) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724033677) (lf 8191093036038052151308) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679) (lf 1117004865827602443))))))
set_option maxRecDepth 524288 in
private def p24217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e3a487068e571d24395463b8e8a18ea388c7450e211aee3a286ba8ccf1d1433347258e96367231ac74b0c691bae3a587348dab1d2c37546cb8daa1b2a359c6d50d651a7e36a869e8d071b54341471b8e4a1c6a385c7250e151bde39286f68dd31c9437446818e4a1a0237ac73b0de91cb639d872c8c7f1d4431f47238ea21cca369c6d30e451c5636987148e031b4c38046db8da61b6a390c7210e711afe39086be8e3f1cdc38f47138e6e1c4a35ec7370d7918e63a686388db31d3436c45d38e86174a31fc73d0ba5004e31f80128c7718ec00946398c72004a31ac63500250cf618781a704c20cf26dcc0ef1b7136363028d8c88cf021c2334d6f80ae35ba6a3c0e71a8d0f5e04483d68157020c05540a78106029a158c5f1056108460318210846b021c11a4d37810e34da247c5ef091d053e030814e82ab01840aa415780c2055a03cc05f00f1029604180a48147020c05140a9810602a20a9c06102a5054603081508a8b17b42a244958bde1252248c5ef092112362f7848c892717bc24942af8be20aba159c5f105650ab62f882ac8c2f17ac30b4d2f810a34ba0bbc08502ed05ee042817a9aaf17c46ab4d2b80c634aa723c2731bcd3916030815f029d36b603081591b59390e29480309c83164c312469b8e761a6a71fc0d71b6938f62018d449c770cbc1254dc980c205740a746939b921a4a71cc5a108111b4639086d08ce7035c3394e378c460d4271ac25901ae069415d86728de71b4c37946778e9619da719c02d072d38c601783969c5f05240814daf9b5e08a26e9c0e300be374a716c429019937766ee80929c5716ec2204e2980120802713c07f1bc5389615f813e9c47128c0a04e218dba190270fc6790dbd387617a82d69c370004032465784360d4205cc0b90cae1d2c70cc64100d9370e373839c9b83370405c4d9b84be366a376c74d0dd913de31384f68dc302e46e181408cb702e432b865b0e961d1432086e100d301a41ce4e17876e10fa034c00500d13856100800300c9384e21485029c230afc3394e0f806a024a706c5bb04f5382e03486450d2938262db827a9c0f037c06646618cc202e2702c6450dfd37ce11c82749b3b195c05c474f9b3a080239fc74f0e7e174a346cdf30d19380e32286a49b9b00e403246738ce61c8434681ff001a000c6d546738c9219cc6e64dc19b82080a700c62706811b3e39b86ce8cf719bc33d46e78da61b9a6eecddd0171196632c80b89bff18a453f4dfd81a2023c0338dfb8c8a19426fcc63113ed37de2758a6c844b01fc1124df58e021b4c32a4df38e42194a6ccc0b91b32019a32fc65f01711c163a787049be30a0414f4def85de0d426f6c21505b537ae140829c9bd30a1419d83129b2f037c6cb46658cca1d343214de7885603326f2c43109fd36ee0d68dba8c7b037431e4daf817236bc34946918e961a42344c7450d1119163a286449bc702e46e181468d871d443614d5d80963572327c74d0c9d37862988da38ba6368c3934ddf8e9a1a4a6e0cdc10d11377632b874b0c991a16069823f04f118f60418049014518de342868d0c6e18f432086e51b7d376e32d80b89b7f36fc0344dd98e8a1b826ebc68d0e421b926eac1c90401374e1e280789ba30d6425183a49b9f00d40688dbc9b9b0194000813e9b97023c13a864f1b931d343514dc78112371621380cc8cbb197405c466f8e8a19ba6e1c66f1b831d1432d465d8cba356409f46a78c7a1a9a6dfc005073d365e04181951b2d19ae3a5866a9b7b019405c8d999b3219026ddc4a3028d369e6d386849b73069409f4db784de0b6a6dac03700c936ce13a8d6703fd36c63a586848cf31d3433c46dd8e961b726d7c74d0cb1368605c8da10cbd05e604281789b5b03c40a746718ce21cdc3454dab827e01946d4c66b1b4f1d2c3204da58e9a19926d1c7510e7936860ff8d9f8c7a1a326cec68d017218f432f4d9b839207fa6ccc74b0cad365e02880a29b2b02fc1a44d9392ce18ac4b14d9183ea35b20bec08502f9363e2f7838109c212326c6c5ef0c2d075e0ea81d70bd1362e0a582da8d5b1d3c3564d898be20a1c15742f38c0e17ac17986169b0f07440184d858bde11cc271811f091d1d0623684828e2f17ac6c247078e82174a33fc67f0e921c1a33ec7170ea219f26c2c3070c2d360e26a83131b031c6c39286c88e071c0c6bfc7510e2d1abe33f87490d5d35f6198862488cf09ac11a445d88ba03042334d7b896e35e623584809aef006401683909aeb309411f8cfa839f073c0e683229ae7136c0e14d7189ba070a6b7c2a501ea04ba6b6c5f105f60cb41564d6b82b235a6078812e9acf1a143a586a09acb0ca41914d63818213fa366c74b0d99358619786249abf03040e14d5d80be038c0b180789ab71b8c6acc7370ce1355e1938289055907460e781d10bd1355630284fc9aa710c40664d5189ba102a6a7c0e302ba070a6a6c1591a9703c40984d4989ba103a6a3c50f0df710a423244b1887e1b743a586fa895712c42ef84aa9a8b14443124d438a16189269ec08906ba34f26a0c50f1a7f10a427f4d3d87d2109c1eb4d3b89ca0cdc3124d3989ca189269bc1d304691ca63a787289a6b17642d08d3389ba1892698c44b08b20332697c10102ed34b623a8477006134ae0e98269042134a6275846f09a5349e21b843d1421) (q (ReplayFast.packedGroup 6 0x327415f823f1926084c64547f5847a08e4609478b8f1605b43fa4b7b8106021411e823917cd203e5fb823b19811db6044808308a2102a3afccbb18d20afc65b47598eb21d7c084876c8f8b0c143be47ab89060a7c3c7c6b30e191e260418087010a2f84645823b1919057e04180870491041e06187890f56041c3e28349004a053c0ab815f18921e5c3c7880f1b5a02140128157092e30c46e48cad16f6020c0428beb01a200f403286470d7a1c4c173810907661332407c16d106d2026421862d10bd1e3e6d6878e8a9b15342f447c58f1200940ab814f020e1f123fbc59b049d1f5674d88428f8b1f143e8833b10bd1f161848c488f5f1cb4297479d90720cec3e44107820e030c1a48623004a39141a8478f8106021460d41078f561e240618dad020e1e3c1a4802502ae1f2476d814f1e5e020c3ce81bf101231540c08c208f3b021465681bf1011041e012814f037e041a3c8c6290f31041e01281571b5a3b6c3d58789010602146e48e451e5a05b43c887c50faa3ca46198bf116fe042408380d105c6019435f86488f2300940ab8edb1c8a3cb40b686310f220cb415782b30bca1ebc3098085010e326c0418be9065a0acc0f6879d0476327a3d7c0890106021c0428bf103da1e740468e950fed1e460428791101e1ebc0b6810905c230ba76cc5f11db13cbe19d88389e5b18c43c84f2b806a019c6fd8732994318c43e548099012130c41647d58f8a130c3e547bf8c521f4a3d5c0250366053a3c4c025029e1eac0d987888f57030c1a487bf004a055c6508c490fc21f5417087ab065a0d423eac02502ae053c6508c490fc2020c04281bf1b5a1f6479484c30faa11cc71b848e994300947224c498c0a185a60dcca1183606046244f2998a232a40c08c1c9e4f01540534f2582963c8e23984ae83b307640ed85e89dd73bac19b80a49e43071431a4f1f883e0d642a483a49e3b03bc3704f1b863a05ea78ccc4f076e312a78bc1cd04693c5602680789e2718bc3148a029e2318a446f4f0f80c212aa786c3dd07b62f1a785c58d0b260f5a784c0e701be2f2a620c25904ba3102783c3dd01213c1602b81349c1f383c328408f9bf6023a72ec0451cb93c0e043826b019919ee23f84c88ccb0ee423f80670cca0432201c403014e166c231417181d606040d281710cf60502780c05b00611a4e19785a10132093a112c25704ea1a4c1124eff84ae071c11c82269dfb03e40ab4efb850e0cd41574ef9863a119a176c60705da185a18fc343051e0c7a77bc5170a613bd623584b50905378628b8de09de7049417e82ae9de3136c312413989b61232099c139003204ca777c58f0c493bb6184861687330a842e78534871f0e3c00e83989dd703840534ee980aa0fd41ae83909dcf1acc14e4ee585120c8a771c2fd05653b8630684b29dbf183416c4edd88e6124276dc473091d3b6619686249daf0cb41574ed5870e15126b2c2311ac9147e290851f00613b4e09582b09da3047c247418582120612767c2310b0d3b36118831e9d970a0418b4ec9810201ec21d83e29d8f11b426c4ec584d60c741a44e298dca37646cf8e291bb5381e0418e069d8701540524ec182f2319a75fc64f0dbd305606c80d101ae305275ec0e71c593aee335864c9d73148c2c24eb781a60f7c02080929d6b0e7c759ce2100cd33ee1d683b319f53ac602480a49d5f03e46e44ead81f205ea09fc2b9027d38960d58e249d5703cc0c4817a9d53035402083e1012539d62c88e749d4f19040334da180fa09940d38da09d4b00e40334e438a56390a751c4e30c493a8619a82ac9b5f01fc130830f1b5d3a7e200819d01491c66239848c89a71c1c38c84d29d3b0a1c1564e9b8c66215274cc035076e0f840338e979bf6024274ac5930b153a4e03080cc9d230344747c03500c93a36065845e9d170cdc2cd82509d1304c409c80f505593a1e2da8e858a46162a6c7c4731b1d3a0e1aa839c9d0316b40664e7f87860e4273ec361072939ee15d8db89cf310c472d4e7785a20b242f44d5384e6354a73ac51d0b1539ce15d8db90ce2080a738c58f0b1539be2a38e5a849b09346cd4e6d85020c42735c3e1012139a6270848e8e93399c06f87489ccf170c312419f833e18920d0c0e1034210040524e65805e0e4a731c5eb0c49398601581fa9cbf045c0f380309cbb11fc0864e5b84e616d272cc58b0a3a14ac0fd4e5789c2189272ac1d103f5394e0338da71b35394632280669ae7035c1dd8d729c9f032c1a44e4d81e2053a126c68b0d7a0b8a124c24d0c420922725c0f71b1d091e02980df048e066c0514e4984e6033271ec66b1b71385e322806c9c1f19140324dfd8b2a093a6eec6491ba31a9c13a4dcb81ce070a6d9c19b033a18921b0c36106be17a26d4c1a90e4936760328da91b7135ce2dd841908811d0e12c80d3007e08fc3a14d7181ce117a16ec2dd02a11d460698db10d4209643a6c23f04e91d2e0698259038a08fc6d943418c560d023a4c4651c7a118216ec60d05ad0b5616a85e105b91d166eb839e8e8701ec6e5473d80f6377227bc0d91c2d109621284f68e7710746e8473980f637f239bc4e51ae11cd62718d728e6701ec707417180fa05c2049c07b0125089e03f822682e701f40b9417580fa05d2047c07b011d0f3604083cc812301ec048422980fe08a21e7c081079d) (ReplayFast.packedGroup 6 0x310c5b083af09422d7c287881a99271b8c6ec8d591bb6001c0a04c438a0a310a62ec5e30bba12ba621c6311885311e1328e109887169442dc62d10b530f62708eda959316846b04831804600542f785ed072a2b22063c0c9017a117c232878b185e324c62e80c71062315c1f587c89063018c61e854904ce108c06480bd08be0f6423285b71061031e0318c3d18ba1524133842307b216dc0638c5710630d6441840c780c630f462380d718ba099c1ec80c700420fac1f78e67178e0cbc11a8c4304763754346873299270fa41fd8e67064a0cbc0638021046a162262ace0f0121302e2d080a1081d2fc60e28bf09043069478e47f183c614da3f5c023002a166429f83928fd300440018eb48fcb1b6432147cd8a2e14ba3e0c57110411da675f80908c07008c00a853f072916962d287cd0c061da41838c548ed3017c1d88bb28c0715d43b285a50f9a018c030805f061615d462a8d111766321467782bb07620be43e045a58f9a1da41858c550c2e018425585750192031c30185710b6a1f946328c0b07761fac3f485a50fe11f961d787e48ed315d43b4860518f10be630382f90c2d319e3028c66991b323425a84c10fc932363f384b71035322e3af8ef69913380c13c47698ee631e43b28c6709821da263cc7730eca12ec3b74c6780c23c8a3e6c3070f993196030805f17662dce2508b72983f181c30b47cd8f9a185a605c0611a4a128464447cd98aa032405e86030c0e15d42b88465183e302c3e64c55819231242804147840a19c40a34c338662070a617c0c9017a11942cc845e8e6f02f40e183310192119422f87371ccd307e2a380c9018e02f403184650b6a33b42a48d229817018c0308c0a981f1cdc76c4c0d8ada0e52605cced1a1e0aec641478b819202f43c540698c8e1b8c1d8806897e309643a746378c6e08025f5c35507560e725f4c1c517c7099c1004bdf826a04bc271848c97a70e7c05b820090f310fc431ce510dfd216602480dd00f121261fa883986ba0f5a41bc25d01a6376a418c3cd0b4e1c84378482d865634e20bac4d102e920a60d280ef028d20760d6865e9013037c0c580a286cb11e41b285e8900b05640a847e182fe0c340b6817916f91f6e2898f0f1a610c7e192831e8fb32254437810911ad1f4e0308151004a03323e8c879011a218a3e5c08d030d1f2619286248f5711cc30685e88b9317242e587aa85d70bac77d47c786da14ba3e2c6f70e5d1efe30684a88cff0a3408d82b0830f061c33f84848f7b006471947b380aa02aa3d3c089010e3a123bccb87075a336a3bac63310851d7e77387308493020c04381ed04911d763ae875f0ec71f143f0475f8eba1d7c3ec85710c661f6a3afc1bf0ec51d763ae875f0c2e03140618089010e17743018c128ebf1de40dc87750ebe1d743d187970f4e1db40448083010e39d42c98d510b16113c29185768f4f041c0618083010a2004046883702da2f4c5f482b906922faa3cec7b902121e5a3bcc75f0ef220223ccc32d05591de63ae8c490ef2207431688288ef31ef43cc8775092e1d743bc8107018a030c1a4850103661efc19d87828f33125c3ba875d020e03140618027010a13ec3d9860304220d243de87a70f7e0cec3ce816d0f311efe6818c790576339a3dec7bd105a13bc41c47bd89d613c442447b38eba185a3d3ccab18ce0aec64b478b8b8211923c3cc1f17be0aec60547798186009c2b282108eeb1dd43e5862d0fa51dd63af87d10eba041c062808503721e1c3e4816d18921f1c3e9850309e23b042508cb48ebf1d7c3df476d89ba1db23afc1070eba1e9c318875f0eea1e4431485ef0f161de426d88488ef31dd43bc86248f1718bc04180850b1e20c40b685930ffa02345f4861317e11de63148621065a2124314862f0186020c01380850ef21e2c3b68805011a30cc5f1478b8112020c00b8087010a20c43d9816d05c239645f4823d191d1de6314862f010e02143bc88310f6605b41708c9a8ef31db43bc82e10f791de60418087010a326c606808d0f151d7e3d386310eea303c3c8862910921d7408386290c5e1de441c880510b205b43af47798c5e1db40df87788ebf030c0418027010a1d7a5f1cc2f17c5300604480871cea020c01480170b2630025f1cbe917a60aec5f14c3382da20e23afc08d0ebe2f4c15d8c2f17c530c63148848985f158c1084c0f8c46303a610c5970c491dd60dc81b30ee9306e272840a9827162c2c6858f0b69303e3ae80c306920d423afc089010600a400b808517d232941ef83dd1946329c22b83908ebb1d7c5fb83050eb91e9e31487a68edb16643b64c01881a102c227839497ef0cbc5f3c083010e37f25bdc531101f1cb435847f7865e1fd604180870fed1dc613f829e8ebf1d7c3b847e38c1212ba3e2c6290fc51dc618287628ec3136c76d475f860e1f1408387610372328417d834d0ee2020c043875f0fea085c407823f17ae0afc600480f98e60afc66947f58106021c678823f181d1d7e17d834d0ee2021c3fa82170ebd1fd60448087046e005c0138be68ee308dc0448083002e021c0138771061e1fd45f3880e8ee308dc0448017010e009c5bd476185f60c1411b83070f8a041c0448017010e009c3c887610ee22dee5bd878917cf39d40fd4761869a1d840418087010a2f9c3b8c16d0ee12f9e5f28c651932))) (q (ReplayFast.packedGroup 6 0x180c32e830b0edd197601180150ec23032301c55d00be2a7c082877b104606d43b087931022180c41986250fc204243ee83270f6905c61d3834f07560ebc02f84f31746157401084a1020a13140b887610c52205a0b8c105017a017c00f80150ede201c40c81b5091e1e340bb87e116fa1f5c0b88b51014602941948d3489e700841a784a10e6e041427981bf074e032405e845f0cba206c26386d38616208a32ec061095630f427485a50eae1304262883e89e701843b784ab09d2143c3b985a5098e1dea1a7c737069e0084075805f175e1054031805f171a0d345c88ba104b2036c15f81ab0cba1d4c1788754869f017c5508063171a1cdc01083a7019202f4279845f185e0d341a78ba11062189415f82f105fa06cc27087c30f0a04243d444f381d602f402f801f002a14142878f0f176606b421084a316b21dbc33a81b50da61e34279817716fe06042688b5317560fbc0524831819202f422f8c2f1a72070a3adc55d16c51cde3ad805f0e6e20c41558b9a9063008402f80610e6e2dac0758063170e2a5c1d380c9017a2d741ec83e907f62e5c20d8359106211945b0866d1c4a2d7c5c981a516f206347334b618dda0f325afc73700be00840308b6b01d605042508b9a90631cdc010810500c2017c2878b9b02d23c3c4184b5d8e6e008408283a7019202f4030805f0046005422f83910ec2143c5cd816910632e7424d876e8e6f1d6c41883b300c231dc1d38c650766017c0108105074e01840b487370a1e3c3c68884a30edd2d660d68e2290630eb41d98d06903b31943a4c0c9017a005474f874907fe3baa405c4e31db51d5e40584c71021063600f818d063605ea2aec023002a136c65044f58bc6124a184c4bb097e169441f430380c2017c5b683a916dd024e11f8092854f0ad46e04197838a07fa063c6750da613d2010c3a7019202f401180150042065c06382a706060fec1c884db08bd0c0e02f82ab87660eac5ca42a7818e065c01083a700be31445cd8c61048f0eb468340c780420aac2748f0f074e008c00f8015048e137426f84db07220a9c063855c854f007c00a82a7026e04c41818ca7100e131441142a780be0ecc1d58b5c848f065c01082ab09d23c3c1d380c9017a117c1fd84e1048e157463c8309054d157602f8b61075a316a123c24700410a9e1d38c8d194e201a0cbc0210eb62d7c0cb8247817a06640b281c2832f007c00a84df09b6031e0b2813080430aac2748f0f00c6018402f80210eb62d7c0638421032e2e445d78b71171a036c12c84a30eae086c40e8b851b3e07140ff82bf069a2e820cbc4e91e1e0e9c2898c98818f13a4787806300c20ecc1d88ceb1902157467e402185560e9c03081970042031c1d683b3195a091c6168c7d054e20c2123c2ab074e065c01083ad0766091c6568b591886316a5acc3a709d23c3c1538ca3103f157467d424780c630fc67482a71945031e1d384e91e1e091c06480bd08ca0eb46568e67054e031a2aec421035a128c3ab80d704b21c9437086411c35091e1d38c790f8212ec25f830b107d00860cb82ab074e032405e802108ca1e2c1d984e91e1e018c0308c7719c2344c25185490ac6207a010c197055613a478783a700c6018402f8023002a0ecc6288c7719c233dc21083ad16b206b4251825901ae341c3ab8725044219342a1824700420e4c60e823707b21cca0cbc2ab09d23c3c1d380c9017a017c64f8b6517362a5c24d83ab172a1fac3e0855d08c202f400f80151a8a065c0df8c0f025d1576031805f170e008c00a84510b820e4c2ae8b9e9933059463c4b65993e0a9c64c816516ca399a64cc0bd074e032423082a7194632647204ca398ca1fac3124c9f874e017c5ad8a8b16c20eac5ae8c438fd62d8a2aec55d18851f061d380c9017a119440d85b7098e1f044114b63869e18925afcb6300be2d7a621c549103d2d663ad83a7075a0ecc6568d0710631fac6a2475b993e0ecc285c3b11a190aae1d3883116b2310c1d883ad07660aac6518d1b0a16345a155cc4307660ec44188b590eb60aac1538d0c855720c45ac8c430eb60ecc28782a71a21008600a8021055607ea614c80f0a6d1d6e1d383ad076632b4614875a995b31945984c2987660eb41d386250fd6143c68d475b87660eb41d883a70046005459c8d171a1a33f4312821b02ca14fc66783930b42101c3ad8c2884bf097c6ea47eb819202f41fe87eb08c132ae3068f24994f12fc25b8810994b00d46ce4c4396b220c46218c9f00be0e9c0118015194a2a845d783a9174a328c10d8b8502ca0a9c312853f07262e4420385a116a61d6e11f875a994b327c02f83a7075e0eac5d18ca300be2a7c0118015054e189429f859307250a9e0b2801f002a0a9c0cb812e9947008c00a848b194313741c84c9f80be2e6c64ec3af1731310e4188b590a1e310a64dc00f0749326602f8aa1192f0eac54d4c65804600542f785ed0729310e02f8c4317393186011801507f6122c1c84c4398ca3c3c0b2876e96cb007c00a85f10bde04d25accc4316af1694422c83f0c522112418cb57075a0e9c5ac8b631062031a5b1c3b3076231825accb5707660ec4631850f18c12d5e621805f16c62d5c64b83a716be017c0318b5900c21e2c5b28549107a18242ad85e3095d325e02f850f16bf2d841d78b5e96af017c5b1806116ae) (q (ReplayFast.packedGroup 6 0x13044bd47f992da1fe4263896a92db25b4262897893af23e446284c111b9208e515882313ae333a515ca2b19ce3342515ca1f145612fc4ec4ce7897213144f14cd3918e18a44624cd193ea12dc5254ccf944612ec4ee4cc18be617e42fa89ba917712f426388ba852f22fc25f88e2852b0a5414b80309977021404181a2984317b4610475f8b961d7a65bc051014532b668c83ad176128fe2768a3e994f0e1c2464ca38b9e0a82650ca5b0c5a299264fc4f109da292a453c2e1114d32662f7859909c21f22523c4f1148d32362cd85c4990f18c45364c7b940a31e631689f497c720345f14c7181be028a3c3c08d0f0d3006600872e98db09fc14e4c658c160b6a5f2c81117c931861f287c50a69310e02980aa987f09fc170829c92cf259c316895a985f02341f2480d8c622032408c631102130b6508862d14392a06540862d14d5303e1928321851e0d0c1904c0d80a60292385c80f0541174639787310d661c2c15085d10909302e07080a498031c2c2434817902e18b43188a3c97db0dc42974be5926a18b44934be3933e18b44c54a17884e285a33ec67d1d8d1fa63f484aa97bf0cbc1294a3f89de28fa5d5c2e113692a1e17782d4933b26740dc8a86947728ec3158629147128ee51d862f147928a65d5862b0c5a28a25d5ca3b0c6628b25d0c99d150f2a1c315862914e92a1e4ce8a770c5e29e24cec62d0c6618c45434989933a2624315898c933b18b4319899c90f3137443c4b9588f200c25c9c485170b1c2c3974b7d8bc61774254448381f205da14fc7470d5a1c1414f85d109051c0e69487031de92d96073846496c707c41294b5b9e322d6a5afc10910ed275e25e84c713ad2d76018829716af11ec2f44b5188f60534770467d8cfa061250bc42f0b8927fe1b78d7a92d30b7c30b440f80b6103a0fcc38b03f21512494c931021228e243cc4510a252146314862f1339212e417862b0c5e267a41fc109030520ee536862b14d120de2f58d609067130426189149063130426189f8905f2674314899a905703cc09b48238982130c25a89e6903f130425a88ba903b12f4468481983de094a40bca2b0c5228b2408c62912512036314898c900718a444e47fb8be617e44b447f98982130c4b747f381b221e23f5c1f31cbd1eee0d38dae80d3036403447b180f620da3d5c0db1c1919ce12c86728abb16542ae4093807e024a0bac1a902e91e7e2f787aa88070384201473981aa39aa09fc1ab027d1cce06a8e98884b06bc212472b806a1ce237cc4e518151a6626e8c008d2f0cb4779457b81c23baa284c0d10e650bae08e82ea834301440d044d984d234da1f1c58f0af6164442587b100f6020403f85950f3e078c12086971afe01f41f184e90df1135e02981fa87c7020403d869900fe1e7c120869d0dee0f8c21986971afe01f439584d9105e142426b47a5872612323b5c5490c6d1d2603e807f1d951cae30f85128df3135c417457b8b2216543d8857b0df21a7c31587a48af71ec434c8ec909b206e43d886990b2201ec04083e51d9213642bd81bf0b2a0f6409981c101521cac3ec83710ed515ee040807b0d320f941b48ec909b2165430f807d00fe125409c8d970e922fb42bd8be48f4b01ec03f87a510a21e6e0f182408e57020403d807f177e15ec5e444d98d32187c040807b00fe16542c8879b1076078c12086970d3a35fc37b83e506d20dc4406848d00fa020423484d910551a6634c85970b3a1fec31588028d331a643fc8599109618ac42846998d32164c2c787fa8d331a6431587a50b42200a34cc07d010201ec03f81e304821a6434b872b1afe14c42e684d90b261fca3d8c58f0f761ec23f4c7bf1b591eee31587ba8fc30aec0cb47dd9e16161a3ebc0d70c6d1f0e2f382da8f830d541d046378fd218da3d4c057026d1e4e084888d098a226a3c5c4db091d17ee2ff85f70bf62a123c2c9ff06da285a3a9c0350ea519c605b80b503fe19c40a24773838a09940ff40dd81ba3ac23b7c04b01e2056c09845278a4e00c23adc8ab113a0b84486475786920c94191475584ca0adc6e0475381a2023c0324749831234ba39bc42d09fd1b4e2c9852907a616121b2c01d06ba0d941438bde8d1b072c108455d8462092a279c05501450c2602783c300f105c62a48be28043032405e806300c20e9c010873702e20c241d98037075a0ec46388c7d190220745ee8c7501a213cc22f878b07b2321c2a4821b18da024c3468be889e705c439b83a706120ecc03083b119020eb463e87eb0aba2b4c5b1430980c2017c1d38a8d16e20ebc1d58b6f16da1fac3ad84f30f82126c184430380c20c0c1d683b118f5197627084928c070ea45d84481831602921a7c46d090105c60b883b107660d3c010873719fa018c67580eb1c7e19043358e25069a34521a7c34f074e05c41d983ad195a0084075850f1e1e1b4c69e87490cba1dbc25186028da70d3c2878f0f02e20eb41d9806319d2207c68d465d837e0d3a301c021006e0ecc39b806319de30ac68f8d0100f60d6471f86411e42086c668434f8e6e0d3c30184e909463c3c369876e8c070d3c39b85a5060a1dea1a7c63116ae0c2e27484a31e1e206a0b8c34f094205c4279881b098e0c2a279c0c900c213fc255430b8e6e0e9c3698c7882e30d3c1d583af00be13cc5d1802109421cdc08283a702e2) (ReplayFast.packedGroup 6 0x387248fc9810bd617bc5118109123d20ce2b985ef0bd623b40d98fa70be217ac2f787f9021220cc4924fa78bd617bc40b4fa58be217ac2f787f90bda25240f18831946220c45354a27898a289a4edc9f11062276a513c4c7144d3e8e31989f49f4317ac2f8889a9a5334a447c4f9f89f21f6a7cec5eb0bde237274cc1050c3618742f785f119761d6250fc4c311ed205609d81688f3b041430d861d0bd617bc2f88cbb0f3a2052083c5db0c3a041a4bfc5d50bb20184257410799e6041a468c43109512246448886b02122342403c04518cd1eb62f785f1123625fc0848a1e8f1b17bc2f888070f1a04243d648e391c63a6447d4f4f89c23d3a7cdc2fb06a1025e04b82529d4717bc19b8ea29ccb006c7324f9981c6070a653c4e1194d3cd679a80309f2f17b46d984070b3e3c9a7cacddd1b993e4e0a584ae9f23187c311824e9f1f1d8426d8f8d80b21232188c33b050a0c427c5c5ab1d713e26043826d1bcd33462ef8cd08ed7108c3b54f8781a2019a427c4e109291ee642787a303c61ee25b4cc7507662da27c2c02907253e0e31489009f0318a43cbc62f12151e463c887969eff03bc0a04f7d83b208d27bdc42d10713de62a18f569eef12842644f7586b2106c1cf4f7381fa055a7b8c90d1edf18ac4844f6b80323daa7b6c285062508960e3823904493dae01683929ed3095c13d4d698db6195253dc0f902a1299e0258d68945f299c51784c314f53d9e0058f6580221d3a41ec59110793d8e19783509ec321641104e3b8b3638ea7afc32f060a0d427aec0f102a51d7e2e3875e9913035c64480669eb7016c71881fa9eb3104c2204f5780b607ea7aaceb10062044c1574f53824a12427a8c12b1df5220621683d690fb2204261887c90ff21fc4434f4f8b26398a736c2231cd93a7650b85ad0b09360619681f51b01249631589250ae22f92715c47b095d37161748d889b030ba474e49a980b632fa26acd8109a91f5e12c87d6934f3af425449a5810a039c6e249a381b638aa0c8c19102ed1c0e4d189a7134a1c0c4d44f4d81b609e422087010d513d2e15d8d9a9d9b06b424e8f0e9d4f10845f54e2d882a35f62508bea81cb039402f8e2c9adb021c13480cc994b106c1ac839c83b708d40ed85848ccb00dc332434b86961892633c355075611fc1b9485b81c2109c1f780a5108b00741eb483d8a3a161a40dc0d700cd1f9e0688ca48e8b108c0e287448b4b138c6be430b8616216c00a430b8c620052181c2871ad9008e01c8f211d4d005642280150616169200ac571019202f42ba84650fce159441e856d00460054181839b072a319c40d432986523b32767c5951d9d2d8e1978b6280d3105403447ab84ba1eaa339c2bb0ce5047619a811c9da3138c76841f98b4207e276ac59d1da91576194855c8127034c0494f2d864e3cb21b2c0f110090d8e1b183648ee70adc3b947458a921d140b843b7876e00ec0334f498e5214da199c33303da0ab27a3c1091be13d161998624872301641c84f4382ae3d0614682ae9bcf039c6f34f3f80ee052c0b44f3d8b0e13642ad4cc999ee332460e874319c13cee041808908193ce60a684ae9e6f053416d4f359d3e2d5a799c14905b53cc62ef85e1020539862f084ae9c4717942ee82d8993f08240ee4a5b9c4618a473045598ab217a251ecc9f147a296a678c47906cd29463068cf08bf717ec5284f198b5e171267ac39b14a933ce04280870645331667a8cf70476307265fc0891e3130466088cf3182e08f46624c11997e08e411f8c10997f2ff411d8cbe9e5f10a4280473980821ce2796c289055d3c9627f87be9e3b03e40a74f1986ba00c2787c0eb02813c2e22485c49deb18a44764ef386c60f5a775c15105b52086251882085bb0b7416a48bb806e019a14bc8bb052d3b9e16d8ecb81fa17a25abc60d16ad3b262c585af04693b0608b80309d6b251c26189449d630a2c14680309d3f0a4474f49499292256c26089529d3f0a4c0184e9b8852117a521c8b9098622fa51ec4ef148525ae306847b052617a2476ca3d11da25aa6c5c60d1b15306e0508c1a823b04741594d198f7e1834668c5e705ad28f65028a3d098229e2476c4c5098627da471cd1911da13c4471481f903e334274cc8f109d623aa07ac0f501ee17a2742c5950c4939ae14982d68f7707243dd4a518bea29421a2c3450199398646f88c7096e23aa470c8d30972238272fca53097e280a711ce2311b9394643e84c510f521fe43e84b910fd38ce1f686249c4b230c31588c69c47231425b88e89c3730a414e4e0f829e12ba3a9c23f0ea538363a386149bab34d41564d7f86e235fa6e0c96303c6266a6d7ca050c56280217bc2f71891363606085029aff0dbc4e94d7b88a6111c06648a789c6123a44ac8a711291d7e3af85308a4f18242f485258a4a149a69cc4b9149934de1a18dee9a6b079c0f980309a5f183417a8d8a9a5318b44864d258972238a691c0571cc1347e2718718948313b42778a409a3313b427788e09a2b078c3f882410d3e1cc25c2c3071b190d3e1b8834f170a14da52eca5d0c523282689c0510269334666888b899cf339c45f4d03886213ea678c4790bd133b66d286de99cf12dc4714cd189762342667c63114b928ae00d802f072125e6509836b13ed25b626184c5117d25ae51684c713bd1fe63fc896f1316)))) (q (q (ReplayFast.packedGroup 6 0x8745dd46e5838a096406d8431085e2f3c5e48081082a3f2c7f286e51bb2367c6ed81ff035a06a415a8bb71d5e2ee2338cfcb1782036c01c80670c821b747e78bd1086210bc5e78bc91fba32922d1c4211fa62f3a072c2191685000612c82bb17d207140cb8bd10ce21a2c3478db11ab21b9c3208829028605145dc800f000202b40d581ad010a0e740328bc5179e3f2c5a1827301ca2f2a0b3c5a31f9a31045db8bc110c2059c5e18fe317d3097421185490576080c345868f1ab21b9c64d814290c3038c1848bc706aa2fa46e9886117952fa60718309178e3f340268bbb17d23f8a6ebceff177d2fa62a885490dca367c5f44c4197a23f34071815d06122f1c7f38bcb043a374c5dd8019043237245e08bbd18820ad42a88dd7032d3f9e5e08bd101c605741848bc706aa21827e6c0e3092e36845db815d1f9a0c241aa8bc69f9b05740a880191ba63f345e54fe586b2106c652839f0fa62f442a48fe384322ef23e9c4971fc636843e98bb69b4312845e647d381c605740a88a7b02aa1f4c00c8bb9056a09cc13682711ba62f045e28bbf177a2f2c06d81c91b413f8e2188fdd179d3f8606c806690c33f344304fdf847209e27eec49b17991d3e330874f0de600441e74fdb8a92108c6ec8689073e3f6600881709faf3f5410e8b429fab036c13383b10ed53f4e20d841517922f2c04480e49c2338445db4fd1954e3f445e281a703562ee45db848301f220b40be4fd1954e0d2a430c86116853f3e5e0886184ba036c1d8876b177a16ec10a8bbb007221840334fcd843208745de8bbb0e8a3f2e1d78bcc9f9305847e3cb431f7b0ecc5e64fab84e630da68bce4501f22ee40d38a43869a2f122a8c54906aa108c1d2431986320cdc233454d8aa215324ebc9d7174a0ec468b49d787520eb45d7496d93ae290c4b684c711a93e9e1568d8900ae04c27d0cbe302122f92635c9670c522f66318895c97ab2f5411e823917b12f565ea823b18d53d6643e888696bf2d7c46f4f2b9d3e3b7a786cf0d18b1317e7958c5f07be2f2a795c3e107b62f22772c3b116713a660ca8e1e9d17016c1cb4e7181a23caa70fc051026d37d602a85ed0bde387a37ec3db1bea2d8437e4e3180b204da70fc35d1f5537d61ed8f5890c717b42f7801b1c61110e06c83bb10c6110a6dac793151511066fa84408b5304dc545426384c616a269dc6e1192633ce007839c997714446b84b5f96be227261bc5e50afe1d5a618c47f075622e2609c3f11ef52e3e095833509c632ea5c1c089010e39c25b1c59f16c52e063188c30969f020c0438e8a969b08f411d8c36969316543d34a398b4234ea124c32704921d724bfce870b110a3e1478cf290bf2154315885e8f3b1e744bf8b4904722d3a4bfc23b047a2e0a48fc0c5018602240438c1291a3179c2f084a8864f021c04283271dc91ed639d8e1f02e91e765a68b81047e2e3a08ec1ed02391e362cd8e628cff0cb433f44f589c20e1c27a8ed48e97021c0448e74819317ac2f880c90e961e3444d474b8f6a03242f585ef123e1d2c51c8109036624c23a5c79301921d2c3ce82df0c3a2ce458a897f0b76234459f499b9bf6142248fc5eb0be2266c0df863313151ed63a580c90f3a0b7c30e85eb0c3217c42e2878d0f6a3e84468c3510376354c7e0478d819217ac2f7878d11ba1e340df8fa68f1b032408485eb0f1a21d40dc8d288f1b06fc2f581b317c91d2e064891e820f038c78a40c98192041c2f885eb0c521d6a083c0c91d321e34083861d05be0d443c985d50bb20ad41a38fbd16722c544bf80db019a1d2c5508db50c921a9c3d588d1167d1d2e15a88591e2a086457e8abb0e962bb27dec5ef019e038c0db8aa11b6a191c35e82e30c522d7c46f40c98f1a03240a58fbc81931e342ea85d90192057425740c981921e4c59c8b151542036c6da8fc59c061eaa7e1c20f0aed3f062ea85d909513efe2ed861d0c32021c0418cf3049e1d72064c78d0c3a0b7c1a885db0192021404380c30ead03263c9861d05be0d440dd80c912fe392459f40c98f2617542ec80c91f813cfe2ad85768f1b18a447581b30f191eb63fb875c8f1b17bc2f88983144a042449041079f7e06cc0dd861d05be0d443c98b39162a1e343d680db05be04142ea85d900ee3cfc5508169020e36d432486a70f563f0659f8d5309511eb67df81b3037e18c43d64fbf8c5e15cc314890a923f17ac47481b3123d3ef62ea85d9095d3c4606c80d716252186701827a8f8b03ac0a143e787ce1f1429b48338b9e0a723cbc6dd0e1d1e4e41987931e2218a443088330f263c4426288c70ae61e5a788c5eb0bde3c4428289d70ae618cc4844fb980d63e767108ca49e2317ac0dc88f8911f2264315889c90c317bc43085eb102d21860dc8793906617bc2f885eb10c23c443c9888e9e2320cc43085ef02123c447ce48618bde17c42f5886910ea21843148b5e8a5f368c29747939f721e4a7ddc61b1f3e03327dcc5f10bd6226c2b9862f113120ce4198fb7837e3ed62f58ba09f67071412c8200813302641294fb19c4201aa7d7c7131f5b132431884cc98cf1b7436b47e598ce1f9403544b1882a12c46524fab87ea0e5a7d4c3ff1d851da606a8ca507ba1da270ec1ab1e1d0ede06c83b6923f17ac2f8891e94470f743f9478d92fe1e32419c1bf106526062ea85db0416) (q (ReplayFast.packedGroup 6 0x290a07cc2bf03fd0396072817517a209c45de82a704da2efc5e08273178a366c15b8bc301f22ee41878d67043608945dd42a781ca05d45e88271177a03e45dc8273178a09b45df830f039202bc7004175978205d45de80f9177203941378bc504d22efc1878d67044a1a2a0d4cd670a922fc441441758846359c3e9817501f22ee403e80af1bb63ef47ed417581ca02fc07c8bb9015e007c01280ad0352069c5e78bc51aa600041378bd116862ef40b0cfbd0ed503960b08bd1004a007c15380cd01ca2ef405780cf00023c247e5876b16850586012801f054e03340678161178a03945de80f9177201f407e80fb015e2a9c2be8bc90da205d421285e90afe30dc5df82b50392366c34386891bbe1bb46ed822902de1eea0bac2a70da216d42db8aa701f203ec07e8161178a15f45e48025003e03340678bb9015e03a41688349061a2f0413d86a30cf205d46f38bce8da32a9c07c80fb01fa05845e2857d1792151c379457d8afa160436885e88de7009400f82a7019a033c0728bbd015e106c0008f091f9618dc5a146d185a21d5a153c2a70b4f00046e98b42854f10440728bbd01f22ee405782a703522f3c218842900022f445e58b430a923f2c31b42a7882203945de80f9177201f4057865f1bb619846cf8dd90de60a9c5e885a7084e2f2c2a48fd908223f2c1cf45a781f22ee403e80af082203945de86610de60a9c5e48bd1082201f405786610de6376c6ec865f0e421b442688bcf08522f2c2a483590b4e0e7c21b83cc8da310443dd42a7882210c42178dbf179d058607c8bb900fa02bc0d38161054e1b442088431085e19845e78bc90de62912368c161054e03e45dc81a701ca2ef403e80fd01f602bc55386d10a8e3c045df87550b022f3c5e4842109a21d3a780c0af03920c3c12f8e018d0e377c11447558afe379c2f446d182c21d5415380f9177203945de80fb01fa009400f80cd084a2a9c6f385e90afe1b426f3c4a70a051d560b082a701f22ee403e80af034e03945de80fb01fa009400f80cd084a19843798bcf0eaa36fe5e48a4589a21eee1ac83ce8eab2ee42c086d18f762efa212c42508422f3a212caa7082a2f2c21285a388362f22212c5b508b615f42f484a70a010a9e00f8025019e370c066842b1795058607c8bb901ca2ef400f802517a205840678dc3019a2f2c2148427179e2f242688fdd1e3e168c212416197a203e45dc81a701ca2ef403e80af0846376c6ec8161092e15247b283a482c303945de80f9177201f40d384230a9205843aa8bc282c303945de854901f22ee403e80af034e376c3228dd9054e05540b08fc91b7e2d0a153c0e5177a152407c8bb900fa02bc0d382a6867b06f428040e581ca0b345e2814d01f22ee400f8025067a033c6e180cd1796109c215842917922f445e784d10c4e3f74522433d81f22ee407282cd178a069c07d80fd154e0b4c2f482b500fa02bc7008bd11bce2f2c20a865f0da20cf42bf8bbe9bcf03e45dc80e5056a0b345e28e0117a2007c0128de69c03069c03e80af003e0094211865f0da236747008ecb9e120332700cbcb034e02bc2148e01179d367610c8fcf1685039655380fd01f600ac108855717a203e45dc80af01ca08645a18dd31b3a06a45e784291be73f3c5e54dd381ae2f026cecaa70aae08645a18bd1084601f46e940e581ca2a9c07e80fb005608442ab8d9d17a1374e7578dbc9b3b009400f80cd1f9e3c22057c2551be62f440158dd3015e154c10840af85260ad46f98bd11ba602bc5538bc104ae096c5df8bc50afe0b3416785e9176e04045dc80e51b3a3abe01c868a9b5700e46d54df384ba2f022acc1751791155e2ab85589ba72ef412c8bc09b931a3c6d886e70c820e7c002806a9927324c1ce4dc381b21f4a6d3c3a91d05359e06b87d380022d0a3b9c2571be51c7e06b8dcc8d9f085c5e1468b842a2eea2d1c71f0dc50d0610b8bbc84ef136c2494167843208542a98b43177619c40a3c2710b69004e2098357079900060008bc50432051c5de4001979a087c5e18219043a2ef45dd81c500262f0412c81970d1e1b9c0b38bd104e6168c3e980e300022fac5db8bc702ba0c22102c23704ed051e10e8bbb043e2f0c3b986890d4a1a2c3678bc1056e09940b38bd1028e2efc136808701c6017c7c48bcb0dca03320a3c21d177608e413b8275015a0d02009cbbb056a038c5de8bc305762edc7578dc902ba2ee400c80e902aa01e41848dd300fa125c1d38bc71796011c20a83551b86004a006c1ab057e051c6ed8de30d1200341024147800e00240a34c9b8b76036c12a826f04d62ef45df8fd71776097c6b38fde98830b340ab80fb1d952d5e6d380669237095c11c8f9486b719c45a1414384de2a9c01580ff028617a45ab86090421050e074802b010a125c13780630aae084415a81430cea1b9c5a88d530afa2f246528fcb1e1106c633581b1056a0b340a28bb68363154c6954187979e052c05b86dd1e1206c40de83b1179a141c24d891b00d22fac1ce871306b6061c264426180fe09846ed40b780c20ad4208815d16862f34620841b084602dc5e48bd1177a022413880cc9883105478440b7816202dc20883b30836108c5e48bd1011203341368bbf03922fa60ff8da700d921861b08f008397018c5538dcd00ca2eec01981cb007600c41b08bc69053) (ReplayFast.packedGroup 6 0x2edc0318bbd056a0adc1f8406380022d0c031827117a202bc6f9416780022d0c7e2835a815f059c0578d3d1791059e0318269177e09545e0800116862f1c01d83ad1ace00045a1821500ce2eec32482391ba1018e03181671796371c5e480af82ce2f2c0b58bcf00422f442148bc100022d0c7de80af0d1505ae0008b431f7a106c040816717962f046b38001168600845e8825d02d63abc6cc416b80022d0c0d78bc502d638620b3cbc1042a2eec0008b4300720d6c32486a71f9e2f446b381670b6e155c2aa8bbe8aaf095c7ef455580c600045a186711ad915461df83e908c110960008fc687e3345c5e1435b87623f821a0c03916ad03965de80e517760d045e88fd50fa503966e18fd717a210bc2188bc9179e3f2c0008fdd1686039465243418dca0d6a168c91b177d051e1d9821517760b4432086dd076608545dd82d10c921a9c06780c106820a9c5e28bc104b638240a34341876608545dd82d10c821a446528bc917822eec2c08dd685a300e40678066854f003424b84a1176e06a6166815682eb359c70b4103976e06ac70841018a3a1512057c03904ba359c3b58067177a1904031869104ba3bfc3b58bbf1ada2ef2010cbc1004202ba05acbbf1e362ee2010cbcd01ce359c2158021054e2efc3208691016a040c5de40b5801a36c46cd82b51c8a05d45db402180022d0c07382df0856021c1368f891d2600845db8bcd094201b47108ca5057102be5e08d6708562f0c05783a7078a0efc5a18bcd178e01b41aa82d10c821a4436e8db101ce040c5de8101177e021c7c48e9303522edc05a8d7c8203039c215800d1b363d2c15a8bb702ae3a4c24b81010739040e0318d6d042a2efc77f8bba815f02bc2198f08815f2f0c5e085c108562f341688341019a021c5df8103015e2ef21a0cbcd00be01845a1816907661d92081cbc3179a0b446b385c10856040c6d88641054f000415342d19ace0954139826d04e22f145df8bbd056e366c3448db10d4a190413a823917760874153cb43052b0ecc03641a980be01845a18673176d05ae34881a902d62efa0d4c41f1782074c0438081001a359c0d482151a560b345db8725034a2ee478d8ef9063209862ca8252835309bc03186dd154e151c2a7855506b20e941cf849718822edc39d8bcf1f960a520b5cbc11dfe1a2a0a1c4971c25040e12f85470b69040604485a2815f154c2da400d801a007e2108415179e35045e5400d803e00940b58bcf001a040c5e88431019a3c24006816b179e09840008fcb168602bc072c6e70c9601b2057c101177a3f2c0818bd102d62f3c5e0800116861f5c2a380e5176e02bc1a0800d04c20b4432d81ab178a39e42df8431005a32941ce8bc906aa0f5c5e383f11fa1040e5e08101177a05ac5e7800d003e00940008ebd16863f545e5400d868204045de80e5176e02bc2d3810317a215240068bc504d62f045df8c9b04be2f2c34786e71e3e15445e48d3d178d040e1a08101177a03945db80af01d209cc1368bc5177e06ac15f8e26820303945db8da102022f046b380e5176e09bc5e281ab04d22efc03f80af035104060b58bcf02062ee408080ff01ca2edc05780e9003e00940158aa704c20d041538bd10aae0b442188211019a0ad46f181ab178a050c0e08500854f3674153434181ca36845db42a782d62f3c00f8025052b3af45e54261803e00940678dc3019a10a45e5416b8b4e040c5dc8261052a0ad4015816b177a09bc1088aa7020203fc2ab8ec5177e01fc5e8854701ca2edc0d680af003e19846ce86e717961cec4d28bc8852b05ac5de826104de03945db81ad0946040c5dc810101fe02bc074802b154e36ec33a86e70b4e378c03f808100162efc5e483a50a8e08442c182cf0bd109862d38bc5054e03a40728bb7052a36ec33a86e70cde05ac5de81ad0946040c5dc80ff015e00ac6f1826100162efc1d282690a8e0b441088bd11dbe189c41342a782d60d0214ac16b054e2ef20b5cbc11ace03945db81ad094602bc0b5854917a20a54168c07f01022efc15cc58117910a560728bb7015e06b425181a981d21b820b5ce291ece0e92081c1a917a203945db81a500fa02bc5e08d67084a19843738103085e10c42158bc9179e2f2c1ac84a31f960e72081cbc101ca2edc0818bbd05a20afc5e282b5057205ac0168019003e009414a80e5176e2a9c0b58f3103522f445e082b905a20ad40818bbd057e2f142be8bcf1ace0694057807d084a196433c80e90692160418685588afb009400f802d003200ac7d5834916ba140a212c0e5176e040c5de82d1057e2f1415a8bc1057206a45e8816b005a006400f802508362f242c0829586920a543ab42d197820ae46b382d1003e009420884151d950ae66b381a917a2040c5de80e502d63cc45db80cb04e62f1415f82d108422f3c71585028353169c2118103177a03945db81a500fa02bc32f8d9f178206a40b88b43000636f2081c5a702d6109408180e5176e0ae41378bc5044a0b4215cc07d01ca2edc0d280af02d6109408180e90056084415a82b88207039400f802500561044211842117a22f3c1388211019a0a4c081847b1b1910962d380e5176e069403e80af0aa62f4410c8423061f08545a18725177619046e642d181ca2edc03e81a501d202bc15ccda11bc50a9e0728bb7044b0ae43674175857e))) (q (q (ReplayFast.packedGroup 6 0x299e2508ca494c7014c6384a599ab61b42522c2971189290e2f3847508ee34d405944f386e230045f64409881613cc20440b783e202da4ffc7c70a2e368a3e3c5170f8d2786117852b193d275e65385e31da9268e1498e2e92373a7c018852b0f3d235600b8f8491a710bc1eb483f805a007409b46af82da3d1c357883e912f16cc75c44d582da11b426a8f6c9117030c74f888a912707940f78030911718346db8f2a90e3234c0848892906720cc445486588e604e241ec8dd10ea042444d483390ca0424456478f9a560844138883c8b7f121c3c785be905b1e3c15048298c5a2952413ca3d14c9107e08a8123006109960738e4681f3099407c4263883e098a2a8c4270aa1208620c89a2903f163c74e401387b6004a19ec05f0679207620a8da6823b0c0408e480f82b6299a3e9c0351f0d1f0e24d8ea68be7183c2f947bb8b362f7a14ac19505291e360c482a68ecb163c7c5475588e63e3a070c0e11f511d3e26d849486c718341b1473b88422082392c2931dcd1c862c78ec88bf7163c78c45f38be617ea277c9e113de13bc4f546f381be3b0a240c0df09011b9602b8d868da306947bf46cf8bbe1f0a348c9d707660ebc1d58ba28d1f136c289465d8a2e12e432e468b8b363a8a32ec65d1af11a1e19b878c8ce7048c1c284908ce319744ff466586f21232330c20f150d197e2f78ef08cbb1ebc38446598212121a1d2c531101e16fa0fec07b1b9d0516068803500ca190433586dd00f606b42108b59094636f4007814503fa0e9231bc58b0b0a09b42da4621903e339c46a45d389c21232212c42517aa2f5a2dfc281054116be11085a784de08422d1c32d05fe0ab42f086168b07164c41641018b2204022bfc04106e635a4048457d994614c22acc1e30aaf1ca435688330a6115563078ba08a9f145c2ff85d2894b0a0470d442581162f54634823f18e50fc600d802b02610f3e1548f04874721c446c8109112d0e8606f80a886b70bf43cc433d81c63c0a18ec6df0c860e740588066861f109c1eb42d981da1992169c3ad05950b4602b805303450b2e7598ca4857303dc5ca42b780a2302a153c0f302ed0a5606f822980a20292112c6311425084e2c58251085e2122100ca3d14f107fe017823504da1b4a0ebc5991a65072e2d78e8083930e2432e41bd865a3b8a0d8c32d0606015c6e24191865a06361748350830f00b400e812e82eb022421680cc82df18841a8416b889e35220b3c4eb14a5058652c8a4114c5051e0a388f911ba12d44744147828e349446a41478986207209fcd5f0a01040e2ef85e705b103962b58ba0819f148c28e8576817b11cc65340b98be23d1205bc59f0a8902d63618e6c81670cd476940af8cce0432031c5950462162a010c5a11835007e2f285dd05ad0036079819080130cb46e240078b6a10bc2c5400180022f0412d8bc504ae2efc12e8bd104b22ef405980b90c8206c41538bcc8003007c03180af00422edc0d28bb9000e00245de8bc1019e00045a1800d016a2efc48d868a816b06dc78d40af800e00245de80af00c6033c000830e815f003403f807d177e2ee418e817c8013001c05c86411b6219ac0108bb700c600341a681b717863d2c73d80b4800f018c0678001168600845db8bc50356001c6238bbc800f00045a18eaf00422edc5e281ab00022d0c03180cf1b7a2f140108bb700c602f4006807f0102001c0048bbf179202bc5dd81cd13522f1c05b86410cd636c407c8bbd042604fc5e140b780c600045a183b71e1102be0108bc500c6033c0008b43015e040c5de40af978a00045a1800700422edc0d58063019e08946d54021978202bc5de8259016e125c05c86410dba36c421280e50042080400883a081cb02dc24b80b90c821b742128bc1015e2ef412c80631b6200345e58415073a00440ff82b50376053a05cc0011686018c0678295179902be05b8063019e02ec0008b43001a02e40a7860d059602bc32081ca815f2f0405c800d029e0b2c05b860d092e2a9c07285470a9e02bc2f484a5179d039610a8bbb179a00045a1803900c6051c5e881671e1102e603180cf00022d0c05c86411b9a1a2a05cc6dd016e052c24b80b9179e00045a18bc100c6033c0578547042a34ac1688bba815f108436e806300022d0c05783a2817302dc24b8063017e2a9c25284a703ae3c247e58211082a151c1d140b780c6033c05d8001168600340ab8151016e2ef416982cb039619040c3806301820cf205bc00d02ae054403180cf018200045a180b700422f2c1d881bd00da19042808186816f2f0412c8001168600340ab8151016e018c0678637015f0ec478440218a920082031c0af1796018c010c02117a1018e0008b431782018c5de82591ace0582057cbc100c62ef412c80011686359c7ea80e5076210545e886370a8e02bc5df808704da03340308bb702d602e404082b882d706ac0c68bc4815f018c5de800116862f0412c84151ace0ec431b85471faa2f4407281c9015e2f14139816b031a2edc749808501122ee45e4835902ea1a54377822902de0f3a0c6c273001a2a9c0d281ad17722f3c0428e79019a16fc0c68625031e05da0b5c063177a01fc20a800116860ec45e082591ace02e2057c063177a072403f841500022d0c1d88bc104b2359c05c800116860ec45e08063177a09646b38be90356) (ReplayFast.packedGroup 6 0x64410a82c4915f22bc15944f38a2e13ca120c1df048119761b7865c84a3021c041825090d711cc2e94869810e020c1274097969e025c06646f9941212f450344b990d212e443545cb853a172c30a40218df232fc010487390e6236a5e7c5e1179d2efe2cd824b04a634ac7b04949819625220e4c5e703912a0606a8bbe934f2f3454040b389c602ca109c2130b0d1bf620986fc86c700b41b14951850e3e9a4a4c0c5134d0b4e01d82d291b32364482493581ae3e523b5c0df1f2d099e133876a898f131c4a44247848e2e6a263ceb5126a131c4a848af80b23a220a9cf5d02a60a3476b48ad915a12e44574ce78b36197a450c62f11412ede2b1833a971f131446f4a478c522f1a4e1c36f06da270a19dcf81037e1552180cb8f02560cea0e4c28b092a072466141bd8602330c0de4a3f85f60cb42f3847708ea2fc2465cc690f1506f6673802b17e104860f98121037922865db88e68ccb31a4332812f00620de400a4665891e199420f47b5947e291a261c8cb098634e2077c0ef0f690cd619a81f303ce22825e7c5e7051a383a19ac3351d420acc0938cc291430cd45e78cc3055d1f463e888a085630a2c158445588aa092a6c6c0df049d361e3b0818718f1360e2d0894686ff0dfc14584949aff11cc2708be9083e3b6a5d5c6290c6226ca32cc2810cb1263e5d5898e9afb06ec1a2447b88f6220a6bdc4771a6d35e63078a3a943f287c46d4d3783ee07a40184cb5868e0b52516c0bf0196118a362c37d0d892836073846292d710c428948f38bda14744b548e5898612e450647e798562ecc64287e71969232e51684bd1449220e3068f3888ab3034127444988aa1124066486f90de232c046888291b3236425c88e491af23cc26188d698c70c9469b4a5791c6318a259c4730965291e5238a569adb0d9416a41db83b61622162c2c505b517a663485e89ad3012c24949bf80a2094a162c287058a054407882ae892b04b44df438989c20e24247848d06f6107a1c4c4e108ea31a420f83890929354e7c6848e98f31d541c98864978f23ac25c88de94870ba47a849bf823600c24d5c2931e6523163178dfe8ecb18bc5e347258e4a3baa362cca314a1149e23c85268677290c24741839a66354c50289ab1ad231e448a89bf140a27e436289ed050a0cec0b68de90d921a040c189e709e211bc6c141838ec204140c146c5922a277436289ec8e0f06fc46246c5850a17f40b6846d1bd21b1436487070e36145c3b28ec69ad3354c50281b918f11d963b289fc9acf36540e14d538c5237e40df88c69a930cb47cd49e38c5237e2276c4ef09da13c44f14d3b8c5a27ca69acf6117bd02e626e80b89a673c4c6d745b18b6216cc0664c4184fe322a2d2c5ef0b492236634848e8347187c129417d82fa068a1f8c88d10cd0ac61f882b085fb0bf46204d31838203325e2c5350b9e196200ac01517892f2600a8bc894a300545284bc3802a2f0a5aec01516b92d0e00a8b429237005448d46e5802a1b92521c0151485224e00a8892883f005420f488b802a222a132c01504c905d600a81748573005415c4525802a1492293c0150a4d072e00a81ca9a5b00546e34861802a21824d4c0151351349600a8e489a2f00547dd451f802a147a4d2c0151349269e00a89a699cf00547aa4cbf802a32fa1a2c0150689330e00a8eb0997b00546bd4ca3802a3a7a64fc0151e05326e00a8e069927005475e47eb802a1faa643c0151aa5033600a80cc98e700546984031802a00c2634c0151a592236084888c8173168405c4c478be20cd47774c419f46280217ec62f05f920de2d08836986f1acc2a7457d83c604243a087090e1a1cb4359857c8ecb0f243b24c1b8a463cf25f0c16d011a2f823d9c0ab0f66014c0804c0b93ba35fc4fc4c018bd22fee00a8e4297e300546ea4be986f6174a5e8c295032a04bc72581329747128c5d14bcf802a049c760485781e205423bfc35506e51d161aa87448ef7164c26e8ed88eef16644a340b3825602cc2f3848e8617166476c40158eee0054319862d10ae15c41858777837e1ddc2b8877f037e1dea3bfc6290efd1dde0df87768ce30dbc28b86708f5f36c4320881a8eef1ddc315877e8d2f0cdc05085a104a502b605680668ce71c2428b87ae8bff1284670452f88d617fc28b836f0a5d0bf631889f280c3187c5ea405f865a049417e8d8900be0924339405f80be01840b44673824a06f434b85e7091e138430f82fd051a1e2c2f08eed065a36245e7867317a22e825ebc2151e7d2f562c2858b04da3df25e8c351037608740b4815709523a6c6a985c4978318a44e546738ce63d541bc8bc0979f0a2c34b4261865e09825e6c629190d2f2e06e863d09ba38e25e4c085019920b604680008cb31964084882c801734ec0058c92978f18c45344bc59a5a124a528ca511e691cee03e873a9787107c248437788fe01141bb4a1b8c5218bc50d4bc19a5a3d4a5dfc03d03023c1a5dec7a91c6215125ddc4051d852ee6031842f1d9d02de28e80b688b7116c2e24bb78972236a5d1c81d1d7e3aa25cac07d1b511f5e1d887d696bb38dc0dd8e4896af32f45fd823b1985291e5238a6c969b13b427589e8968714a4295841e928f17bc72b4935898a130c4a345a7859a169a44cc983097225f2439c87302122262498c9350c5624c2553cb4d0001)) (q (ReplayFast.packedGroup 6 0x183c02f847d0532077c0f68215032202ac1a881530c2e1784157848b1cc60a9c28281c10226393c3c6830d064615e471280ef81de0484529837a8243048417386b70d7619ac3528b45143a1f445d182bb16d22dbc3d58b7482430b9c35b86bd0cd6191c74883b117b6135473d8bee81df0da42198d4702420ef45ce8b8716f22e7c5b580ef172d0ef61d98c7519c1048609082e70d6e1b043358715168a21bc29b872f0dd20ef4265849b16e5048617386bd0c8e3a441d98c2b18122f7415d8120854f04fc3c683d503d711740f582a71746238c35c41eb83d623dc21b88c886cf032c208836706061e646ab81010492179c0c1811b0272117434841bd838206f21b3c4110196017c0fa82b1049228fc08d813908ba0d9a208c5a301960cb47a7805f03da07cc0f3821503220b6c0558c6902a604e430b8d5f1aaa2d941eac4ed10f6227c45b878710cd064602f819086b736245c342db864e1d72162c7ed0c5e1fba158c577042a0b12155c69103050a9e27e873a83930724522420d998612520f5c435087a23320e4c2970391051626d8d608197032c17d832d097608740654113868a119c692858c81970bec19685f10226032c2c78d9d03ea07cc0f381ed118207ac2b880f58d22334a065c11305f60cb407a80cb06060ac44578145020215da065c2fb03ea044c0f981e703da07ac0658e2483d70e3c1ca835d0b261b4c01685290b1609b41ad40cb8d2207d407a857703d60cb417d877b0382118406583511a8e07cc0f680ab01ea044c5f882990c1e06443468e4f1e5a04c415380e90419091e3158a20841b083415582e70d6e1af43358647048e0ecc5a287d105760eac5b64247848e0eac5c4424787723a44602420d848e0b9c35b86bd0cd6191c1068bb5174908361d68e91184903d608982fb065a148c07a82db0f32355c15982210bc23a24106855300a2098460d834902dd0b6e08985650abe0bec0f981e703da0f5416d8d3287ab148c1c7839506ba164c74a802d112e0d6e11a81311e590b6e34881ed03ce07cc089852301ea0924196855f0aca296c2a382fb17e207ac3bd81c101560e3c23083510b6210a4213858d1df234cc10a8b8d048e305c12c8c7d075a2d4c5b882bb0fa107ae0898a068243228c45584f11149044e17d832d02260c0c1ad828b1a720484089830304920d6c661828b05f6355c1968221028a06ec0de878f0aed06f610681eb019a393c0b741458aca16ba089c145065a06ec0df8d490be23bbc2c781ed03ce048417d8215168e044c152836505b609240de81cb17f61714369881f1ae10b6e2c7834305b6119c2ee85891706207c5ae41eb8b62083475c83d5019903be2a480ee828b07d409082fb065a08540df81450aee07ac0dd8b47054a0d946328249037a16c4369838f06cf1a4417e41eb865a06fc0a281f50aee048422e85930f4e06ec0de85b10da5051619682fb037e08540f681f502420a643078a410aca0bcc0dd83510492028c0de802d06a614a40ab8717168e04141b3838f03d60f642c986371aaa1e34208873b028a13b43768703175a2e741e682e70d7e1bc2376c6410c8e1b5435e83cd05ce342a35ccbb11966320c6878e3519fd05165298ba305ce1ae437683cd075e34745d48c27028a31fa39dc73b09da34446428cef05761f9a39dcceb13820ec45bf8b5317222dc45d980d304b21cea4e0ccfd175e32046588d2104b2305439d4703982a01b226acb8b180e305474743678bbe14a419c869106ce0f241ea84ed0e060d144f9862b1382245c4ef84d513dd0b8e2ef802d02ae14a4348836707920f546aa84ed0e06327c1718c85057633ba63eccaf1ce631f26cec3030b1e0cb42f88d5706a223042fd83489b130ec466f4ba7800e161a301c603174d16262c3858901122fea69cc5630b5d31de02c839498eb31dc63a8c1c8b87170c460cd451b9522f646088b9116e0d3c45e4cfb93c631ea5a3cd891a7109365c68b4716e20aec1264b4799f609641748035168d365665c8c03047a33525d1c3b3075e2e2a5c6cba3171931d60a28d10982f2e4463a8d01028a305a675cb8d076233aa174c0d704f6380c03240f585d203d269ccf4302d133a6317862912c92e8e1d68ce896ef02fc0e14b679c9e365423242e3998a31dc6888c1d1a1a2e8c683424d85c6093435b8b671c7a2dda64ec0d704b209d435286450d1238525dbc60f176e15da5f8c32d02a60a1c15642c5865a0a1c30582d7050e182c1624b4d837e2e824fdc96309df18cc4ad40f5865a17c407a41eb93520d740f5839489db13b42778b4d13ed27564ef89fb13aa0d3c4f74b6596ca1a42520c32d037e048422e8b650c2e031421385df0bba06f45208366976b2dc41d58b59176516be2d783509697016402d82b2968f00ec6124b45968a2d2c73d8b46943b2ebc5c887ab1769142e3158a1c825b3c5403c812d056512ee6ae82b286f7142c5cd41c991f212ec474411b89c20cb451f85d3091e0dec08d81c917e1294e1d98c9c93e734e44f941678c6629320b0c16702c12926524862d14a5125624a82ae81eb00244a8860b01e9352e315890094ef10d450c4a4187fa0fec7314161949229dc278816082cf29040b381609a7318b45014b4f9c9e1402156c2ad055e015c6a54a099a0e08741d68b9a940f357c5b241918c0e0a1c18182ff065a) (ReplayFast.packedGroup 6 0xd3c49944658a023cbc21885c4887711cc76d8d53087510f63b0875508e610ee441812e886f1044110443585de0882208c15d150d0f5631889e3097e29321e9c4fd1a2234345cd83b109d90ef66b8837f837606421bdc32f0de6094a1b3c60f01c90d861df8512869f042414fc5c9053e18521a4c5c5067707040e54335822e2142199c56b06750cb60df8f80864f263417089b28647183c3ad430b885625aa180cf2919910bfe4cd8e9085fb15241d142fb8c5208d65c788c683cf00b401581e70b0e0c3c2fd8234842708bc10942ed8a46156a175c45d1a190b9e2cd80bf04d6115412784010b890b6e16d8a1085c729ac3198a7c85b712d450742c599ea281215dc0bb00f109261248c0a8573170434842b38412082c0f642b1811a0f9a157c5e30a520e4c24942878a2e11b414342ad80620ae407884ac85572a9c61a419997f6066401842a787861232152c5170a950a362c98946851712ac52d428786e22e4c5f641ff8a5206660ff819884cb0874348424d93b6289c4184249849228c41b5836f142909261b6836f1415044e6938112841b2e0c0e5858883cf163c3908584822f079c0df8116840315d40fac573174107ce6fb8a6083db08d45d341e780c215cc03085751f023dc20dec2151ad906c610e83c683330f4c74a41838c6223ea09fcc2d0c520892095c62d14e1049e3168906822f01842b98116823b28f4100882709d6295208bc06101eb15d45d0406185f6018410e8061065a12ea030c0f50372045c2b581170ae203d408e82eb05f63d444b681b1050e018430685f11cfa045c18181df00120cb40cc830b1cce1a440de4117823a360408e806101ea0bec7a88287036217c408b8c490c1a39f405d80c508ca1a441624117823a06c4143806101ea0bec004811703e50476124812701ea047409380f505f6018419a8333005a11e42f08e0e824f018407a812703662f3c6c8412785f6049c07a813f0ae204aa09fcf2d0332311a095c32d05f603d409381b3027e01840c181e7065a03d42f8812b03320c2c733838f0d21049e07a832d05f607b41578127022e0b6c03081f3989217c42bb8527066907b607a81b3051a17842f38e0f00c106f64ea862d13d627644f8834f13a1054e1b6836f129903d607a82fb00c20cb40a98303050e06fc0f681f3184206f426d82ac83e717c40eb860d050e0834432836118f107b60a980610c1a0bec07a81ed065a06fc791847b12a107b61968061037e0c0c3068287189217c40a682ad08e621943cf81d110c214f45db885e837b308428684aa82a70cb407a81bf0382054c0de85f10b86163c0c8c1cb0b89054e0a981ed01ea0bec030832d037e04fc0c881e7855e179c730419181ea0b6c0a98057065a0bec0df813f00c231240fa81e705721f8c2bb415385f60cb40f982b281eb0bec0308c4900c2064414381b100120c0c07a82fb065a2e843bb8d4d02a506f619683270fea1d720c8c0f517420bec030832d1a920644796824d037906462cc81911bca3c2c27f424d9c9e13fa106c2ad1bd903d617d80f51892018207ac0f5174107ce03087990bce17840f5cdad095d03d62b880f4837b064446882ae832336b4255418f8c1214942ad40f585f6018407a818f06060a1c0a58152831f0cb417d80f500be0d440c783491c9e09cc6b885c50b2e0e3c17d80f5031e0cb41a88e4f1ae20d2413985c50b2e0aaa0c7c32d06a201841938d7d1e5a36b462e881e81eb0bec6af806101ea0c0c00481b1050e054c6a684731e49054e3068dec81eb0cb417d835116ee03d41a4413f9b5a3d040a740f585f6355c0fa832d0be23bbc17d8f2d01ea122c1c740f59abe35c407a412d91fa0dbc46d412198be3c3462b40cb9ca2221a059c02d0729018606582fb0166018419682b30366041a065cd5d016704842b6806102420bfc0dc81b3065a185c2f082af0256188417681530b4602cc2f8821506a206240ca80cb0b062d9c5a7873a8197048417f86170b4602cc19685e1055e01841a88195036e0bb412487eb042a06e40d9812b0c420414065845d05c50486059899d00c1032e0658301071d044e50089d3087627d2065c4e309ca0e3a059c11300c20cb4090856b025a04ac05980cb091d04b62b5811306160e3a090c11300c2138c272856b071d046e132835082270cb408985f11ddd044e2b5811300c2138c26f81b30c4216dc14c82fb1a9215c410a81ed03ce06640ce818f1df63cb40a9818308ce0934504411380c20cb417d81990565018617d8060819711d402d877707250186065805f065a0184071812c80c3032c02f832d0be201842c78eef0eee197c39a8d9d1abe35c427d80bb01be07cc0f3820d0ae2085401681c902a205dc39d40cf981e0d0c53d82d480c3032c02f832d0be20d9c5a58113019e018433f83030f32355c15982490bce1784145837f041a32fc2bb811b17aa08840b781bd1acd046e2ca8eb901df154c110406181960d9c08980cf065a2d2c02f85f103da07d40f382b10492083451f835d01de3cb4157848f0bc20182077c32d06ce2d2c0f680cb0226017c0fa82b10492046c05581e7041a0d7451f857702a608540ef80cf0be20a64152854d1d7216340b78ef908ce04846998505061a11f47c080ee824304fc0f582fc8227168c1968367169615b40658f4f1ed623545fd8e65197e))))) (q (q (q (ReplayFast.packedGroup 6 0xbb47b187f70b3618340f7840f029a0b24600440f8bde0d2c39a8d6309650bb67b183470fee166c0dd84bb0366054c0f78265842a103a0ebc1d70372099419682ed08723e02252c5d7103d10e62b1860f09490bb60eb868b1f0209960d981d7865a14b421c826503ae182c2b1820f0aaa0704176428d841e182c3308e6b02a1075e2d0832f022e183c2bb828d0266296c3148b5f159a075c2328a5684cb10e413285631f010bb65a482978b620bb2132c153043a085421c832d0c1e14b416f85770fee3d8c1a3829704ca13560e084bf819a113416042658a5a0e3c30781531abe35c41328cd2852f166c11b854b0b6e0a5c2328d5f11c635c464d8cef1a022ecc6908c2b04b20ec401a8c8888730cb421c84bf037e158c2aa44bf8b42183c29685771ebe1fdc0dd8347097711240c844a58c5218c440b89e314e619745264439837e183c16f815303de08545d0840f9ebe1fdc0dd8347019a207c2ee89ab17f50e5600b8029072a3cea1f3c087002e00a404180891f220e5420643e58b42070426e844f1ec6144c1a384f902ea326c6a8434f819a345c27c87bf16fa179c528434980560a441048eea865b15cc1968554868b33440de848e865b15cc196409d89ca02742074327989631146278c4d18a60c9c2dd85c2864f036c06b8b98856f086c7b14263846a06cc0dc84ba846b045c11a862904c618c41934263856e08d2109c59309c221ac76d8d7f168607941094235822e0d1411a8263051b0cbc1464345846a0d141a443238b42137434c8d610bb6175c1914345868a183c5d0832d068b18a413183450c1e0d3c2b988ec869308d442882630c1e2f8c1a2c7f708a20cec6464235868a15541a282350692098c27085ef0c52164c3e4826319d2164c2ac81e307ce18bc3a389cd0c2a12941b48865109e397c6cb816a869321441a2c34907ca0d1411a43e783c61d7a1a4c235101a0d161318c9906890a962cc8451069108d611a8555065a08d611a83e5101908d61f38629046a06fc44442358c5215640f18747054a17e413f8615191606fc483856104690f9e131876d08a2137431487fb0bf6261c1f38899097e144a1f3c97d0c2a1d1c382853d0e810f963148bd903c60f921a2c4510eba16641a4432384620ca45dc86930689098e08b826285130a246b28063005a05da160c7f7191a3d8c2d681c11a49098e314826305820b8419181bf17550b0640681bf0645098e314815304c60b043078ba103be0f963188bab04fe0dee64583038ac629ca160c2c106590b367328f568583054c0ef82c10ac626ec63686b10e5a15cc3c285368583322c13f82a5837e22aa131c629059a06fc44e4243841234ba112c371090905a613f87710582041440a415382a60ccc0b48bcc83a71eec06e8e3b1ec6156c11082950ac6074c26a4169844a18a40b481530c1e18c45d0859b0f7615cc1bd89f7052a158c76e8a7307362932112c1530c52089431481530606183c5d0860f0b6e18c45f2895d03c602342b989f706da1fc468a83e70e4e1cbc39884390e461bdc34f86b307ca090c61f8f690d4a1a842b186890dd629cc6cd82630bea0a920b4c1530c1e05a45d042cd8c6226320b4c1530666183c4d381530ae6183c77a815309e20c0c18285730be6318c314865903c62f643dd8f5f01ba0a5411082cd02d11966314860f0c622f9440b89790cb2272a2f9c1530606045c314834f8c1e18c45f28817064e0d3a278c15309750c0e307811717c6054e0df815285fb078c0468bf8855b037476183c682a73e042b181530ae618a414fc8c7120e0e6c475428b855a361a0a9c15305160c0c199829f0ac60bf42b98f8309e218a411a84f3911221dc46f857d11e113c6309862916be25f44bb84f31331054e0df8152855b136c30688650eaa3b6c1bc812f0056009407882ad111612fe27c8d3082a7054c7c0445b85de116c7e1822088b703741304153837e0ccc7c1833305160c0c0a982fd0ac60a7c2b985f30c5212fc2788e0c85fb15cc6c3415386663e0c145829f05de0c0c17e857302a50a7e17787f71c763d8c0e08c9f03961134646415386660e3c099862916be08d461c8c4b053e078c0a9894485fb0a2c181880285f704240f185d10fe10a2e0df828b1f010ade0df82b6851706fc08b828b056f18a4191428b8ac60bec71d832f0f7615cc0df8bbf05161fdc19d428b837e15cc197859b022e183c646845b056e029400c82fd065e166c32f850f1c8a0a2a17ecd2b0cbe351459f8acd05fa2bf231bc48f1aa612347b5812e8c1311d45f445c9822e39522e1c3570df9169e0288bd08b4710543eb457982fe20ca17dc1170666183c2bc81bf0b46045c199857305f513c639484f08b47169c1998573022e168c5e645a7866615cc08b81bf1f06168e66086150e8e1ca431484f18b46156427845a392ee26643e389708af3269c30786290c622f8c5d5895d0af229ca278c96112961f1c4a742fb85f6361c278459788e61fa22c4c3ad1661160e3148b5e8af3078c620406380c62ee41eb455b9ec6357c06f8c9e8a9b11342e2454b8bde16540a2453d837e2d7a293c3710a6d149631788728a4711cc5e14501995610f2278c629097f23ac25f88c689d721c443644d58b4e05a221bc2f1086d132e2718019025205f224ac6290c1e125225dc62903051256317884b1476) (q (ReplayFast.packedGroup 6 0xd1c0e082f30aee0d0c17c428d85de0a3405a81c105de103c03c801902a2086416a440f816a0bcc1778f63038205bc71b840f086f0b541108151082300ac00c81fa881f082c066830b0a9a15da1e9c42119c502d617982ef03920f4c0bf83311bde02d42bb85470c16083c1a4820385de00846708343068e0ad467b825904061a24352840f10b2041c664440f99c233dc12c8b9b0442035c13a82371e2e135c66240b5868e0bbc01081b7019a103c5cd8859020e1eec05a440f804233dc2db8b2101ae02d411b868b0b3628e413e838f1b66285c3518d07183a34243278eb6816b0d0c05a43d39f320bcc17781c90042070c07383d2864f2d6c19343a580f20c246b443898372051a0ebc1d719590ace2c1883c83f30cbc05b41d78762180a05bcd8d08a9027e1d281f10ade167c5b1809f016e34d41c4822103ae147c15940b7841217b428e80b703f21b121c4c60d07110e965b181c11d8602da072c59f0bda3582010c021037e0392010c3a5081e00842b58f82874b3e0420742e5889e137434782e50a050e2e2d98c1a86fb3e7c066433d8a3a0e9408042b38b3a01bc018837d043a15120ffc56b0372312428081bf107a04cc0ff893105661ecc00042b39b2602342858a1883ff157c0df81dd89ba17b42ce87c90372147447982e5056607fc1c58d3705220774110833d05b9103e207856b081e15c401080e5037e23fa0f6c12f10ae00ac0f644098812221a207c0e5037e103c2b68411121910962f685910f9110462b68f6e881f00841798d4b14f910264678133107a02a4416887483db0acc65a81ec87cf14745d340e585e603941798021134d0e2e0ff80311a6e0e2c08043bd8c12275c6bd8ca6874b28ac0f64345925a264c0848a32824320ec316863314fd03d64a98109121d02d61988351036e0d1c17c4021804202d409080f50ef90aae0418017010e009c3dc87a303f60aaa090c2df068a0e9409083bc87a315c444d43bd85be0d141d280b518c6007c0f3c34703820be200fcc630b1e07040e582f90b8a082c228850f05aa007c68c81e702a10e9617980b500423dc21a2c0b500420d142b88d2887130a4c79b43838e163bda0b3c62b02cd049e09388f485f3163c06681cb142e076a176c29105d90a2e08b828a85cb164c06083d1088e1022145c1b90879099647588c711be19c4483420d8bc6179c39241bd86de25ca07ac60712d102d60df82f9037a008415a82e50d6e19ac05a8083002e021c01381170a5a214c10688550fee1ee40fd87a30ae61e243f78db901ea052c212420d816a00843ba41bd816a00842b285630fa903d61cd8824816b06fc05a857301ea02d601081bd022e0b7c1a285710366318c2b181d3041a0cbc2cd8f6306722f8c5f2810918f60dbc1458a71139209943e681df0e4e02d4125428b86de18b42608a850ce6121a106cbe317ca259c08481e304ca18b4502836f0419099653889c90a2e0e92106c62d098216fc4e741d38ae2205a0dec1bf05be06cc1458123068a06f41978d8304ca074a0dec3830b32048c6558c63022a2d0c0cc881f041206f40398411193e08320decc63033208242cc84e10bde08841a581bc87072d0c40f85730b1e0ef2145c021056a0b9435e864703660b7c1a28c630b1e15cc145832f0eee0ef40bc881f0bc614a44d1889303a50a2e2c78383051601cc0e585c50892086410e8347086d0a2e2c784e10bde0a2c1a58e69042a3342145c28b04410e0e08b82f31956119408e896717c62f9461681e3011a0e0c31e821d17fd0e0e1c18c431832000471f8b5487070e845ff434585e62e82089c11314ea29dc500412b82562a12176c1e513c10b161628a848043008417686290f050bb60df8b810043045c309838305da00841a2862909e6200a1a2c1b906890e0e3148c6300420bb41a28889113a078c45a82810c223e040dc843d11d623c42378de10ac6241a1a2c62903060bb608b82ec865b239437c42ed837e0bb2189c05703f50bb6309862905da06cc010860f0c6229745f18817102215f44ae42ed8c2618a43078be318c600845ec81b305be0084655860f03c618443188ba114ba204452689cb02da11bc140817905da13841898389192208241a2431386720c4c365854f06050bb627e81531886284c0468bf30ae6158c27689ff14e50a2e104838883af0a441048d8a831f319c3bf414596be18ac439409b8136132a04bc383078d008616f832f0042025c3fa812183823d8c1a384be812f00840eb832d022e183c29682df0aee151c10781bf03723d8c1a380970b42137469a821d024204cc1f38cbd0c522d7c1a58ac315162b042d18aca824317bc0a2409785be3d8c1a381b9038206fc08b860f0a5a0a2c22d838f0266303404b8089018a1d6423081210c5e1ff204bc1ef041e033427c8b510b62063a010c1d7065a0b7c2aa82ed012e008471d87bb0d2e156a010cf63068e1fdc22482ed065e183408b860f03ca07bc3bb896d0c5211ec4498f05004211e45af84af159a2fec73b409785be15547b183470b360cbc20781530f76025c2528db2881f0cb42aa81d705be0bb4207847b1ec60d1c3fb859b0c1a224c23c8439036e03344a487bf1bca171221cc7f7112607bc296838f0b360cbc6af8c9b1ae22fec6fe85c50b0233c2207c555081e1a2c0a9440f8aaa075c23985ef05be) (ReplayFast.packedGroup 6 0x18340e0807118c60bbc0008347037e007c08b801503720a2c01481c1012e03346248133056615dc05484d905820882054c4f90fb6187c5be8ba6812f033427c860d189201c42bb8c730fb606c426e87bf06be3a2a038c20f052d00a600f8001068e0bbc26a801f18c6079c000401f837e045c0138017004a00a40dc874b025e2fdc0fd801f0ae215cc3b68b830726054c2f182770eb20aaa00fcc63000206e43a58017022e06fc013834705de00840fd801f0c3e164c0a98071012e15d442f40978112021c2c68017004a04bc3a580c5017600a40cb839308c20abc3ac832680e3031417785b50ace065c077401f818a02240438e8703b5000600081bf05de045c00a802502a2388c330891e80030bbc3068001020612ba000c2ef02de0bbc1a882ef037e07b40f481c10c4607cc1058cd1000235043df4001829a06fc1778c63037207047b1828b03da07a431181f304160b741488c490a26007c000819900e2025a000c117026600847bd80a903620f1c0a9883d000230ec0b58c44803f318c1778f630c1a0e2c17781bf022e3d8c0f6801f189215dc19981fe83e705d4696851283db045c01382ef1ec61d2c00b81fb004a31240dc802105161d6409786991872054c3dc41e9837e18341778f6318c607a42f385db0bca05bc5ea41e985de3d8c00f860d1892070463182d7041e082c26c8e751c6e0df42bb40f581ea24e20e6c1c90c66072431588c7037e27da0e4c8c3140606fc69d41b793d206dc4f485710c5627920dbc62913cd065e00b82ba82fb060c48640fd85b6282a067c0810836376a04ec259032d00ce2b98032809b03f43da8a4e806715ac0e6817d08ce0c6477c826b013a06e42c7857103be021c2db811500320074019805b009a014c16884e3036e17041878c930b0a08542f185dd0366318c0a7896d1c1e033c5c688e3182e09641748bb2836f163c2e281b7039505f60be826d1e2e0cac32b417d8b1e171410d809d037202fc78b832b06a102762c784e50ad6045402d8053013a1034198805300ae0064168817d0466269208ac1cd022e07ea05ec47309c2182405e8c3d0ba6354c535810506d2045c4c5811503da249c0f481df185207220f6c4731da223e20f4c609108613842398d53022a00c408b898b187a041405e8a6b02fe04bc0f487270e621b0c35981ed12b60cbc2d081f31362328c12141f394f2092c111822d062227220f6c1e303930724150827f136107a623981171316174c1b480bd14d607a43f8895a83d30454421832f09c211cc6a98117187a084c0974115987a045447c41c99086246a0a2c41307b613da083c66b0dba128c2108cf316b103f63da81f281cb0fac71940cf8c4222f2059c019016502fe05f8e8c816b31a4248405d91b612dc473401580ea15bc03a833305de01d405a80210ada005452d81b9026620f4628401585de01d42f6805d040202d400a84db03820e9205ac56d05de00840e48202802b0bbc03a805d016a136c07280cf0abe15ac0dc843503d207dc29d85410a8607b400a405d843201d42b7805d00ea15b407e8a5b02660ccc17781b90ada008410140fd80ea0ccc03a80b5037201d402e82ef016a136c0728425041e15ac10a8101071a14fc29c81ec816b15b4177802103920ef42b5811305d5017603a856f00ea15b4177802100ba296c62880b50ad6267403a856b0a4902d62b68a5b05de008441e81b90419017603a80b5037201d405a84db01ca082407e82c7059e136c2f6821509ea0e8402e8539071a17a202ec05d002903f61778075016a136c072842509b2083c105816f0ad60f9a05ac56d05de00840e48333040501d607e8107054e01d405a80fd020e0a340a2834718e60bbc2ba802103720b941778021056a20f461d8c45189e096406d82c1046e09d43528689032e087461c42c185de00846228c3b0c7a00040b5c25900420ad410e8c390ea2065a03ac145051a041c07e80b500e20bbc7b180750372028c16a857502de054401581fb078605ac0a98408828b02d407e810705de00840dc8573028a0b0408382ef016a15d407e828d05f206e42b9814500420d1c6398c4f188a16f448442f985de3d8c21b428d820e03f405a828d054f06e4099428d841e0bbc2ba8021051a0d0c0dc82a705cb160c160ca4718a10a9e41e890511ba22cc47f889b11d211ac1408c371be10a36153828d0ae62282153c1b9041615d441e82ef004215d471b8c4518e634c42b98c4f061624242dd8c52851b15cc0dc80210929041e17780fd016a15d401085ef09b606e41468107040204e41b482a70ae6041411081df1ee2214415186b10e5a14dc462410785de03f405a857303720a342ba85a7020e085417281531ee10a3626d878b0e9e177c23b838506921992106c4fd11c63442101c4fd023a3442100c5df0419041e10a826081fb080405ac2c1041e0a341a180b505e60bbc01081b9038203f442c81071aba01e4184801902a205ec367827714b60c0207ec28d016a06e417782c10c160d24107854705e6008411082f9046e03f463286cf1ade1e2c52d8b9b19ee327467040fd86860bbc0108a7b06ca054407e878b14b632a462882030af205b443842f985de06e41a1802114c607ec7bc801900ae05440bd86cf04ee296c794820285830a341a380b50382033417982ef0aee113416080b5051a))) (q (ReplayFast.packedGroup 6 0x12c0e18069170d056e1b48ce119be001405f815b18de07040b18f990aea05fc0ca81890712300c64a84970e723aec36841c1817e00141b4815b18de337c5c383b70c8219ac3c68c950da2125c27e415b878e012e078804b02b604d20d8ce17170d063e52c881c823303041ec83e10452300a034c17f032a1ccc6014005800a336c67080691aba2e1c1dc8cfa80d3079c6718c4919c2001466d8d5d06ca2e1c63783b9093a06da002c00519c201a4671849b036e0ecc0ff4069817e001467088230c4203040348cdf075e06dc250815918dd01a62b886fa800b125c0c780bf19c235745c383b3036201a46ac81c119be105406c80050dce192c3e98c0300c23a62002c3d9031e016405f8ca5073a33741a980051dd20fcc65f8c7700ce300c29086430232193c64a80910da205fc6a68c6e83830ffc1f48c0303ee33720d8c0bf07220d7466e81f70411063e05f80f101e635dc6378c95031e125c3688d5919c207fc034c647076601a43e98cdf07fe300a0c7c0bf016633842b68822823303cc0c48061177902fe08c8ce1017e337c23e80c1075e083c24b8473045a03c4109850719c635740ee81591b5a129c5c38c030ece070c0c7803503ee05fc0948cdb0382337465181b0845b083c2398ce1017e337c1d78119095e181467d422580d2356436882238f1a3252109c20f092e338405f8cdf075e046423e88bf0992056c3898069170d083e67080bf19be0ebc08c811f036d046667080bf19be11f41d38119041e336c1e381e9031e084c60141e9894207a40ad8c6e8427083c05f83c702c606547cc420f82320e9c67080bf19be11f41c0837907862e1c104820b8416047e250836518dd046667080c1092e11cc6c7820f1da204a408c8d1f06120de45c38295180607dc66e8089023d083e05f8d8f092e0e9c6708cdf08fa03041148c03031e336c1bc83c3170e082e03481f70e26337426485071102338a0c7c81d00820f840c741e98942215c637411f9102246c72684aa817f03040f480bf19b6047c74d8ce319c20eac24d8597036d047e05f8cdb041633741ab81e908fa03041d38ce1041e049408f8229180601041ef83730dae1b6c36e864b0fa62e1c4078a6718dd083e05f820b19ba08341d38cdb06ae11f424b87190342300c02083df06e61b5c36e8ca48417082c670420d89fa238c671420b83d20304213845f08c602fc1eb8ef3005a1234105849709422014637420b8342300c1d38cdb078a17045c38ce50fa6108c32086dd17d502fe1df80be84130a5460142038f2e133205fc1e901823384245805915ea02fc22e8e9b1a5a338c66e849b1cce15ec60181f703ff35745c341f7876607c20f6c6d1192907a667081e907fe0e041fe83e91806251c66e81ed1aba05645c38c6f03e70ecc25081f19f3a1f4a0f6c0c1186507a66708cdb0ba611cc709878d06ca338c64a8c6f093a29643e141e79aaa185a0f0c0dd159218f2088c0c10612087466d8cb906aa011423f881d0dbe1b646d2863906ee078408841dd80a206540308d6a83b7030418441c1892e2bd41b1876919b906c6044805915ea30020ccc0d5088202420cbc3e10afd05c608b8132826b045c09a416b87b20f747bd8cdc818305c40cb8cdb0182335c0718b8719c205ac0738cdf0fa639c4320864b04761b543808cd51ae633942c0801319b9065e0608cd701c62e1c0b58e71046e08fc11d8cb919aa016c0cb416f88263372060c0c101ce337c1ec83dd07c233747bd8cda81bf125c65240c181ce337c67180c10a0e3382060cce301be300c07180c102de3372060c0e3170e00d40738cdf082e05ac3f980e719be03041ec83e11072336a0cbc543022905c606f8c0282df2e1c01a80e719be105c511816b81ce337c67083bb01c62e1a095c11519a9040e0bb8c9481eb39c411d858119a903be1f888b8817724140df812a8153326c3dd409f8fb2098c41e409781ba06d442c4071822e144c26f887900e2054c19d86230c3e021c00b808910d23962038c57110f201c4400833a80e3027c34788790ae6025c296824900e2077c28984df015202ec07782250b9a174429a40ef93ba03bc39886b305460a84010827f135903be3e385ab146902ee384870d0e5a1acc1cc409f812e15cc3478879130a25d44bd896f013e11b411287090e5a16ac3e38996812f01c42b9851309be1a3c43c80971322244c4c2897512f625bc236836b013e1f2c0f88938813f1a3c28984df0151025e347807103be15cc28984df10f215ac124892b14be28c42368109090a1c3435982a30542008413f89b680e315ac2b988790d1e0e3c28984df0c46187c2b88563049201c404b809f199a1a4406e8d5d04a635d407a8c5a812f15c42b1807104920e3c04b82b8815306fc41e409799f2332c06e8d5d043e094c6118c59012e341204fc8790d1e144c26f85730ae2158c1d78070812f08fc14d893880e325bc4fc89d3122a27744f689fd02120a1a008c4230a9237240b8801100063ec41cf40298042263c53e401f937a098c4da4001822e06fc00f801500020d1c1778c6303720a2c01480710a3a16442b7855f013e2e9c0ee8f17067901c60148117037e0bbc0dc801f002a0a2c0998c4900020d1c010809705da0cbc2ca81c100e20acc56285771a8a0f941a782ad103101c63068070812f045c0df801f002a) (q (ReplayFast.packedGroup 6 0xf40608550807b2e1c01e8cb9018216dc22885c119ae339406b825d0e3e1924353868504f2300c11b8f26807b0efc00280c100b6150c045844d08a200f41c788d51cca2232045c54300b600141df80af071e235404540af8182154466e83bf000a30ec57a83d907fe0ff42238c03015e05fc0c08c951a8a351c5e481790636338c12a8cd9083a06bc0fe40af81a2001461d803718a9022e73288ca807b0fec22f84db071d003e66b803d170e003c045805b0a860d6c3958237047604aa045c0df007b001461d803d01d631bc07b800e807b003c0578cdf000a30ec01e808b19c203941d780b9170e067c3e9872b07b2190c11b8da5021a042c23e8299082a046465c8d9503c616046728113071e15d408f86310b72110a08fc8ff036624aa089c3330ada15bc38381128233150c7ad40b999be003c67080e5075e001461d803d01720f6408c810d0cd21c547bd8ce30936141c264411981720f64007804f01ca0d7423e8e7e8173337c20a800f19c203941d780d5000a30ec01e80910ca219543338701021a10fc23e84b5078602e40db40e599c2337c06a8005187600f466e83dd01221944333810d075e001461d803d19be338466e83dd01aa024432a8701082610fc25a8768801f337c66d83a919be336c0028c3b19c21ce4328866701aa11fc72e800f032d02be66f80d5000a30ec01e8ce101ca336c1da847f0e72065c328800f015d039667085b719be001461d803d075e10540cc83d907ba33740728f7b19be105467083af0b6e338c24d8507036e110c1e18b8681cb337c2db8ce1082a001461d803d01ca338c255850708862e1c07bc15d03b503962db8ce1082a001461d803d075e05ac0cc40df970e32e43a98cd6818f0fd40608ec3000a202c0608005018e01541fa835d0ade0e5a063c3f51d86202c77440b99dd2300c06a80b906ba1054060804f00f2057424b8089018231bc2558c5d085a05d412a800b0356336464f8d250fb902e61d78ce0816303ac25180c716b101a63e18ced1cb90166606815280670edc7028144801b04cc09880571aad001602c8cdb19c201a400285050756003423e84db091a03dc0198c6f09423ddc387866b0da2040a019c005001a01644328364801b01a400280c101be00cc6018cb7001a31bc07880b91c3d003606f8069000a338402c8cdb0756128400681b7089e056c1e3400d99c2128409d80df018201a40198c03196e168402c8cdb000a2bd4255832f001a350c64a818f19bd00ce06f8ce100b2336c1d580050162337c227803318de12840db850f0955037e06080690452300c0588cdf000a00cc63780df0a1e0f4a019c0b119be338402c8cdb075601a4002876f170e1f4c32086dd0f8600ca06fc06919c2016466d83ab000a14142508e830dc6356438986d1099e32540a980f3034102c6670805919b60eac03480050a0a105408c80d501ca10fc5c386ff009637647168c6e80b33384034800500b2337c0708c030162337406f8b8703ee126c01940df80b2337c1e08d5c8163016469e8cde80b3338403480c1075e037c02c86ff0c8a04d466e80b118061f4c0ad8b8681630fd4114405981be04dc67083af082a016403480050a0a05c45c380d9016210fc60183d90fa60e5c32387130a86054c08f84ce82e3037c034815b82c605c209bc069022e20fa09acce1075e3764652811f892e047a06fcce1075e105403480050a0a030409a835d0c1233747618c0301aa0f7409b843f170e1bfc0c98dd901bd04d623e8ce1075e056c0c98b8701b204d406c8ce1075e10540028505016210fc60183d90415064e67083af03d205be1e181b682b7122423e8ce1075e10540028505092e132438787110dba1bfc6528cdd0fd210b4440884907b2300c06a843e826f33841dd87d30c961c0406880050a0a10fc20c841319ca337407a8cd6816301a40708cdf018208a467080050a0a03641dd80b0826b06c437f40e580d200142828119076e381427b40bf87663382058c3d907ea05bc21f406983720012020cce504ba335a019c50f19c5001657a80bf000a0e9c034813519b6056c09b817f00660f641f78c030082067c5c3804b19c231bc25080b10122194433786d1192a064c07240b1800a01a41d3813702fe00cc1ec815b07de300c09a8cdb0082067c5c38ce1017e012c63784a101622fac37181891ab207b20cfc7d301a23a5a019c13702fe01a40ad8427000a0e9c0608463033e300c1e28b8719ae1cac11b823f047632e40198cd4833f04dc034815b084e067a09bc15b00d2030409b83ef045104de09b8b87017e05c403b8004826f001403483a718061f4c32486a70c86193c0ad8427018204dc65c81c108c60f640498cd6838316dc2e08cd719ca09743424137800a01a40ad8427017e030402b83a7022e15bc2b9813708c600ac1ec81fb046e39c20d0c1170f51056e0ad8ce0833f014420181a115ea067a0adc0bf02b6012c5c38cdd00d200141d381c1180607c424b849b1e5e338a0e0c19500a202fc6a6815b99ba01a400283a718de0f146708b87094207c46528c030dc63564368800d192904d603483bf000901a605f806919b601640ad80f102b204d20adcc6f19be33840348cdb000a12841e18225170d050636e866b073a003c0a040698446056c6718ce119be01a4637849d031d01a605f80c102b2) (ReplayFast.packedGroup 6 0x329418e80e10dc61b6466d8713100e11fc1ec80590999004e24b8ce10936338c01980131e5e337a009cce1007a00540198d4f170e0ecc0028c3b006e03040e18499093e125c0058cdd06b2106c040801301b200b466d8067097a12d432086430dba193c6d28f750082055c77e801901d2325431a810f1502146c1418c030c7e1cfc3798bbb18e21aac35a883702d226b47b98e688083338401e80150066353c5c383b3000a30ec01b80d900ce190c327801319b603040e18af50292010460186f3177601542038c7106963d8a020c00b19ba001461d8a81020500ce670849b19c6005424b803d0016337420d8af50a0a143c66f83af005a2e1c0ae8155004b0804012402d801633740028c3b006e0364019806719b6192c380843f07b20f743798c02804b00143c58ce11876055453d8c0f05e6002464a883d097223840b688ac802b00545c3817f092e00f4670849b19c6009400c8151036a00b47978c0319be01540098cda804b338424d8ce3092e00f40028af5004a13f40da81550402307c4538a5a804b338424d8ce3002a125c01281b3041900b6797800e804b05fc01e800515ea06d426f850f02aa054400783c7040200b4601848f0ed636cc2038396802b125c01e800502ba05540a88efb004a005201ecc6f0bfe002c66e8359083600f40208b610cd901060058cdd18de00f41ac841b0082001461d80eb01021f143688e1d056a325466c821d1972010c1e686ef0c76071c7628cd4808331bc0058cdd000a30ec5c38037008201140328ca4808b02fc5c340418bfe31ba009c00b19ba0edc32086d5002500f60028c3b18de03ac0058cdd08360f640208cdf00a6336c1ef8c0300922e1c3bc803d19c610a42878045092e13ea022c0451d06019637186e71ab2192c0568f0e8093001461d80eb0016337420d804901ba12040bf8c9519c206941d584a11cba0504331405398de010466f83d9018201946018069170e0f0404b8ce3035a014c0698cd6812f143c74d405380d22e1c67084a10782001461d80eb0016337420d808101823c3c370866f00a6335c23087b108563392034c00b19ba07cc670406598de010466f83d90016337420d800518762bd4070818b192a069466b8065170e00dc06b8ce10766128403381410c810196070819b033a0f0404b8e6708b901061ec800b19ba0f741ed8c0319b60154379848102fe325404581a5000a30ec075800b19ba0194336866f0cf2033c0b9825509a2338c64d8431008101960d28005187617fc78740538b82010201ecb59094619d43738e828017002c601803d0092014c6718ce1000a30ec060849b00ca02941ec83ef07ea337c66d881d18ce201a032c05319c6338424d803d000a30ec0328c9501da002c601817f00d2336c0638d3d19be0ebc0b7403d80a6338c1e48b87007a035c66b40798936001461d80e102a6336c23f82030f85014e029800b180601e41fc83f715ea358203cc00b1806014c1fa8cdb07de337c1fc83d901822bd403c8db3014501e60028c3b19c201245c383b70c861b644034053885a002c60180c100a621140534053800a30ec03c8cdb008a019464a80ed00fa002c60180c1046e02bc0298cb902ea09541158cd5038e089c34a83550c7502be0058c03018202940ce833715ea3a1203cc00b1806030457a8f2718263b0c19b8e8480cb002c6018ce1011203040328cdf00f2338c21680cd1092095466d83b5015e05fc0bb8179003203fc05280a306520f6411b8c8719ca335c20c85bb1e9902be0328cdf19c2002c601807919c610b44248cdb000a30ec0578c6f01d6397433186dd1c5902be0058c030316120a03cc00b1806062c057800b18060f240328cdf00f2338428384e9000a30ec06e83f507ee336c427847f0a262462057c00b18060f240328cdf00f23384283841702fe03741ec83f519b60ed4057843f0dfe37643e140af80ca337c045c0db19ad01e65c380d9007901960058c030316216a005cce1000a30ec03c8b8701a2002c64a818105b2003c69e8cda801701e45c38ce107661f4c32387130792019467180051876002c69e8e1319b6125c23f8fac80170f2403c806519c62e1c67083b3085a034466f800f02fe120c27f800b18dd01e6670807919b634f466f83af011501e667080b9009e31bc250800518760eac05780b10116338c5f58d4708461704672404f99c2001461d80c102ba01e400c804f02a2336c76e8c3081730e9c1e2808a816311fc7d786e2815f3b346ad87c2811733840028c3b19be003c06a817f030232542418c6f00161cdc67185070115002e2508415000a30ec0608af50a0a022c671817502ee14340bc8255005a002c44081ab1c820c6c66c408b894210540d6810701621c3c31484ce80cb2e1c068803d99c233740028c3b170e00dc01e8cdf0776141c20b80670886190436e80af00ca022a057ccdd085e16e4672406599c200f466f8507170e0eec20b8005187600dc033864b0e0210fc1ec8838807b33840028c3b170e00dc0608427007a019422f83a700ce190436e83bf01163382032c427000a30ec01b80c115ea0f641f783eb07d20fb46018cdb0772019c0cf864102fe0604366866b192a3b345e48c6f04aa0d2c7568cd719b20c3407a81af067e189c672403d99c2001461d8b87006e019432086dd007a022e3e18cda807b)))) (q (q (ReplayFast.packedGroup 6 0x2dc038854b102602fc36480c10fbe01a43ff879500fa020403d88351d8e1c7434181850f6e0a242ae85150a3a077c426837118c10306197807d00fe1d2418a83170f6e0ce4142818d0f9d02fe03e80810e363b1c41a40b7837201c204bc1170f6d01c600c885d0c5a2102031c369010201ec03f879b109a30bc1c387fe80631fdc056402f8bc611dc23a802f00c601c401840418172183c5f28015008218a4307863106062e82020c0b70082203430781e3191618c413f8281012e318c02140b7822e18a41318c630042183c40681e30ab218c45d08747178202dc14088ed1916158453940b98c6218a40bf82350042183c08b804903c62e84631804305020dea05bc0210c2a172c2e38b7a816b098c5e640b18bde25b459040af9c9e3492056c0870112030c062897e80a3166c05b402f805e16542958050812b021c0564051845e02b2009c595022e0254149801300a232ac751812e80a3004c02b859500a22f7a009c01303de004c13080551db902b62c388d30b15029e2ca8ea280271654751809505220a4c2ca8013014e32ac2f28cbf0b161d8413082ef0ab5029e04a8291065e165400982510169004e04a85e5022e029c3a58012814f025414880b5012a0a4414987610bca029c2ca8cbf1bca1612053c095014e0b0c1648f62814f11cc77040a5853a012204ac60d08e63e4c3cf8529065e025423d80a4812b11ec04a40a597ce224a04ac0a50b2a183419784730bde09446008261012a015439a8492814b183408b879f0a5614a4053832f08e617bc5f3841f180204a405240a7829a183479140a58b2a2f9c0c386e5137e04ba02ec1330916045c21d8132808b2b14312402d82ee073a00cc3070ae2045c00c803d037e262400cc019037e31242b880a7149215c4022802d003206fc514402d805a029c2b88575039215b402e827f003214bc0df812080bb15c4053856518920bcc05240458ae202b405386170bbe312402285750391011609c84fd02c2174c1d3804508ba075a00cc571015a029c30b85df189215d40e480190272174c022845d02c213f40eb4019814e15c42ba81c91892017405385710aea07242b680ad0532006405781b9026602c2057c0a70ae215d42b680ad189202ba058c12d18b502be0e4816109fa04b468d40ad8ae202b4053856d14fe23f40df862d14d102b662480a7015a0bcc2b88565014b15d405281c8815b15c413f802d0a2e0da400c80ad0e1614ca056c0a70a5a077c0f180ad12ca22140df862d12b102b605688370b4210145ef40ad865e15d430b85df0aca0bcc1c78e650b5e357407188a7091e2eec0d140a78c5615d40168565189216dc0e6863307360a7c0df8a4c808b3574248402d8ae2029c2b2802d0089029e2b880a70aca06fc48140a78aca18ac0df8906808b29cc3158a6e805b18b405340198032185c2f081051dae159401689990ae202b2016c0af005a00642b281b3016206fc02240b18aca006401680af036618b44978109146d01160228922815f00b400c86170bc2041476b8565074606e4093402d8ae200b2056c62b132900b608286170bbe00642b2878b005a29cc053c633150500b608286170bbe00642b2878b0c5618b453740198ae2312401680190c2e04142ef80a70f16059c52440a7848e2892016c5710aea0e6c0e64019805a029c0848019189224840d988ea803311f40538109005a185c2f081051dae159462485750ada02b40d98018815b11f448b86710689029e01686170bc2041476b8c49130615d42b689710ce2264a016c0a7037211f430b85e1020a3b5c2b28c490aea06fc01640a78c2e17840828ed7014e02b462481090ae218ac48e81b311cd02b631585710aea0e6c0e440a78c5a0122052c9b9073626ba006c0f31d56062400640a380b6172204dc0150175025e13189b0811724f4131893e80f301e44598629116901e645a862b0ae222c2027c8c7009e15c46694071866e026a034c54b0645019613982e680b30e9c065405380721ebc04e404f8c560722024c989101a15c44c5404582120022021c9cb178227242b8862b138d01065218262807b223c40183d08067318c131402d81de0e8c1cd8890804b144428680710b8900760108263112900661328900802b00841314013804e021c00b808903f616542c5400f805e00740fd400b81ae3bfc01c8e0a8013074c5144005807a002400283c5009d00165c380bf000a30ec01b801300163ee466e4009801200f41d3804f06b5002666f808b007a001461d800b19ba004c65286e70c9622ec5c3815d001205fc0078c03031632540768cdf010204446704009802600f40058cdd000a30ec0048cdf002a353c5c3835b006e036416540158012337c009803d0016337457a8505002a006460180d507ba12c41d3804e803303740f08405179500560048cdf0016337420d8b8706b600b2004c013007a002c66e800518760054282850f0a2233846718009003205745c381f70766300c65280e10dc6336c389867a8033002c66e8005187605540a78f1d1db603ec64a8ed709a213aa004c015007a2bd400c8025002a00640028009183e144461d8edb0565006600a850f19c63384009803d00163374060815d02962e1c0fb83b3180606dc2278c0d00f10056009803d001633741ac8005187603046a78b87006e33840fb83b31806) (q (ReplayFast.packedGroup 6 0x46024803f074e00ec008861b0c32011c57683bf166202b401c8afd042e2c8407e8f3b00d100e601c8b151036190436e83550c8a035c2ea85d904b2014c3a280c5056a2cfc0748e79167a12a4210815701823a0c09e8ad2808f012401f83a70076004403183bf008e021c044806b0dba36c405080911f66002c57840a195be097c570409195e62c441aa80a0810f004401f803b0092018c1df8047010e02260738c9e810f021c035c64100d5021e13783bf074e1b74048808716061f043e183551eea125c584839f160a108c0448c731a062c2a048c3a715ce3dd43e18ae915de022464940878dba0e9c0e3808716220d543e080c3092e128407481a9159d021e1d380d704ae08e46ee806680d309bc07380cc80c73ed401d8e6f007e116401d85d70c32327c2c340498076018c02485471cb6018c02485470bae186406c8217152e0084695858680c7175c30c842708561612024c03f077e0044550803b074e17b42f585ef0ace396c5528091042e2a5c071809b037e28ba01fc03b002217b42f5804f0aee151c01f8aa1192e2a3c5508a950c3617b430e85ef0c320e3c1ff83d9072a094c54480490126111c22986510d1203347d9826f152100fe008804f0bda17bc031808700d100ee01d8567007d02e60b285a680d70e9c03540ad874e151c5508b15077e00e406b8b3100ce0d5432086dd1b620e7c2118b3f0aa62bf4050c1c517a500fe00885ed0bde013c031803f154201a658a83ad16620e3c1ff83d900d22aea01fc04f0bda17bc0438a951532096c1d58a9b071e0fa41ff83d9153a2a2420d803f01a608fc39e81af1a8e2a8a043c3b3009d01a611f82fe80c72a3c1d98aec8093013c2f780b91f4900ee01d80491f6a1754008861b0bda17ac2ec8577074e113c1b084a9008e0284034806315de2c5c12d80870356069c6398ad515ba3bf44c08a7a810f2c5c06b80670c8a031c0678423166e2d042c0800b1611018e0d7808716222cc406b825b0842126c0314069961e01a406b8eb2810f06bc0438b1501ae096c21080c6810f021c03386410dba1f0a043c0d7010e0a543c98ac281432a5454d8a9915422a8c12d84210f8606bc3c98dd901822a2c06982951511024654d8a8f0e8a2a42043c0d701a22ac2034cb2716561f0c59640498c3202b201dc5d70c3200ec04380890b1500ee2f585ed0aee0e9c0088103008e324c2878a2d07b200ec5888a95162a1f945618069156203443e98dfb009100ee00881030076011e07b8a9b008e2a3a01dcc930a1e28b41ec85eb0bda15dc1d38103002200ec5478ae715da035c03386430c9e1b644038abf00922aac034c0a11b2d01262878c930a12024403f817f04d201a40b282208077324c2878a2d07b20954081803b01be0124050c50f01423d7c03440498a1e17b402485eb0bda0b8c2f585f10201037e1ec85eb0bda15dc1d380110c3a18642f88253156e2a2455d835501ae019c32186d906ea037c080cdc109de18ac0f1899e81bf005406f826305ea2aca01dc0930ca61a9c06a4011843600ec0838a9b0022013c1d98b30802300ec0838a9b020200841d3821515f200445998fbf01fd041e1df861b0bda175c2ea85eb0bde18641c7839501fe2f5a081c5ed0bd60efc2bb410180762c6c54b83bf009e0ecc590403b8076040454b8215000a2c3406b8b250bda175c2ea85eb17ae0e9c13341019f6e038a01dc3690c361864215803b01fa3cec07f403b842a17542ed8b0d152e001406b803b075a013c40d85670c822c8436e87c3164639e416b8b19020216045808e53057e2b446d6807c82032a5c58680d7163a050c16940ff8c3a046a07ec0e3037e283207dc2e1126d03de01d803915cd03d61d98b3881e706fc41140ef8366038a075c5eb037e07d2072c16300f9038e2f885ed0bd6007600e807081c317bc2f58a1f0c5605f206fc5ed0bde235c020887c81bb012c03e40d995221524552404f803233ec0df804e81ab034c3a640b9898a0022052c32d01f901e62a4800480bf18c405240498c6218bc3b2804112b1010e3078043174206fc314862f1216010e00086310c52183c021895d008215ac4d3404380be318c02186290c62004c00480210306045c0d9804910221abc040405f98c6010c31880210c52183c0008a4d0bee185447d84c307aa163c02f85a50ad201244088a6d050202e44ae832f1b06158452e815314e611bc0ef8de0808718c402181bf00f1032e2eb85ed1e7d018e031865a818f018c6cc402380c6008a062c0631e41030e03186348183018c6ed407d80fa2c82058c19d1b661a1c05840bf842234ac0ea8756816f0db40de4097837e01c2040c08100322992040c8f1037e333a03fc07f047a08fc57f407f95c208ec571407d8f262b1203dc3cf0552348a03ac117002601d201ec117007901c64868f6f1a521df415288ef000224342b5858f022e00f445485fd04fe158c05d8573119e23fc08b804f13fe11a423688dd0b4a136c31b406996ee324a031c0630c5201a40df878080d3018c3148631108d018e00c8097016e1e5403487a100fa01ec03f829907c601c419287df0e921b1c364869b0dea1a043cd8185109a204c0318241020101c603487a1017e02dc3ca807100fa020403d862509b620d433e8812817f01ec03f85f10bde17b43db8813109a02fc34e879a80d3) (ReplayFast.packedGroup 6 0x6fc004800701c6008400185d50c3a17ac2f785d900e6002c41183511f7e321c0ae84ac8017001c071800300e600847df8009000e038c001861d06a203fc6438d5d02ba2cf45668ad309460322004c00701d6038a003c0030bd603940388003164217542f785d90c522f1c06e84ae8007008c005804f0766002c0148003151a007c3c9800c800700a4003850f0016013c09d8003153617b42f585ef049a0dbc00440038052002c00185ed0baa17ac2f785d9071e114401ac4af104500a6005804f075e2a7a005caa1009e17b42f7800b071e00d2005c04f0762001c0018b3908a234fa003c0030bda17542f585ef0bb2001c0058023009e00a42548035071e0fa41ff83d908a2208c59a8abb08420d64026811d0082142432686d5079900d61d9858880532cf4011804f0766002a008c0e31641002e00380030baa17ac2f785d900162a84256801101e6008e2b980028017001c0058aa1003f2a54001861d0bd617bc30c85f10f262a2c0788d131e0a2a241298a8f047e3d6402c8457009d00462f585ef028e115c52d400b801600360ac8a8a80171e4c55040078006001c55085731dca013a003c0030c36144c2ea85eb0bde17642b984a9104500162b9804e800700141828005008e00fc01c8007002217bc2f8800315f6002c5658133001a05fc0ca8aeb0e862ae2005c0390022001c0018afb04b200140238f11007e17b42f585ef0be200dc03386410c92086c33b86a715d6002c02982b50c02027c1a6817f01aa2ca455c82bd03162b6c07681a70046031c0b985190796108423884d2801b3c442f685ef0be204cc03d817f032a08dc01a8ab8800700e42de8002800b000c00880471e2200fc0278039000e159c7db80e3163e00142dd8259164a038c30d861d0c320d4473c8b23082e003432086a10fa6019c13a8ab3006e08dc6cb8044801b038c2f78b9515b2003403e40038022011c788803f0072001c2f685eb00520bbc182834d003e015c11b800315ee096c13d86a50c8a1f4c03380370075000e2f685f104b209ec35286450d123a943e98067000600dc02a8abf158e104415f8e451579015e788827d0d4a19143448ea50fa6019c00180370076015410d8abe80ab17bc2f881331b5a065455480f9156900ee2f785f1155a00ec5604035806a023c3e940298022011c01f804f0072001c11081df0ace3c44014800504b209ec70b86a4805317ac2f8882f0bda17bc01080e30052007c13181b3013609fc4948382808f011c01f804f00220f1a023c0110c36186402a805700b6086c0318a97008e102a02dc03900aa016c02b8a8900d2001c548825900222a7c06d803f0bda17bc13c86a90e0201ac0f2806d07b20f743de89a9153901b630e861900ae00fc0088a9f0072036c02a8a8900b601a40038a9104b209e4354870100d6093c7a6882108262a942c08a9c80d717ac2f885ed0bde3d6c4b183d90c621112034c5ed046e08ec08a8a92808f038c0108a8900222a7c01c861d0bd618642dd8aa50b02093c549823b0c6606fc023895a80c7015410d8a9701c6004454f85ef082a00fc5508057151200e40038a9104b217b430e85eb0c3217c443187bd1eb626a411b824f153a0f747a681bb037e0d442dd8c9f014a2a942188fc080af015410d805701c62a5a02bc05700222a7c6fa8a9d0826015402d8039000e2a4412c803f0c32012412280691e9a0f640314069802200e42de8a9e80c706cc0fc405780aa016c11b804901c6086c54b4055800e00fc110805500ae2a8402785f10f2602e454540579542001c5478a910072175430e85eb0bde18642ec8253151208fc3a8887f013a0ad40f58db480ab001c1108aa10f260594545403f807e004454f83af154100fe00883b101e900e62f5803f00720154586816500e22c540dc80e080ab03bc01cc03f00222c4c54a800715e63c4401c86410cd617bc2f8805505be088402b87a9105603c456b8e7b159d01562f785f102660594586403f95861e4c58a403b832a04ca01cc06d07762c52005c00700222a7c57d8b1315d63c441a08fb2800f00ec008800700162c4c78885ed0bd615dc10b8215074e2c7c5758ea50042192469586a70ee62c1a005c217042a00440038f11007617b42f58577074e00fc695803900aa2c34572800b1601015630e8619049617ac07181bf13f6011e2f585ed011617c413180fa8073085401d800700223c4401f8d2b008e00e2024c1b318e1011e30e8619007634ac12585af06a2006c1038809017d00fe2f685eb0aee0e9c0108b0d15ca00fc11b82391602318c26c403f9d4a19243538b0d04fa16f4586400780222a7c54a803b0bae187430c8217042a2a5c54780211a562a4c1258239007e2a941388006807f17b42f585bb12c600544af403b802217b430e85eb0bde18642f8803b007e011c54f85530ace085c10a8aa5009e2a5c1298a8f075216ec0718a9b105e02cc02a829b036616a2023c03f046e00ec00885530ace0854027804907622cec12e8934807f004401f803b0aa6159c10a804f008e01261d88aea808f013c2f685d70bde18641d883ad165e1c7c1c7864307b2193c0498ab91bea161201fc03b002217b42f585f1153e154c10b8215154a2a5c54785bb005200546e0403b80222c4c54a83b10ace013a01cc07f15622aac11c8aae8023004401f844b1f69))) (q (q (ReplayFast.packedGroup 5 0x5c041828f03f60bdc0198763007600f45f0879080970bdc0258d850009012e76d871919560172024c4731aa61e92022c1bf00630064002402f805e02340184037808a00da023c3af009d01061dd804e80730e6c02740358982013a012c36d009d0056140827f00290046008859b004a00d2008c0050fee166c0dd81911ebe0cbc0d9800b0fee166c00880650892139a005c573009e002c00980390ac6010c020839b0c5a00da01cc32f19cd002e00580390d1615cc197859b008e32340088d83197601441188e4e808f00140dd87f7039500e63458f63060a2ddc7b18305056e357c0544001800200e2006c0010019011600088288087000405d404180020b1201fc001017900f600087b88077000440040378002292a019c0010f4500c600089c4805f00044a0401580022682005c001012d00160388001800200141b38bcc800300040054005802a045c13180430e8e1ca4018802f02a6077c29885cf0d5a001401f854b00bd00be0028033006200fc23a85e30b2a02540174033800a00c401f852d006e054c0198262806f00fc00280a703be001411a80430e8e1ca429b8369027208d402187470e5214c42e786ad022e017a019c15f036601d2002c2630066001402187470e5200c430780370a4e077c4ce8152806f00140188a1a806735e4002c005007e010c3a386ad00620e9c08b803703be00cc7a480b71bd6270a01bc32f0b36054c12982ef036606e4058403184c6010c3a3803d0062077c2ab4031807e16841978031006e1eec01d80990802064201bc03f006e155201ec11704c600fc307884b065e168443482ef06a20d1c01e844906fd00fe3148263007e0004020403f822e00fc1318c6300861d1c35680211276250c44485630366258448885731e8e013c4aa8cab0736255a01fcce904c6008402187470ab20cd201cc03900e100ee2cc8010807306fc4d340378b42137401a40038006028a01ac0031ac100a600187c88047000c0ec401f80060742008c0030c4900364cf8281139d002e19982631f0606fc05a400986de013a003c0070012006404b400980323282003c6290101000e00185ef001a012c001800900ee038c00580070baa17ac2f785d9043e159c10c8b25095e01e446c400d8006002403b80e3043e01f2004c0090006003400585d50bd617bc2ec81bf02ba00d2006c00301c6357403e400b8006002c10f8b2102ba038a005c011001a002a008c007167e2c5412e8ad3000616dc10e8aed043e08645908afd01c61f8403786890d4a1a1455d820500910036001821f00ee0042005c007000617542f582190195001e0038009843e000a003c00701c6) (ReplayFast.packedGroup 4 0x2e1401080010036002c0df802598d604fc0168be5004a0ac200ec4e1003a0ff438c401d89c200a401584e1170a0084000800310d63b6c1b48105002a2e145a64015802206fc6358be3005a1fc400a870a801b2e140108001004e138408b802f003a21ac76d8369020a06fc01f8be3174200b43168599005214dc006870a805f00c40df8117170a00840008305198e00b65f18ba103c600446354027804e00ae5c28004804f2e1401080010036361401388651dba1c6409281230c3e188c01580ab17ca31ac5f1813f004a0bf2015cd8504a606ec1144027803601841b48b851b0a008400081bf17ca009c6358be3027e078c1584027970a002c5d040238042006c02440218ad6005a00fc02b0059006e2b98017808a004e5c28ba0800f30443ce804116ad000e001856d19560012001c11705ee000c015801b08e6012c00984e109c602ac306801f0046001c26d8623063e05ec01040038026005c3068473004e003c00185230009009e013804b09c6318c0bc40278096138400984e30742009a010c00118d62f940198020804f012c27184db17ca012c26d802f0002009c019c1e317c500be0098c6a804f012c2708013000e188c010c03306420084017802717e900ce010816d191e009e1788004802f012c270800709c6188c0098085004e)) (q (ReplayFast.packedGroup 3 0xc40df8b85005600840068013000e0004001801d001e0054435400f8006004c003800d005600743d68021060a36140078b850002006c01180250c3e38dc21985c5037602ba00ecd850042006c64c8325059a3b7400f8312800f001c00b400b808a2e82003cb85005600340108001037e00b40158305000e00ac6c28b85002218f400581bf001a006c00e813f18d62f94046804717f9001e0058433005606fc5c280111b0a003400d80030442158c695801d0742001c635401d970a0084000800310d6326400acc3d06d2041400a400d80360182005c01b00c2003400d801d0056002c0df845c8017003400e802b1b0a) (ReplayFast.packedGroup 2 0x3201145d08563008a07d402280010072010a000c001000600da000c00b000a06cc2b9856b001a001c0df80350002002408b800b00221fe426388ed05f62492006c1bf102d001e00281bf001600142b9856b000200240d981171f42045c5f1802d17ca17445e24003970a000c00880168007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24217 : (runProg 6 (evenMask 217) (s24217,get4 s24217 0) p24217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h35 h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24217 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5705,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1965,Z6959,Z1965,Z1965⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4777 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5862 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7283 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u65 Z431 65),(R (R Z4893 u12 12) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1434 84),Z6454,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7727 u88 88) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3696⟩,⟨⟨Z657,Z5388,Z657,Z657⟩,⟨Z1749,Z6794,Z1749,Z1749⟩,(R u117 Z2761 117),(R (R Z4047 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5758,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z7005 u108 108),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u126 Z3208 126)⟩,⟨⟨Z293,(R Z4802 u12 12),Z293,Z293⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6014 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u35 Z2198 35),Z7353,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3545⟩,⟨⟨Z480,(R Z5028 u127 127),Z480,Z480⟩,⟨(R Z1496 u125 125),(R Z6554 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),(R Z7843 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z696,Z5429,Z696,Z696⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z6852 u108 108),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,(R u126 Z2818 126),Z4247⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4667,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5793 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,Z7106,Z2053,Z2053⟩,Z3351⟩,⟨⟨(R u71 Z322 71),(R Z4843 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1365,Z6118,Z1365,Z1365⟩,⟨Z2253,(R Z7513 u88 88),Z2253,Z2253⟩,Z3587⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5233,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1578 u32 32),Z6706,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u116 Z2599 116),Z3837⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z5531 u127 127),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1857,(R Z6890 u88 88),Z1857,Z1857⟩,(R u116 Z2910 116),Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4735 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5827 u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2079,(R Z7163 u108 108),Z2079,Z2079⟩,Z3390⟩,⟨⟨(R u71 Z364 71),(R (R Z4868 u12 12) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1398,Z6354,Z1398,Z1398⟩,⟨(R u126 Z2391 126),(R Z7593 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨Z580,(R Z5306 u127 127),Z580,Z580⟩,⟨(R u65 Z1695 65),(R Z6744 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2698 116),(R Z3992 u12 12)⟩,⟨⟨Z873,(R Z5672 u109 109),Z873,Z873⟩,⟨Z1937,Z6918,Z1937,Z1937⟩,(R u121 Z2957 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4560 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),Z5710,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1971,(R Z6967 u108 108),Z1971,Z1971⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4783 u12 12) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),Z5954,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z7291,Z2171,Z2171⟩,Z3501⟩,⟨⟨Z459,(R Z4901 u12 12),Z459,Z459⟩,⟨(R u96 Z1439 96),Z6482,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u64 Z2462 64),(R Z7755 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3712⟩,⟨⟨(R u80 Z679 80),Z5400,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1756,Z6810,Z1756,Z1756⟩,(R (R u117 Z2769 117) u125 125),Z4068⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4620 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),Z5771,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),(R Z7027 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z297,(R Z4811 u12 12),Z297,Z297⟩,⟨Z1328,Z6034,Z1328,Z1328⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7358 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3551⟩,⟨⟨Z484,(R Z5041 u127 127),Z484,Z484⟩,⟨(R u126 Z1535 126),Z6582,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 (R u117 Z2550 117) 121),Z3776⟩,⟨⟨(R u7 Z720 7),Z5447,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 Z1819 35),Z6869,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R Z2849 u53 53),Z4254⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4672 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u88 88),Z5799,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2059,Z7128,Z2059,Z2059⟩,Z3357⟩,⟨⟨(R u71 Z329 71),(R Z4852 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,Z6138,Z1379,Z1379⟩,⟨(R Z2264 u12 12),(R Z7527 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3595⟩,⟨⟨Z522,Z5256,Z522,Z522⟩,⟨(R (R Z1605 u79 79) u127 127),Z6717,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u35 Z2632 35),Z3861⟩,⟨⟨(R u1 Z823 1),Z5570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,(R u57 Z2940 57),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4741 u12 12),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1167 71),Z5840,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z7203,Z2083,Z2083⟩,Z3420⟩,⟨⟨Z387,(R Z4874 u12 12),Z387,Z387⟩,⟨(R u96 Z1421 96),Z6378,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2401,(R Z7608 u108 108),Z2401,Z2401⟩,Z3658⟩,⟨⟨(R Z596 u108 108),(R Z5326 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1712,(R Z6753 u88 88),Z1712,Z1712⟩,(R u116 Z2704 116),(R Z4010 u12 12)⟩,⟨⟨(R u84 Z894 84),(R Z5679 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1951,Z6922,Z1951,Z1951⟩,(R (R u121 Z2964 121) u125 125),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z5736,Z969,Z969⟩,⟨Z1977,(R Z6978 u108 108),Z1977,Z1977⟩,(R u64 Z3078 64)⟩,⟨⟨Z269,(R Z4790 u12 12),Z269,Z269⟩,⟨(R u121 Z1276 121),Z5978,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),(R Z7316 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3517⟩,⟨⟨Z465,(R Z4936 u127 127),Z465,Z465⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6502 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u80 Z2495 80),(R Z7763 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3727⟩,⟨⟨Z683,Z5406,Z683,Z683⟩,⟨Z1760,(R (R Z6835 u88 88) u108 108),Z1760,Z1760⟩,(R u126 (R u117 Z2803 117) 126),Z4096⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4640 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z5777,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),Z7059,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z306 7),(R Z4823 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1339,(R Z6058 u88 88),Z1339,Z1339⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7388 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3568⟩,⟨⟨Z488,Z5054,Z488,Z488⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6614 u108 108),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3783⟩,⟨⟨(R u80 Z795 80),Z5492,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u35 Z1825 35),Z6875,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u117 Z2863 117),Z4303⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4691 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5810 u127 127),Z1127,Z1127⟩,⟨Z2070,(R Z7133 u108 108),Z2070,Z2070⟩,Z3375⟩,⟨⟨(R u7 Z335 7),(R Z4859 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z6194,Z1386,Z1386⟩,⟨Z2310,(R Z7561 u108 108),Z2310,Z2310⟩,Z3611⟩,⟨⟨(R Z541 u79 79),Z5270,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6726,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R u116 Z2644 116),Z3881⟩,⟨⟨(R u65 Z847 65),Z5656,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1900 117),Z6900,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2947 57),Z4364⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4746 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),Z5845,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z7223 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4882 u12 12) u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1426 96),Z6402,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,(R Z7634 u88 88),Z2413,Z2413⟩,Z3668⟩,⟨⟨Z620,(R Z5362 u127 127),Z620,Z620⟩,⟨Z1729,(R Z6760 u108 108),Z1729,Z1729⟩,(R u116 (R u84 Z2710 84) 116),(R (R Z4020 u12 12) u109 109)⟩,⟨⟨(R u84 Z903 84),Z5687,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1955,(R Z6928 u108 108),Z1955,Z1955⟩,(R u126 (R u121 Z2998 121) 126),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4590 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5750,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1987 7),(R Z6989 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z289,(R Z4796 u12 12),Z289,Z289⟩,⟨Z1288,Z5994,Z1288,Z1288⟩,⟨(R u35 Z2191 35),(R Z7332 u88 88),(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3530⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨Z1475,Z6534,Z1475,Z1475⟩,⟨(R u57 Z2521 57),Z7809,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3737⟩,⟨⟨(R u80 Z691 80),(R Z5411 u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1764,Z6843,Z1764,Z1764⟩,(R u126 Z2812 126),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4648 u109 109) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5786,Z1077,Z1077⟩,⟨Z2043,Z7085,Z2043,Z2043⟩,Z3319⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4839 u12 12),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨Z2245,Z7491,Z2245,Z2245⟩,Z3582⟩,⟨⟨Z492,Z5206,Z492,Z492⟩,⟨Z1553,(R Z6674 u108 108),Z1553,Z1553⟩,(R u116 Z2589 116),Z3824⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5500,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1833,Z6885,Z1833,Z1833⟩,(R u64 Z2886 64),Z4308⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4728 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5820 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z7147,Z2074,Z2074⟩,Z3384⟩,⟨⟨(R u7 Z341 7),(R Z4863 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z6254,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z7588,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3633⟩,⟨⟨(R u80 Z573 80),Z5295,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6735,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2657,(R Z3976 u12 12)⟩,⟨⟨(R u65 Z854 65),Z5665,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z6906 u88 88),Z1924,Z1924⟩,(R u121 Z2952 121),Z4396⟩⟩,⟨⟨⟨Z189,(R Z4769 u12 12),Z189,Z189⟩,⟨(R Z1205 u20 20),(R Z5852 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2123 121),Z7262,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z4887 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1430,Z6418,Z1430,Z1430⟩,⟨Z2432,(R Z7707 u88 88),Z2432,Z2432⟩,Z3679⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5375,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1740,Z6769,Z1740,Z1740⟩,(R u117 Z2749 117),(R Z4040 u12 12)⟩,⟨⟨Z909,Z5696,Z909,Z909⟩,⟨Z1960,Z6951,Z1960,Z1960⟩,(R u57 Z3022 57),Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4551 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5706 u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1966,Z6961,Z1966,Z1966⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4778 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5867 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7284,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3458⟩,⟨⟨Z436,(R Z4895 u12 12),Z436,Z436⟩,⟨Z1436,Z6462,Z1436,Z1436⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7738,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3707⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5389 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1751,(R Z6795 u88 88),Z1751,Z1751⟩,(R u117 Z2764 117),(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5759,Z1023,Z1023⟩,⟨(R u35 (R u7 Z1996 7) 35),Z7011,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,(R u126 Z3209 126)⟩,⟨⟨Z294,(R Z4804 u12 12),Z294,Z294⟩,⟨(R (R Z1314 u30 30) u58 58),Z6018,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u35 Z2207 35),Z7354,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3546⟩,⟨⟨Z481,Z5037,Z481,Z481⟩,⟨(R Z1498 u125 125),Z6558,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7847,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3757⟩,⟨⟨Z703,Z5444,Z703,Z703⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6858,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,Z2825,Z4248⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5794 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,Z7110,Z2055,Z2055⟩,Z3352⟩,⟨⟨(R u71 Z325 71),(R Z4846 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z6126 u88 88),Z1370,Z1370⟩,⟨Z2254,(R Z7517 u88 88),Z2254,Z2254⟩,Z3589⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5234 u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u96 Z1580 96),Z6713,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u116 Z2602 116),Z3841⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5532,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u116 Z1860 116),Z6891,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2916 116),Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4736 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5836 u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z7167 u108 108),Z2080,Z2080⟩,Z3412⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4869 u12 12),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z6358 u88 88),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2393 126),Z7594,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R u80 Z583 80),Z5310,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1703 65),Z6745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u84 Z2699 84) 116),(R Z3996 u12 12)⟩,⟨⟨Z882,Z5673,Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z6919,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4562,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),Z5715,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1974,Z6968,Z1974,Z1974⟩,(R u121 Z3059 121)⟩,⟨⟨Z247,(R Z4785 u12 12),Z247,Z247⟩,⟨(R u121 Z1270 121),Z5958,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z7308,Z2180,Z2180⟩,Z3503⟩,⟨⟨(R Z461 u12 12),(R (R Z4902 u12 12) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1440 84),Z6490,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2482,Z7756,Z2482,Z2482⟩,Z3713⟩,⟨⟨(R u80 Z680 80),Z5401,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1757,Z6813,Z1757,Z1757⟩,(R (R u117 Z2770 117) u125 125),Z4080⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4623 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5772,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),(R Z7031 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z298,(R (R Z4812 u12 12) u127 127),Z298,Z298⟩,⟨Z1331,Z6046,Z1331,Z1331⟩,⟨(R (R Z2237 u99 99) u108 108),Z7359,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3563⟩,⟨⟨Z485,Z5045,Z485,Z485⟩,⟨(R u126 Z1536 126),(R Z6586 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 (R u117 Z2551 117) 121),Z3778⟩,⟨⟨(R u7 Z722 7),Z5452,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u35 Z1820 35),(R Z6870 u108 108),(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u117 Z2852 117),Z4260⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u88 88),Z5800,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2061,Z7129,Z2061,Z2061⟩,Z3359⟩,⟨⟨(R u71 Z332 71),(R Z4853 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z6150,Z1381,Z1381⟩,⟨(R Z2265 u12 12),Z7541,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3596⟩,⟨⟨Z529,(R Z5257 u127 127),Z529,Z529⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6718,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R Z2635 u52 52),Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5571 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1882,Z6896,Z1882,Z1882⟩,(R u57 Z2941 57),Z4344⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4742 u12 12),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1169 71),Z5841,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z7204 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z4875 u12 12) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1423,Z6382,Z1423,Z1423⟩,⟨Z2402,(R Z7623 u108 108),Z2402,Z2402⟩,Z3661⟩,⟨⟨Z599,Z5353,Z599,Z599⟩,⟨Z1723,Z6754,Z1723,Z1723⟩,(R u116 (R u84 Z2705 84) 116),(R Z4011 u12 12)⟩,⟨⟨Z899,(R Z5680 u109 109),Z899,Z899⟩,⟨Z1952,Z6923,Z1952,Z1952⟩,(R u126 (R u121 Z2992 121) 126),Z4502⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4583,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z998 84),(R Z5737 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z6983 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u64 Z3090 64)⟩,⟨⟨Z270,(R (R Z4791 u12 12) u109 109),Z270,Z270⟩,⟨(R u121 Z1277 121),Z5982,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z7320,Z2187,Z2187⟩,Z3519⟩,⟨⟨Z469,Z4950,Z469,Z469⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6514 u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7765 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3729⟩,⟨⟨Z684,(R Z5407 u127 127),Z684,Z684⟩,⟨Z1761,Z6839,Z1761,Z1761⟩,(R u126 (R u117 Z2806 117) 126),Z4114⟩⟩,⟨⟨⟨Z35,(R Z4642 u109 109),Z35,Z35⟩,⟨(R u117 Z1064 117),(R Z5778 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z7064 u108 108),Z2030,Z2030⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z314 7),(R Z4824 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1340,Z6062,Z1340,Z1340⟩,⟨(R Z2241 u99 99),Z7389,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3570⟩,⟨⟨Z489,(R Z5055 u127 127),Z489,Z489⟩,⟨(R u126 Z1544 126),Z6626,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2584 u52 52) u58 58),Z3784⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5493 u127 127),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u35 Z1827 35),(R Z6878 u108 108),(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u117 Z2864 117),Z4304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u88 88),(R Z5815 u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2071,Z7136,Z2071,Z2071⟩,Z3378⟩,⟨⟨(R u7 Z337 7),(R (R Z4860 u12 12) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R Z6218 u108 108),Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7567 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z543,Z5275,Z543,Z543⟩,⟨Z1659,(R Z6727 u108 108),Z1659,Z1659⟩,(R u116 Z2646 116),(R Z3895 u12 12)⟩,⟨⟨(R u65 Z849 65),Z5661,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6901,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4748 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1175 71),(R Z5846 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z7227 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),(R Z4883 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1427 96),(R Z6406 u88 88),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2423,(R (R Z7639 u88 88) u108 108),Z2423,Z2423⟩,Z3670⟩,⟨⟨Z621,Z5363,Z621,Z621⟩,⟨Z1734,Z6761,Z1734,Z1734⟩,(R u116 (R u84 Z2711 84) 116),(R Z4022 u12 12)⟩,⟨⟨(R u84 Z904 84),Z5690,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1956,Z6929,Z1956,Z1956⟩,(R u57 Z3019 57),(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5751 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6992,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R u126 Z3205 126)⟩,⟨⟨Z290,(R Z4797 u12 12),Z290,Z290⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨(R u35 Z2194 35),Z7333,(R u35 Z2194 35),(R u35 Z2194 35)⟩,Z3531⟩,⟨⟨Z476,Z5022,Z476,Z476⟩,⟨Z1476,Z6538,Z1476,Z1476⟩,⟨(R u57 Z2522 57),(R Z7812 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩,⟨⟨(R u80 Z692 80),Z5415,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u35 Z1773 35),(R Z6844 u108 108),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u126 Z2813 126),Z4227⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5787 u127 127),Z1079,Z1079⟩,⟨Z2044,Z7097,Z2044,Z2044⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R Z4840 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1349,(R Z6086 u108 108),Z1349,Z1349⟩,⟨Z2247,Z7503,Z2247,Z2247⟩,Z3583⟩,⟨⟨Z493,(R Z5207 u127 127),Z493,Z493⟩,⟨Z1566,Z6686,Z1566,Z1566⟩,(R u116 Z2590 116),Z3830⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z5502 u127 127),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1836,Z6887,Z1836,Z1836⟩,Z2888,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4730 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5821 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z7148 u108 108),Z2076,Z2076⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R Z4865 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z6274,Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z7589,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨Z574,Z5296,Z574,Z574⟩,⟨(R u35 (R u1 Z1674 1) 35),Z6738,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,(R Z2665 u99 99),(R Z3982 u12 12)⟩,⟨⟨(R u65 Z856 65),Z5666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6912,Z1925,Z1925⟩,(R u121 Z2953 121),Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4772 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5855,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z7267,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),(R (R Z4888 u12 12) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6430,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7708 u88 88) u108 108),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3689⟩,⟨⟨(R Z650 u109 109),Z5380,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1743,Z6770,Z1743,Z1743⟩,(R u117 Z2755 117),(R Z4042 u12 12)⟩,⟨⟨Z915,(R Z5697 u127 127),Z915,Z915⟩,⟨Z1961,Z6954,Z1961,Z1961⟩,(R u57 Z3030 57),Z4543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4552 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u3 3),(R Z5707 u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1968,Z6963,Z1968,Z1968⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4781 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5868 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7287 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z440,(R Z4896 u12 12),Z440,Z440⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6470,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2454,Z7743,Z2454,Z2454⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5395 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,(R Z6802 u108 108),Z1753,Z1753⟩,(R (R u117 Z2766 117) u125 125),Z4062⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5760 u127 127),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z7012 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z295,(R (R Z4805 u12 12) u109 109),Z295,Z295⟩,⟨Z1322,Z6026,Z1322,Z1322⟩,⟨Z2228,Z7356,Z2228,Z2228⟩,Z3547⟩,⟨⟨Z482,Z5039,Z482,Z482⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6566,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2547 121),(R Z7850 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),Z5445,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z6859 u108 108),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,Z2830,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4670 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5795 u109 109) u127 127),Z1108,Z1108⟩,⟨Z2056,(R Z7118 u88 88),Z2056,Z2056⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R Z4847 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z6130,Z1373,Z1373⟩,⟨Z2256,(R (R Z7518 u88 88) u108 108),Z2256,Z2256⟩,Z3593⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5248,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u96 Z1581 96),Z6714,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2611,Z3854⟩,⟨⟨(R u1 Z814 1),Z5540,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1863 116),Z6892,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2928 u88 88) u128 128),Z4332⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z4737 u12 12),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,Z7176,Z2081,Z2081⟩,Z3413⟩,⟨⟨(R u71 Z367 71),(R Z4871 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z6362,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2394 126),Z7596,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨(R u80 Z584 80),(R Z5311 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1704 65),Z6747,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4002 u12 12)⟩,⟨⟨(R u84 Z891 84),Z5677,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6920,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),Z5718,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1975,Z6972,Z1975,Z1975⟩,(R u121 Z3060 121)⟩,⟨⟨Z267,(R Z4787 u12 12),Z267,Z267⟩,⟨(R u121 Z1271 121),Z5962,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u108 108),(R Z7309 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3505⟩,⟨⟨(R Z462 u12 12),(R (R Z4903 u12 12) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,(R Z6494 u88 88),Z1447,Z1447⟩,⟨(R u80 Z2484 80),(R Z7759 u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3715⟩,⟨⟨(R u80 Z681 80),(R Z5402 u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1758,(R Z6814 u108 108),Z1758,Z1758⟩,(R (R u117 Z2771 117) u125 125),Z4086⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5773 u127 127),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z7049 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z304 7),(R Z4816 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1336,Z6050,Z1336,Z1336⟩,⟨(R Z2238 u108 108),(R Z7366 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3564⟩,⟨⟨Z486,(R Z5046 u127 127),Z486,Z486⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6590,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,Z2560,Z3780⟩,⟨⟨(R u7 Z723 7),Z5471,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 Z1822 35),Z6871,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u117 Z2854 117),Z4278⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4687,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u88 88),(R Z5801 u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2064,Z7131,Z2064,Z2064⟩,Z3372⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4856 u12 12),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1384,(R Z6154 u108 108),Z1384,Z1384⟩,⟨(R Z2266 u12 12),(R Z7542 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3606⟩,⟨⟨Z535,Z5258,Z535,Z535⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6719,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u116 Z2640 116),Z3868⟩,⟨⟨(R u65 Z843 65),(R Z5585 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u53 53),(R Z6897 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2945 57),Z4350⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z4743 u12 12) u109 109),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1171 71),(R Z5842 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z7211 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R (R Z4876 u12 12) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1424,(R Z6386 u108 108),Z1424,Z1424⟩,⟨Z2404,Z7624,Z2404,Z2404⟩,Z3663⟩,⟨⟨Z609,Z5356,Z609,Z609⟩,⟨Z1724,Z6756,Z1724,Z1724⟩,(R u116 (R u84 Z2707 84) 116),(R Z4012 u12 12)⟩,⟨⟨(R u84 Z901 84),(R Z5685 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1953,Z6926,Z1953,Z1953⟩,(R u126 (R u121 Z2996 121) 126),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5741,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z6987 u88 88),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨Z285,(R Z4793 u12 12),Z285,Z285⟩,⟨(R u121 Z1279 121),(R Z5986 u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u108 108),Z7322,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3521⟩,⟨⟨Z470,Z5000,Z470,Z470⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6518 u88 88) u108 108),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z7787 u108 108),Z2507,Z2507⟩,Z3732⟩,⟨⟨(R u80 Z689 80),Z5409,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1762,Z6840,Z1762,Z1762⟩,(R u126 (R u117 Z2807 117) 126),Z4115⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4643 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z5781,Z1070,Z1070⟩,⟨Z2041,Z7083,Z2041,Z2041⟩,Z3317⟩,⟨⟨(R u7 Z315 7),(R (R Z4825 u12 12) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z6066,Z1341,Z1341⟩,⟨Z2243,(R Z7392 u108 108),Z2243,Z2243⟩,Z3574⟩,⟨⟨Z490,(R Z5056 u127 127),Z490,Z490⟩,⟨(R u126 Z1545 126),(R Z6658 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2585 u54 54) u58 58),Z3818⟩,⟨⟨(R u80 Z797 80),Z5496,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1829,(R Z6880 u108 108),Z1829,Z1829⟩,(R Z2876 u127 127),Z4306⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5816 u127 127),Z1129,Z1129⟩,⟨Z2072,(R Z7141 u108 108),Z2072,Z2072⟩,Z3380⟩,⟨⟨(R u7 Z338 7),(R Z4861 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,Z6222,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z7568,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R Z544 u79 79),(R Z5276 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6728,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R u116 Z2648 116),Z3915⟩,⟨⟨(R u65 Z851 65),(R Z5662 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),Z6903,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2949 121),Z4384⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4749 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5850,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),(R (R Z7244 u88 88) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R u65 Z421 65),(R Z4884 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1428 84),Z6410,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2426,(R Z7648 u108 108),Z2426,Z2426⟩,Z3675⟩,⟨⟨Z625,Z5371,Z625,Z625⟩,⟨Z1735,Z6763,Z1735,Z1735⟩,(R u116 (R u84 Z2712 84) 116),(R Z4024 u12 12)⟩,⟨⟨(R u84 Z905 84),Z5691,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,Z6949,Z1957,Z1957⟩,(R u57 Z3020 57),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5752 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1992 7),(R Z6997 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z291,(R (R Z4798 u12 12) u127 127),Z291,Z291⟩,⟨(R (R Z1310 u30 30) u58 58),Z6006,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z7334,Z2196,Z2196⟩,Z3533⟩,⟨⟨Z478,Z5026,Z478,Z478⟩,⟨Z1487,Z6546,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7834,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩,⟨⟨(R u80 Z693 80),(R Z5416 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6845,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u126 Z2815 126),Z4228⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5788 u127 127),Z1082,Z1082⟩,⟨Z2047,Z7099,Z2047,Z2047⟩,Z3326⟩,⟨⟨(R u71 Z319 71),(R (R Z4841 u12 12) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1352,Z6102,Z1352,Z1352⟩,⟨Z2248,Z7507,Z2248,Z2248⟩,Z3585⟩,⟨⟨Z512,Z5216,Z512,Z512⟩,⟨(R Z1574 u32 32),(R Z6690 u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2596,Z3833⟩,⟨⟨(R u80 Z802 80),Z5506,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1844 u52 52),Z6888,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u64 Z2898 64),(R Z4312 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4731 u127 127),Z87,Z87⟩,⟨(R u7 Z1139 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2077,Z7151,Z2077,Z2077⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z4866 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z6282,Z1392,Z1392⟩,⟨(R u126 Z2388 126),Z7591,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨(R u80 Z577 80),(R Z5297 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1692 65),Z6740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2693 116),(R Z3984 u12 12)⟩,⟨⟨Z859,Z5670,Z859,Z859⟩,⟨Z1928,(R Z6913 u108 108),Z1928,Z1928⟩,(R u121 Z2955 121),Z4414⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4774 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5860,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2136,(R Z7268 u108 108),Z2136,Z2136⟩,Z3451⟩,⟨⟨(R u65 Z428 65),(R Z4891 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z6434 u108 108),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7723 u88 88) u108 108),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3690⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5381 u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1744,Z6774,Z1744,Z1744⟩,(R u117 Z2757 117),(R Z4044 u12 12)⟩,⟨⟨Z935,Z5700,Z935,Z935⟩,⟨Z1962,(R Z6955 u108 108),Z1962,Z1962⟩,(R u57 Z3031 57),Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4554,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z944 84),Z5708,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1969,Z6966,Z1969,Z1969⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4782 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5872 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7289 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z458,(R (R Z4897 u12 12) u127 127),Z458,Z458⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6474,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2459,(R Z7744 u108 108),Z2459,Z2459⟩,Z3710⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5396 u109 109) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1755,Z6808,Z1755,Z1755⟩,(R (R u117 Z2767 117) u125 125),Z4064⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4619 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),Z5768,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z7022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨Z296,(R Z4807 u12 12),Z296,Z296⟩,⟨Z1326,Z6030,Z1326,Z1326⟩,⟨Z2234,Z7357,Z2234,Z2234⟩,Z3550⟩,⟨⟨Z483,Z5040,Z483,Z483⟩,⟨(R u126 Z1533 126),Z6570,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨(R u7 Z719 7),(R Z5446 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,(R Z2848 u53 53),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4671 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z5796,Z1119,Z1119⟩,⟨Z2058,(R Z7120 u88 88),Z2058,Z2058⟩,Z3355⟩,⟨⟨(R u71 Z328 71),(R (R Z4848 u12 12) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z6134,Z1378,Z1378⟩,⟨Z2259,Z7526,Z2259,Z2259⟩,Z3594⟩,⟨⟨(R Z519 u3 3),Z5251,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u96 Z1584 96),Z6715,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2613,Z3859⟩,⟨⟨(R u1 Z817 1),Z5569,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6893,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u57 Z2939 57),Z4336⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4739 u12 12),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z1148 7),Z5838,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2082,Z7185,Z2082,Z2082⟩,Z3415⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4873 u12 12),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z6370,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R Z2396 u109 109),Z7602,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3651⟩,⟨⟨(R u80 Z589 80),(R Z5312 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1706 u99 99),Z6752,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u116 (R u84 Z2702 84) 116),(R Z4004 u12 12)⟩,⟨⟨(R u84 Z892 84),Z5678,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6921 u88 88),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),Z5723,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1976,Z6973,Z1976,Z1976⟩,Z3071⟩,⟨⟨Z268,(R Z4789 u12 12),Z268,Z268⟩,⟨(R u121 Z1274 121),Z5974,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u108 108),Z7310,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3506⟩,⟨⟨(R Z464 u12 12),Z4935,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1461,(R Z6498 u88 88),Z1461,Z1461⟩,⟨(R u80 Z2489 80),Z7760,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3725⟩,⟨⟨(R u80 Z682 80),Z5405,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1759,(R Z6818 u88 88),Z1759,Z1759⟩,(R u126 (R u117 Z2800 117) 126),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4639 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5774,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z7058,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z305 7),(R Z4817 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1337,Z6054,Z1337,Z1337⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7373 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3566⟩,⟨⟨Z487,(R Z5050 u127 127),Z487,Z487⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6610,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3782⟩,⟨⟨(R u7 Z725 7),Z5478,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 Z1823 35),(R Z6874 u108 108),(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u117 Z2855 117),Z4288⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u88 88),(R Z5806 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2067,Z7132,Z2067,Z2067⟩,Z3373⟩,⟨⟨Z334,(R Z4857 u12 12),Z334,Z334⟩,⟨Z1385,(R Z6190 u88 88),Z1385,Z1385⟩,⟨(R Z2267 u12 12),(R Z7557 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3610⟩,⟨⟨(R Z540 u79 79),(R Z5267 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z6720 u88 88),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u116 Z2643 116),Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5586 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),Z6898,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2946 57),Z4363⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4745 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1172 71),Z5844,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z7217,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R (R Z4881 u12 12) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6390,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2407,(R Z7627 u108 108),Z2407,Z2407⟩,Z3665⟩,⟨⟨Z615,Z5361,Z615,Z615⟩,⟨Z1726,Z6759,Z1726,Z1726⟩,(R u116 (R u84 Z2708 84) 116),(R Z4014 u12 12)⟩,⟨⟨(R u84 Z902 84),(R (R Z5686 u109 109) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1954,Z6927,Z1954,Z1954⟩,(R u126 (R u121 Z2997 121) 126),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4586 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5746 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z6988 u88 88) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z287,(R Z4794 u12 12),Z287,Z287⟩,⟨(R u121 Z1280 121),Z5990,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7329,Z2189,Z2189⟩,Z3527⟩,⟨⟨Z472,(R Z5001 u127 127),Z472,Z472⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6522 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z7808 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨(R u80 Z690 80),Z5410,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1763,Z6842,Z1763,Z1763⟩,(R u126 Z2809 126),Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4644 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5782 u127 127),Z1076,Z1076⟩,⟨Z2042,(R Z7084 u88 88),Z2042,Z2042⟩,Z3318⟩,⟨⟨(R u7 Z316 7),(R Z4838 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨Z2244,Z7489,Z2244,Z2244⟩,Z3581⟩,⟨⟨Z491,Z5202,Z491,Z491⟩,⟨(R u126 Z1546 126),Z6662,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5497,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,Z2878,Z4307⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4726 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5817 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2073,Z7146,Z2073,Z2073⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R Z4862 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z6250 u88 88),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7578 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3632⟩,⟨⟨(R Z545 u79 79),(R Z5284 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u1 Z1666 1),Z6731,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652,Z3939⟩,⟨⟨(R u65 Z853 65),Z5663,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),Z6905,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2951 121),Z4386⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4750 u12 12) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5851 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),(R Z7253 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441⟩,⟨⟨(R u65 Z422 65),(R Z4886 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1429 84),Z6414,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,(R (R Z7693 u88 88) u108 108),Z2427,Z2427⟩,Z3677⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5372 u127 127),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1736,Z6767,Z1736,Z1736⟩,(R u116 Z2713 116),(R Z4038 u12 12)⟩,⟨⟨(R u84 Z906 84),(R Z5692 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1959,Z6950,Z1959,Z1959⟩,(R u57 Z3021 57),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5754,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1993 7),Z6998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126)⟩,⟨⟨Z292,(R Z4801 u12 12),Z292,Z292⟩,⟨(R (R Z1311 u30 30) u58 58),Z6010,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u35 Z2197 35),(R Z7343 u88 88),(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3534⟩,⟨⟨Z479,Z5027,Z479,Z479⟩,⟨(R Z1495 u125 125),Z6550,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),(R Z7837 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨Z695,(R Z5417 u127 127),Z695,Z695⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6847,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u126 Z2816 126),Z4243⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5790 u109 109),Z1088,Z1088⟩,⟨Z2052,(R Z7103 u108 108),Z2052,Z2052⟩,Z3327⟩,⟨⟨(R u71 Z321 71),(R Z4842 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨Z2250,(R Z7508 u108 108),Z2250,Z2250⟩,Z3586⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5220,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1577 u32 32),(R Z6698 u108 108),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u116 Z2598 116),Z3835⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5530,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u116 Z1856 116),Z6889,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2905 116),Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5826 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z7158,Z2078,Z2078⟩,Z3388⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4867 u12 12) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1394,Z6350,Z1394,Z1394⟩,⟨(R u126 Z2390 126),Z7592,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨(R u80 Z578 80),Z5300,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1694 65),Z6743,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u84 Z2696 84) 116),(R Z3988 u12 12)⟩,⟨⟨Z864,(R Z5671 u127 127),Z864,Z864⟩,⟨Z1931,Z6914,Z1931,Z1931⟩,(R u121 Z2956 121),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4775 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5861 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z7278,Z2151,Z2151⟩,Z3454⟩,⟨⟨(R u65 Z430 65),(R Z4892 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1433 96),(R Z6450 u88 88),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7724 u88 88),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3691⟩,⟨⟨Z652,Z5383,Z652,Z652⟩,⟨Z1746,(R Z6775 u108 108),Z1746,Z1746⟩,(R u117 Z2758 117),(R (R Z4046 u12 12) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5701 u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1963,Z6956,Z1963,Z1963⟩,(R u57 Z3032 57),Z4547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24217 ok24217)
