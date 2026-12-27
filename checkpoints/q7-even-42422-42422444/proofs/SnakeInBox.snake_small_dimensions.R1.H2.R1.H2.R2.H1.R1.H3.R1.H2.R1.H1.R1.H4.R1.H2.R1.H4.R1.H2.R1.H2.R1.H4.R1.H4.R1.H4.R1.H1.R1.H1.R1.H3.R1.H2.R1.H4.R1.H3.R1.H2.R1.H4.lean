import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s28070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490021387) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 1035927976698888220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 8412697198885266473044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 206716307161192) (lf 747678908983590932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9740205143287027277830) (lf 109960223064128) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468971) (lf 1053942375476805676) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568218308758) (lf 7231790284410349322248) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3440925) (lf 792721502327144480) (lf 3440925) (lf 3440925))) (node (node (lf 10805715081) (lf 1144039658738401380) (lf 10805715081) (lf 10805715081)) (node (lf 1466523) (lf 981894675969933364) (lf 1466523) (lf 1466523)) (node (lf 15772459235) (lf 7231889363602151653384) (lf 15772459235) (lf 15772459235)) (node (lf 3293515) (lf 891820485338775620) (lf 3293515) (lf 3293515))) (node (node (lf 14698111123) (lf 128649974513688) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 8634085132875273601078) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071985919098699946) (lf 7305604284502109274124) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9059893259))) (node (node (node (lf 1335429) (lf 125351036813323) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1035937872303685660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076880) (lf 9371999948313946046548) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140203706269886) (lf 891794097059708948) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 80999653353768227677749252) (lf 954873081225707592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 1035937872303685676) (lf 35737416605713) (lf 35737416605713)) (node (lf 1558297154224209946) (lf 7674521149379438624776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 747687705076613156) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 1144050654123114616) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 1053962166686400564) (lf 17114325167) (lf 17114325167)) (node (lf 13134550210374361710628) (lf 101164197412872) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539291)) (node (node (lf 2080595991) (lf 1117009263874179096) (lf 2080595991) (lf 2080595991)) (node (lf 12101532530700077023300) (lf 1008922871206674496) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943823) (lf 7305676342096147333132) (lf 16040943823) (lf 16040943823)) (lf 9328656408))) (node (node (node (lf 4630585349) (lf 109960223064116) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 1026943867054456860) (lf 11879620745) (lf 11879620745)) (node (lf 14295916739) (lf 9371981940512506298464) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 1026937269984591883) (lf 647215) (lf 647215)) (node (lf 29140480991253) (lf 1026943867054456876) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913153249393756454942) (lf 6125039683181291503624) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 891803992664358950) (lf 3359031) (lf 3359031))) (node (node (lf 83418980732527781374738436) (lf 4295327768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 1144042956669141044) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 891787499989942280) (lf 131407143526567) (lf 131407143526567)) (lf 3228009)) (node (node (lf 1318945) (lf 1117019159478976536) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 1035953265466703936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931)) (lf 128651921014808))) (node (node (node (lf 13221798021) (lf 139647305891892) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 109955995041836) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 6051162634893771505672) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211543) (lf 7453223280784909303834) (lf 3211543) (lf 3211543))) (node (node (lf 7600842271574581133446) (lf 1026943867054456843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 1008906378532012084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 104465953521726) (lf 3178821) (lf 3178821))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369543875) (lf 9150485880549023481910) (lf 15369543875) (lf 15369543875)) (node (lf 1621361843598311524) (lf 7010429357724455305228) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375481)) (node (node (lf 123156108132496) (lf 4295393308) (lf 123156108132496) (lf 123156108132496)) (node (lf 13960298692) (lf 8634058121173113978952) (lf 13960298692) (lf 13960298692)) (node (lf 8121147447) (lf 6051252713483388846100) (lf 8121147447) (lf 8121147447)) (lf 116557292929052)))) (node (node (node (node (lf 548869) (lf 9060220972) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 116553870213148) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 16712122552) (lf 7231916391796985692180) (lf 16712122552) (lf 16712122552))) (node (node (lf 900799099506311300) (lf 116557561364544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 116553870213164) (lf 11879702699) (lf 11879702699)) (node (lf 1843401) (lf 8191020976244990836744) (lf 1843401) (lf 1843401)) (node (lf 3244321) (lf 101165808025632) (lf 3244321) (lf 3244321))) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 1053952271081603124) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 8191120055436793167880) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 936857581124190278) (lf 3211601) (lf 3211601))) (node (node (lf 15944730714125) (lf 981894675969933336) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 8634103147273783115830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200118230614060) (lf 7231844329804901122060) (lf 200118230614060) (lf 200118230614060)) (lf 9059926040))) (node (node (node (lf 1597575) (lf 126453166161964) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 981901273039798300) (lf 15503515811) (lf 15503515811)) (node (lf 1712329) (lf 9150593986731289870426) (lf 1712329) (lf 1712329)) (node (lf 3252619) (lf 999880488116797460) (lf 3252619) (lf 3252619))) (node (node (lf 79174300680324) (lf 1026930672914726919) (lf 79174300680324) (lf 79174300680324)) (node (lf 1369129474381430800) (lf 981901273039798316) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122610245066907) (lf 6051225685288554807304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801))) (node (node (lf 12013756563) (lf 4295196696) (lf 12013756563) (lf 12013756563)) (node (lf 1144019320927797406) (lf 1035951066443415604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909249589412) (lf 7674701293364533772296) (lf 125909249589412) (lf 125909249589412)) (lf 3342687)) (node (node (lf 6375596055) (lf 1035947767908483096) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614661) (lf 1117009263874179136) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 792710507210866700) (lf 16040911023) (lf 16040911023)) (lf 116557561364504))) (node (node (node (lf 4630683653) (lf 119852807651339) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 1144037459110920220) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728659) (lf 8634112179761805312100) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 1117009263874179083) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1035953265466703916) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 7010483398720960593928) (lf 15101321435) (lf 15101321435)) (node (lf 3522871) (lf 792726999885283370) (lf 3522871) (lf 3522871))) (node (node (lf 116558232961156) (lf 123151745122328) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 981884780365217846) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 909801898499457032) (lf 131407143297191) (lf 131407143297191)) (lf 3342701)) (node (node (lf 18143888220177) (lf 3490021404) (lf 18143888220177) (lf 18143888220177)) (node (lf 13893198019) (lf 1117019159478976576) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 7453160227091591118868) (lf 679987) (lf 679987)) (lf 136348770959384))) (node (node (node (lf 319495) (lf 900819990092513334) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 125351036878892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 828739306377019400) (lf 1827015) (lf 1827015)) (node (lf 3326231) (lf 7453250302382673575962) (lf 3326231) (lf 3326231))) (node (node (lf 3288473613) (lf 1035951068926492768) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1116992771199516724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 6494001586253917896712) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 936857586492899398) (lf 3211591) (lf 3211591))) (node (node (lf 18143619751945) (lf 100059853537304) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490495621) (lf 8412670160794827784246) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 7674512144379207122956) (lf 7449960523) (lf 7449960523)) (lf 3473785)) (node (node (lf 2617548835) (lf 123151745187868) (lf 2617548835) (lf 2617548835)) (node (lf 13960249484) (lf 8486511190180933402696) (lf 13960249484) (lf 13960249484)) (node (lf 17114800375) (lf 828750302298767380) (lf 17114800375) (lf 17114800375)) (lf 119856096296988)))) (node (node (node (node (lf 548875) (lf 116553870049291) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 126450682822684) (lf 15369281699) (lf 15369281699)) (node (lf 14966972615) (lf 9371954912317672259668) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 101165002719252) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 352267) (lf 125351036977163) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 126450682822700) (lf 11745452199) (lf 11745452199)) (node (lf 16711950549) (lf 6124994647185017716744) (lf 16711950549) (lf 16711950549)) (node (lf 3162407) (lf 882793494874718240) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 1144040757645852683) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956079) (lf 1008922871206674484) (lf 69823350956079) (lf 69823350956079)) (node (lf 8634112179769926238370) (lf 7453277314084833198088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)) (node (node (lf 1279039888305635340) (lf 1053952271081603096) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 40136939708425) (lf 954873077803057216) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 6272631652368769122316) (lf 69826438291503) (lf 69826438291503)) (lf 9328492568))) (node (node (node (lf 1335443) (lf 136347495268359) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1117009263874179100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399313) (lf 9371972930014716657754) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 7010456384819777716246) (lf 3449251) (lf 3449251))) (node (node (lf 385041) (lf 1035937872303685643) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 1053958868151468076) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 828747002958528520) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873))) (node (node (lf 29139004465171) (lf 123151744991256) (lf 29139004465171) (lf 29139004465171)) (node (lf 1441187619047604256) (lf 1035953265466703924) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 7453367386077380771848) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 12819112095) (lf 1035951066443415576) (lf 12819112095) (lf 12819112095)) (node (lf 13490512009) (lf 1053962166686400576) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 999900281742016524) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 123151744958475))) (node (node (node (lf 10000343173) (lf 125351036878859) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 1144039658134208540) (lf 101166882259080) (lf 101166882259080)) (node (lf 186922681647172) (lf 9371999957110039068772) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162383) (lf 891795196571336726) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 1053962166686400523) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1117019159478976556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 7674566185375712411656) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326271) (lf 7674755355251759988778) (lf 3326271) (lf 3326271))) (node (node (lf 30238650343447) (lf 139646432804888) (lf 30238650343447) (lf 30238650343447)) (node (lf 8338874188302428700867) (lf 1053942375476887606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 5534689831825006821388) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391)) (node (node (lf 53328528777233) (lf 116553870049308) (lf 53328528777233) (lf 53328528777233)) (node (lf 15772246211) (lf 1144050653250650176) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603)) (lf 9060122652))) (node (node (node (lf 1368199) (lf 1008906378532012043) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 139646432870444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1630359) (lf 8190984947447971807240) (lf 1630359) (lf 1630359)) (node (lf 3522841) (lf 936833391868379162) (lf 3522841) (lf 3522841))) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 119852807749684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321377) (lf 7305658325498614562824) (lf 15101321377) (lf 15101321377)) (node (lf 3342663) (lf 114361558171728) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 1035927976698888216) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 9371900852629469298742) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962059) (lf 6272568601973985820684) (lf 131407411962059) (lf 131407411962059)) (lf 3219847)) (node (node (lf 11476967587) (lf 136347495333916) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 8634103157169387765832) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 7453205263087864905748) (lf 17114783975) (lf 17114783975)) (lf 126450682527755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 954873077803057180) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750412361) (lf 8634112170965712289876) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773386943) (lf 882786897804951572) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1400971) (lf 136347495432203) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 954873077803057196) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 7010438362724686807048) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 936836690403262496) (lf 3309863) (lf 3309863))) (node (node (lf 5570224147) (lf 1144042957273284714) (lf 5570224147) (lf 5570224147)) (node (lf 11732696719070564040734) (lf 1117009263874179124) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7047258181) (lf 882806691161735176) (lf 7047258181) (lf 7047258181)) (lf 3359067)) (node (node (lf 2214846491) (lf 1008922871206674456) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 1035937872303685696) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 8781388846397831544844) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100059182202891))) (node (node (node (lf 1089541) (lf 9060220980) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 1035947767908483100) (lf 12416589991) (lf 12416589991)) (node (lf 5704933443) (lf 9372063002007264231514) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 828750302432985110) (lf 3383707) (lf 3383707))) (node (node (lf 647179) (lf 1117002668079775816) (lf 647179) (lf 647179)) (node (lf 12282388643) (lf 1026940568519524396) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034767) (lf 7674539163777948139528) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 7305766428382346068006) (lf 3424565) (lf 3424565))) (node (node (lf 46730922074117) (lf 136347495137304) (lf 46730922074117) (lf 46730922074117)) (node (lf 5033730115) (lf 1053968763756265524) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 8781532959386884407304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 14966579355) (lf 1035953265466703896) (lf 14966579355) (lf 14966579355)) (node (lf 936859236700815496) (lf 1035951066443415616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 7674737324360576057356) (lf 15973613744) (lf 15973613744)) (lf 125353654517784))) (node (node (node (lf 11074117765) (lf 128651921014836) (lf 11074117765) (lf 11074117765)) (node (lf 11745452195) (lf 1144042956669141020) (lf 11745452195) (lf 11745452195)) (node (lf 186922681532436) (lf 5460866824533992112136) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 1144034161180262490) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1144050653250650156) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612319) (lf 6272631650169745866760) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440961) (lf 891809490222497840) (lf 3440961) (lf 3440961))) (node (node (lf 10256632915856606773254) (lf 116553870114840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953940559313576148996) (lf 8265042165009354391606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 126450682658844) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027415749) (lf 8634031099575349706824) (lf 14027415749) (lf 14027415749)) (node (lf 135255098540210) (lf 7305604288900155785236) (lf 135255098540210) (lf 135255098540210)) (lf 100064886702108))) (node (node (node (lf 9739988966106397196292) (lf 1035927979182309430) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 981884780365135916) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 5903624711100845686792) (lf 16577716423) (lf 16577716423)) (node (lf 3277083) (lf 747685506053357600) (lf 3277083) (lf 3277083))) (node (node (lf 9731940489) (lf 1035953267949748324) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 128649974513716) (lf 1564851) (lf 1564851)) (node (lf 1859683) (lf 747672311913824264) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 909831585313407038) (lf 3162443) (lf 3162443))) (node (node (lf 10404368998033136959498) (lf 119852807749656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 6272586616372495335436) (lf 130857656139978) (lf 130857656139978)) (lf 3408255)) (node (node (lf 12013854883) (lf 954863182198259740) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 9371981927318366765128) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943)) (lf 136348502523932))))) (node (node (node (node (node (lf 90117) (lf 9328558124) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1053942375476805660) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 8634058127770183745620) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 6494019607249497178132) (lf 25233924214) (lf 25233924214))) (node (node (lf 9731907717) (lf 109960491499584) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1116992771199516716) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 7305577260705321746440) (lf 1843413) (lf 1843413)) (node (lf 3490077) (lf 891813892027105312) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 11879456905) (lf 11879456905)) (node (lf 1400987) (lf 1008916274136809524) (lf 1400987) (lf 1400987)) (node (lf 15369789635) (lf 7305676339897124077576) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 936856481612562500) (lf 3342667) (lf 3342667))) (node (node (lf 981871590588432522) (lf 136347495432216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503794375) (lf 9150593966940080570422) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 7453178237092054122508) (lf 876645) (lf 876645)) (lf 9059926027))) (node (node (node (lf 1597573) (lf 125353654517804) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 1053952271081603100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396644407632502259728) (lf 8412724223781565628506) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 8781541973183208931348) (lf 3162371) (lf 3162371))) (node (node (lf 9887580933094851559428) (lf 954873081494143048) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11215908654132681342992) (lf 1053952271081603116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558295504352788506) (lf 8191029983444245594120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 7453250307880231714852) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 2953019416) (lf 10403111059) (lf 10403111059)) (node (lf 17114325151) (lf 1117012562409111604) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 1071957875511640072) (lf 125909316706469) (lf 125909316706469)) (lf 3211615)) (node (node (lf 4228112411) (lf 1144030862041055256) (lf 4228112411) (lf 4228112411)) (node (lf 12101532526851584983048) (lf 1026937269984591936) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943791) (lf 7453250294686092181516) (lf 16040943791) (lf 16040943791)) (lf 109960223064088))) (node (node (node (lf 1409392645) (lf 109960491499572) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1035951066443415580) (lf 12416491657) (lf 12416491657)) (node (lf 14295916691) (lf 9150639026026098540640) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 747680008495218710) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856932) (lf 1053965465221333036) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658228184424664121374) (lf 6272613635771236352008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 936839988938145830) (lf 3408183) (lf 3408183))) (node (node (lf 10000416900) (lf 109955994976280) (lf 10000416900) (lf 10000416900)) (node (lf 13624713411) (lf 1144050653250650164) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 35736342749213) (lf 1144040757645852696) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175328513094792527882) (lf 1053967664244621376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 6272568606372032331796) (lf 974899) (lf 974899)) (lf 128649974185995))) (node (node (node (lf 1105927) (lf 100064618348598) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 116553870114860) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827027) (lf 6124949611188743929864) (lf 1827027) (lf 1827027)) (node (lf 3227927) (lf 6272640667264605274138) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 1026943869671735392) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1026920777309929524) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 738665112659066888) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 891820490707484740) (lf 3195205) (lf 3195205))) (node (node (lf 18143619768341) (lf 128649974415384) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182403) (lf 9371846809433940754486) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408249)) (node (node (lf 123156108132496) (lf 109955995041820) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362766885004) (lf 9150566955237920948296) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523800679) (lf 6125039689778361270292) (lf 8523800679) (lf 8523800679)) (lf 116553869918219)))) (node (node (node (node (lf 286727) (lf 4295327755) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 119852807749660) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 7305703368091958116372) (lf 2089087) (lf 2089087))) (node (node (lf 1138699) (lf 119852807749643) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 119852807749676) (lf 11879702695) (lf 11879702695)) (node (lf 2040033) (lf 666607518621007880) (lf 2040033) (lf 2040033)) (node (lf 3178789) (lf 7305766425083811184672) (lf 3178789) (lf 3178789))) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 14027202705) (lf 14027202705)) (node (lf 35738356211759) (lf 1117002666804314164) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 8781415865796572561416) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 999907975907491910) (lf 3244369) (lf 3244369))) (node (node (lf 18143888187405) (lf 1008916274136809496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 9371972910223507357750) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999)) (lf 9328361496))) (node (node (node (lf 1204363) (lf 128649974349831) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1026937269984591900) (lf 15503581351) (lf 15503581351)) (node (lf 1843409) (lf 9371954915616207143002) (lf 1843409) (lf 1843409)) (node (lf 3260675) (lf 1071938082557460500) (lf 3260675) (lf 3260675))) (node (node (lf 139275) (lf 1026930675263766600) (lf 139275) (lf 139275)) (node (lf 1450159) (lf 1008922871206674476) (lf 1450159) (lf 1450159)) (node (lf 122610245001371) (lf 6125012661583527231496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7674737337554715590692) (lf 3211569) (lf 3211569))) (node (node (lf 14161240211) (lf 109955994845208) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 1053965465221333044) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369535652) (lf 8191210127429340741640) (lf 15369535652) (lf 15369535652)) (lf 3375457)) (node (node (lf 6375858207) (lf 1117012562409111576) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 1144030862041055296) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 855785093665898508) (lf 17114718415) (lf 17114718415)) (lf 119855827861528))) (node (node (node (lf 4630814725) (lf 119856096297012) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 1035953265466703900) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))) (node (node (lf 1433745) (lf 1117009265149542484) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1117018059967332396) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 7231844327605877866504) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211583) (lf 891813892698193962) (lf 3211583) (lf 3211583))) (node (node (lf 116558232961156) (lf 125351036813336) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 1008906378532094006) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 936823496263729160) (lf 135805189808295) (lf 135805189808295)) (lf 3162479)) (node (node (lf 35736342732825) (lf 100059182366748) (lf 35736342732825) (lf 35736342732825)) (node (lf 14698537163) (lf 1144040757645852736) (lf 14698537163) (lf 14698537163)) (node (lf 1666396739890462770) (lf 8191029990041315360788) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 139647037456408))) (node (node (node (lf 581639) (lf 900819990360948790) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 126450682724396) (lf 3288703013) (lf 3288703013)) (node (lf 2023647) (lf 7305541231908302716936) (lf 2023647) (lf 2023647)) (node (lf 3408153) (lf 7453277323980437848090) (lf 3408153) (lf 3408153))) (node (node (lf 5435957261) (lf 1053965465221333003) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1144014369366392884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457250336) (lf 828753600028393480) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 108864000032838) (lf 3227975) (lf 3227975))) (node (node (lf 1261025489527685140) (lf 900819985864507416) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15369674949) (lf 8486457137089800208438) (lf 15369674949) (lf 15369674949)) (node (lf 7181262891) (lf 8191020978444014092300) (lf 7181262891) (lf 7181262891)) (lf 3506553)) (node (node (lf 2885984291) (lf 125351036878876) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 9150593976835685220424) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791)) (lf 123154631229468)))) (node (node (node (node (lf 286739) (lf 116557561364524) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 128649974513692) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 8634103163766457532500) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 7305766418486741418004) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 614411) (lf 126452897726528) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 128649974513708) (lf 12819226795) (lf 12819226795)) (node (lf 16711852233) (lf 6272568599774962565128) (lf 16711852233) (lf 16711852233)) (node (lf 3211559) (lf 7674737335355692335136) (lf 3211559) (lf 3211559))) (node (node (lf 1812111379) (lf 1117021359509012586) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956063) (lf 1026937269984591924) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 1279038238836817932) (lf 1117002666804314136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 981894675969933376) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538450182190) (lf 7010501415318493364236) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 9060122648))) (node (node (node (lf 1597587) (lf 136347495268363) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1144030862041055260) (lf 11879637157) (lf 11879637157)) (node (lf 15101206673) (lf 9371981937213971415130) (lf 15101206673) (lf 15101206673)) (node (lf 3457285) (lf 7453178242589612261398) (lf 3457285) (lf 3457285))) (node (node (lf 647185) (lf 1035937874786959432) (lf 647185) (lf 647185)) (node (lf 3557187619) (lf 1117009263874179116) (lf 3557187619) (lf 3557187619)) (node (lf 120410617757850) (lf 7010456377123196321800) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326257) (lf 891813892429758502) (lf 3326257) (lf 3326257))) (node (node (lf 46732801122323) (lf 125351036682264) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926222913568) (lf 1053967664244621364) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 7674728314962298044424) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 14966595743) (lf 1053965465221333016) (lf 14966595743) (lf 14966595743)) (node (lf 114912455598217) (lf 1117012562409111616) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 101164465848332) (lf 16040730801) (lf 16040730801)) (lf 123154631229464))) (node (node (node (lf 11074084997) (lf 125353654517812) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 1053968763756265500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681647124) (lf 9150639029324633423974) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211535) (lf 936831192845123606) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 1117012562409111563) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 1144040757645852716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 8191075019440519381000) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 100059182432280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 5682263784414951669772) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309935)) (node (node (lf 53330676293661) (lf 119852807585820) (lf 53330676293661) (lf 53330676293661)) (node (lf 15772377291) (lf 8265096218100487585864) (lf 15772377291) (lf 15772377291)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795)) (lf 3489890315))) (node (node (node (lf 1630343) (lf 1026920777309929483) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 100059853537324) (lf 1433647) (lf 1433647)) (node (lf 2023575) (lf 630578721601978376) (lf 2023575) (lf 2023575)) (node (lf 3162395) (lf 7305649331493499338784) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 123151745286196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 7453232278088559411208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408201) (lf 130854232637544) (lf 3408201) (lf 3408201))) (node (node (lf 10404098780955983101962) (lf 1053942375476805656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670170696942895236) (lf 8265123229802647207990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962027) (lf 7305586270103599759372) (lf 131407411962027) (lf 131407411962027)) (lf 3416479)) (node (node (lf 12013838499) (lf 139646432870428) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 2089207) (lf 7674566191972782178324) (lf 2089207) (lf 2089207)) (lf 126453166161948)))) (node (node (node (node (lf 1106053) (lf 123151745122315) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 981894675969933340) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 9150621005030519259220) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204243271902) (lf 7453376399873705295892) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1663115) (lf 136348770959424) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 981894675969933356) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 7231799291609604079624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 999887085186564128) (lf 3326247) (lf 3326247))) (node (node (lf 10134659219) (lf 1144042956669141003) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 1144030862041055284) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 891813890416492552) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 2214846487) (lf 1026937269984591896) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 1053952271081603136) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 6494019602851450667020) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 100064886702104))) (node (node (node (lf 872488965) (lf 4295393291) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1053962166686400540) (lf 11879637129) (lf 11879637129)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 385031) (lf 1144024265575612488) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 1053962166686400556) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 8191047997842755108872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 855775195645329446) (lf 3473717) (lf 3473717))) (node (node (lf 46732801155093) (lf 139646432673816) (lf 46732801155093) (lf 46732801155093)) (node (lf 5570601027) (lf 1117019159478976564) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 7453376393276635529224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 12819095703) (lf 1053967664244621336) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1053965465221333056) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 909804097522712588) (lf 15973613744) (lf 15973613744)) (lf 126452897726488))) (node (node (node (lf 13221601413) (lf 128652189450292) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 1144050653250650140) (lf 15772016811) (lf 15772016811)) (node (lf 14295916741) (lf 5534653800828964536328) (lf 14295916741) (lf 14295916741)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 1144034161448697946) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 100059853537332) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587343) (lf 6493992579054663139336) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 909823888732012592) (lf 3506497) (lf 3506497))) (node (node (lf 100615985488019) (lf 119852807651352) (lf 100615985488019) (lf 100615985488019)) (node (lf 11953940565910645915652) (lf 8412616117599299239990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697)) (lf 3391859)) (node (node (lf 10805821584) (lf 128649974349852) (lf 10805821584) (lf 10805821584)) (node (lf 14027415693) (lf 9371900862525073948744) (lf 14027415693) (lf 14027415693)) (node (lf 2023543) (lf 7453178241490100633620) (lf 2023543) (lf 2023543)) (lf 4295196683))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1008906378532012076) (lf 7449485359) (lf 7449485359)) (node (lf 14966907031) (lf 6124985639985762959368) (lf 14966907031) (lf 14966907031)) (node (lf 3326235) (lf 7305676353091263610912) (lf 3326235) (lf 3326235))) (node (node (lf 10805715085) (lf 1053967664244621323) (lf 10805715085) (lf 10805715085)) (node (lf 1564843) (lf 136347495432244) (lf 1564843) (lf 1564843)) (node (lf 6913040483) (lf 8781397851398063046664) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 936853183077679166) (lf 3195211) (lf 3195211))) (node (node (lf 10671579283) (lf 123151745286168) (lf 10671579283) (lf 10671579283)) (node (lf 12027736542807803314182) (lf 9371927874227233570870) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857656139946) (lf 828747003226963980) (lf 130857656139946) (lf 130857656139946)) (lf 3441023)) (node (node (lf 15235080355) (lf 981884780365135900) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 9150639012831959007304) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 6493992585651732906004) (lf 2023607) (lf 2023607)) (lf 136347495137291))))) (node (node (node (node (node (lf 155653) (lf 100059182366731) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 1116992771199516700) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027448519) (lf 9150566961834990714964) (lf 14027448519) (lf 14027448519)) (node (lf 25233924200) (lf 7453250299084138692628) (lf 25233924200) (lf 25233924200))) (node (node (lf 13490004101) (lf 116557292929088) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 1144014369366392876) (lf 7449468967) (lf 7449468967)) (node (lf 1745097) (lf 7453151213295266594824) (lf 1745097) (lf 1745097)) (node (lf 3522845) (lf 909828290536620064) (lf 3522845) (lf 3522845))) (node (node (lf 14026940553) (lf 1053968763756265483) (lf 14026940553) (lf 14026940553)) (node (lf 12819194011) (lf 1026930672914726964) (lf 12819194011) (lf 12819194011)) (node (lf 15369789603) (lf 7453250292487068925960) (lf 15369789603) (lf 15369789603)) (node (lf 3359055) (lf 999906876395864132) (lf 3359055) (lf 3359055))) (node (node (lf 18143888236565) (lf 139646432968728) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503777987) (lf 9371954895824997842998) (lf 15503777987) (lf 15503777987)) (node (lf 876589) (lf 6272613637970259607564) (lf 876589) (lf 876589)) (lf 9060122635))) (node (node (node (lf 1204359) (lf 126452897726508) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1117002666804314140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 8486511200076538052698) (lf 1712335) (lf 1712335)) (node (lf 3187075) (lf 909808495569223700) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 981894678989979720) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1369121227842879504) (lf 1117002666804314156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12765570287405265141786) (lf 675614717875765256) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 765702103586127908) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 3489890328) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833775) (lf 1144034160575987764) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369781444) (lf 7305766411889671651336) (lf 15369781444) (lf 15369781444)) (lf 3277151)) (node (node (lf 6375596059) (lf 1008926169741606936) (lf 6375596059) (lf 6375596059)) (node (lf 12101532530700077023240) (lf 1035944469373550656) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718439) (lf 7674611223571009454092) (lf 17114718439) (lf 17114718439)) (lf 109960491499544))) (node (node (node (lf 2483134469) (lf 116557292929076) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 1053965465221333020) (lf 12416589961) (lf 12416589961)) (node (lf 1794259) (lf 9371999954911015813216) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 7453250300183650320406) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 1035944469373550603) (lf 1187979) (lf 1187979)) (node (lf 169328347856916) (lf 1117015860944044076) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913288357932668928030) (lf 6493974564656153624584) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424567) (lf 999890383721447462) (lf 3424567) (lf 3424567))) (node (node (lf 116558232961156) (lf 116553870049304) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 900819985864589366) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7674755336560062316552) (lf 135805726941383) (lf 135805726941383)) (lf 3342697)) (node (node (lf 35736342749209) (lf 1117021358502264856) (lf 35736342749209) (lf 35736342749209)) (node (lf 12175328519692063694858) (lf 1117018059967332416) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)) (lf 136348502523928))) (node (node (node (lf 73735) (lf 100059853537291) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 119852807651372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728711) (lf 6272523563778688778248) (lf 1728711) (lf 1728711)) (node (lf 3277079) (lf 6494019610548032061466) (lf 3277079) (lf 3277079))) (node (node (lf 1140957193) (lf 1035951068658057312) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 1035927976698888244) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818512) (lf 8781388844198808289288) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227973) (lf 936856486981271620) (lf 3227973) (lf 3227973))) (node (node (lf 13745439023113) (lf 136347495333912) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295834821) (lf 8043735279319965663286) (lf 14295834821) (lf 14295834821)) (node (lf 1621361843598311496) (lf 7305577262904345001996) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3424633)) (node (node (lf 15033704592) (lf 116553870114844) (lf 15033704592) (lf 15033704592)) (node (lf 13960298636) (lf 9371927884122838220872) (lf 13960298636) (lf 13960298636)) (node (lf 8523800631) (lf 6272613642368306118676) (lf 8523800631) (lf 8523800631)) (lf 116557561364508)))) (node (node (node (node (lf 155659) (lf 9328656428) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 123151745286172) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972619) (lf 8634085149367948017748) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 792714905257377812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106507) (lf 123151745286155) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 123151745286188) (lf 12819243183) (lf 12819243183)) (node (lf 2040009) (lf 5682272789415183171592) (lf 2040009) (lf 2040009)) (node (lf 3195173) (lf 855771897110446112) (lf 3195173) (lf 3195173))) (node (node (lf 7674638256168252833928) (lf 1117019160754192486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356211743) (lf 1144024264971190324) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 7231916385199915925512) (lf 15772442819) (lf 15772442819)) (node (lf 3293521) (lf 8781650087062056714310) (lf 3293521) (lf 3293521))) (node (node (lf 10477894764999764770828) (lf 1026930672914726936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120453701) (lf 8634112154473037873206) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 7453205258689818394636) (lf 69826438324327) (lf 69826438324327)) (lf 9060057112))) (node (node (node (lf 1335435) (lf 128649974349835) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1035944469373550620) (lf 15503646887) (lf 15503646887)) (node (lf 1712273) (lf 8634103167064992415834) (lf 1712273) (lf 1712273)) (node (lf 3318163) (lf 5903651740395191353366) (lf 3318163) (lf 3318163))) (node (node (lf 139271) (lf 1026930672914726923) (lf 139271) (lf 139271)) (node (lf 1450129) (lf 1026937269984591916) (lf 1450129) (lf 1450129)) (node (lf 122060489244874) (lf 6272586614173472079880) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244337) (lf 891802893152731172) (lf 3244337) (lf 3244337))) (node (node (lf 7748434236364146507923) (lf 116553869918232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 1117015860944044084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 855758702970912776) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 10805829787) (lf 1144034160575987736) (lf 10805829787) (lf 10805829787)) (node (lf 14027399367) (lf 1008926169741606976) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 891813890684928012) (lf 17114718383) (lf 17114718383)) (lf 119856096296984))) (node (node (node (lf 78582687194285503361908741) (lf 123154362794036) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101166211170440) (lf 1053967664244621340) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698569875) (lf 9371981942711529554020) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 882787997316579350) (lf 3293453) (lf 3293453))) (node (node (lf 1695889) (lf 1026940568519524363) (lf 1695889) (lf 1695889)) (node (lf 11437260579116744491030) (lf 1144039658134208556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114603743) (lf 7305631303900850290696) (lf 17114603743) (lf 17114603743)) (node (lf 3244351) (lf 101166479114282) (lf 3244351) (lf 3244351))) (node (node (lf 14228299908) (lf 128649974349848) (lf 14228299908) (lf 14228299908)) (node (lf 14161633475) (lf 1026920777310011446) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 999873891047030792) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244399)) (node (node (lf 53328528777241) (lf 4295327772) (lf 53328528777241) (lf 53328528777241)) (node (lf 15772278987) (lf 1117021358502264896) (lf 15772278987) (lf 15772278987)) (node (lf 2023651) (lf 675621314945531924) (lf 2023651) (lf 2023651)) (lf 2953019403))) (node (node (node (lf 1122439) (lf 954863185621057590) (lf 1122439) (lf 1122439)) (node (lf 3288702989) (lf 128649974415404) (lf 3288702989) (lf 3288702989)) (node (lf 1826967) (lf 7453115184498247565320) (lf 1826967) (lf 1826967)) (node (lf 3424537) (lf 909828290133966874) (lf 3424537) (lf 3424537))) (node (node (lf 2214731785) (lf 1053965467436007520) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 109955995140148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 7010510420318724866056) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 1261025489527685128) (lf 954863182198259736) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14295801989) (lf 8634031089679745056822) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 666609717644263436) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 2886000675) (lf 126450682724380) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 9371954905720602493000) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 7231844334202947633172) (lf 2040055) (lf 2040055)) (lf 125351036682251)))) (node (node (node (node (lf 548883) (lf 119852807585799) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 136347495432220) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 140204310388959) (lf 855765300040679444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1155211) (lf 126453166161984) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 136347495432236) (lf 16040452267) (lf 16040452267)) (node (lf 16711950537) (lf 6493929528659879837704) (lf 16711950537) (lf 16711950537)) (node (lf 3227943) (lf 891800694129475616) (lf 3227943) (lf 3227943))) (node (node (lf 5570207763) (lf 1117021358502264843) (lf 5570207763) (lf 5570207763)) (node (lf 11732417495893667069982) (lf 1035944469373550644) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778806309) (lf 792708308187611144) (lf 6778806309) (lf 6778806309)) (lf 3490133)) (node (node (lf 1279039888305586188) (lf 1144024264971190296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453641) (lf 1008916274136809536) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 7453223273088327909388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328558104))) (node (node (node (lf 1597603) (lf 136348770959404) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 1008926169741606940) (lf 12416508069) (lf 12416508069)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 8191048005539336503318) (lf 3514795) (lf 3514795))) (node (node (lf 253963) (lf 1053952273028038728) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 1144030862041055276) (lf 3557187603) (lf 3557187603)) (node (lf 999919527894007962) (lf 7305604282303086018568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375413) (lf 101166210678822) (lf 3375413) (lf 3375413))) (node (node (lf 29139004497941) (lf 126450682527768) (lf 29139004497941) (lf 29139004497941)) (node (lf 1597507) (lf 1117018059967332404) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 8191237149027105013768) (lf 61029808365607) (lf 61029808365607)) (lf 3539297)) (node (node (lf 10671579287) (lf 1117015860944044056) (lf 10671579287) (lf 10671579287)) (node (lf 13490495625) (lf 1144034160575987776) (lf 13490495625) (lf 13490495625)) (node (lf 1949904) (lf 1071957875780075532) (lf 1949904) (lf 1949904)) (lf 125353386082328))) (node (node (node (lf 13221568645) (lf 126452897726516) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1117019159478976540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 9371999958209550696550) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 999881587628425238) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503480342) (lf 1117021358502264876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17114587355) (lf 720650714149552136) (lf 17114587355) (lf 17114587355)) (node (lf 3375425) (lf 909828291610361904) (lf 3375425) (lf 3375425))) (node (node (lf 10256524826167014998022) (lf 4295393304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042054213) (lf 7822320307239519846454) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 5903624713299868942348) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342703)) (node (node (lf 53330676293657) (lf 123151745122332) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314768067) (lf 8412670170690432434248) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763)) (lf 9328558108))) (node (node (node (lf 1122313) (lf 1035927976698888199) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 900819985864507436) (lf 3288719403) (lf 3288719403)) (node (lf 14967005383) (lf 5534689829625983565832) (lf 14967005383) (lf 14967005383)) (node (lf 3195163) (lf 738678306798600224) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 1035953267681312868) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 125351036977204) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 7674593206973476683784) (lf 15101206689) (lf 15101206689)) (node (lf 3424585) (lf 882809987549134910) (lf 3424585) (lf 3424585))) (node (node (lf 85232590831888008332066826) (lf 109955995140120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 8412697182392592056374) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 675616916899020812) (lf 131407411765419) (lf 131407411765419)) (lf 3359103)) (node (node (lf 15235063971) (lf 100059853537308) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 9371972920119112007752) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 8191075026037589147668) (lf 17114783927) (lf 17114783927)) (lf 128649974218763)))) (node (node (node (node (lf 1138821) (lf 123154631229484) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1008916274136809500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396644407632502259728) (lf 9371981933915436531796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204243271870) (lf 7674737328758622568468) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1155085) (lf 139647037456448) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1008916274136809516) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 7305586267904576503816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 1071944679627227168) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 1144050653854679160) (lf 10403094675) (lf 10403094675)) (node (lf 12819292319) (lf 1008926169741606964) (lf 12819292319) (lf 12819292319)) (node (lf 57731139018789) (lf 909828288926007304) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)) (node (node (lf 4228128799) (lf 1035944469373550616) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 1117002666804314176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943847) (lf 828755799320117260) (lf 16040943847) (lf 16040943847)) (lf 9060220952))) (node (node (node (lf 1409359877) (lf 9328656436) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 1117012562409111580) (lf 12416508041) (lf 12416508041)) (node (lf 1745107) (lf 8634103170363527299168) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 1008922873824018516) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 1117012562409111596) (lf 1466531) (lf 1466531)) (node (lf 69825498701903) (lf 693629116385280008) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 882796793409601574) (lf 3506485) (lf 3506485))) (node (node (lf 29139004465157) (lf 3490021400) (lf 29139004465157) (lf 29139004465157)) (node (lf 5033746499) (lf 1144040757645852724) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 7674737322161552801800) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 14966579351) (lf 1117018059967332376) (lf 14966579351) (lf 14966579351)) (node (lf 58829174300739) (lf 1117015860944044096) (lf 58829174300739) (lf 58829174300739)) (node (lf 1704112) (lf 5682272796012252938260) (lf 1704112) (lf 1704112)) (lf 126450682494987))) (node (node (node (lf 11074183301) (lf 136348502523956) (lf 11074183301) (lf 11074183301)) (node (lf 15771984035) (lf 100059182432300) (lf 15771984035) (lf 15771984035)) (node (lf 117112149942421) (lf 5682227753418909384712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 7305631313796454940698) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 1026943867054456839) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 900819985864507444) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587295) (lf 7305649318299359805448) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 891817192172601406) (lf 3522881) (lf 3522881))) (node (node (lf 12282159251) (lf 123151745187864) (lf 12282159251) (lf 12282159251)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017)) (lf 3424627)) (node (node (lf 123156108132496) (lf 136347495268380) (lf 123156108132496) (lf 123156108132496)) (node (lf 13624713357) (lf 8265123239698251857992) (lf 13624713357) (lf 13624713357)) (node (lf 8523817079) (lf 7674539170375017906196) (lf 8523817079) (lf 8523817079)) (lf 9328656412))) (node (node (node (lf 9740205138888510980100) (lf 1116992772475125814) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1026920777309929516) (lf 3154468903) (lf 3154468903)) (node (lf 16577716375) (lf 828743704423596040) (lf 16577716375) (lf 16577716375)) (node (lf 3375389) (lf 7453250305681208459296) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 1117018060974129252) (lf 11879456909) (lf 11879456909)) (node (lf 1564827) (lf 139646432968756) (lf 1564827) (lf 1564827)) (node (lf 7181492323) (lf 6494019600652427411464) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 7674737355146901635140) (lf 3244363) (lf 3244363))) (node (node (lf 120407194820755) (lf 125351036977176) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736546106405347334) (lf 8412724203990356328502) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857655943338) (lf 7010456379322219577356) (lf 130857655943338) (lf 130857655943338)) (lf 3506559)) (node (node (lf 12013887651) (lf 1008906378532012060) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 9371999941716876279880) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 6494001592850987663380) (lf 2039929) (lf 2039929)) (lf 136348770959388))))) (node (node (node (node (node (lf 286725) (lf 100064886702124) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 109955995140124) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966989007) (lf 9371927890719907987540) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 765693307493105684) (lf 16712130745) (lf 16712130745))) (node (node (lf 13490069641) (lf 116553870213131) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 109955995140140) (lf 7449600047) (lf 7449600047)) (node (lf 2040021) (lf 7674512142180183867400) (lf 2040021) (lf 2040021)) (node (lf 3211553) (lf 999900283084193824) (lf 3211553) (lf 3211553))) (node (node (lf 11879587985) (lf 1053968765970890854) (lf 11879587985) (lf 11879587985)) (node (lf 104465551409306) (lf 1035937872303685684) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772475619) (lf 7674611221371986198536) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 1071964470836527172) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236557) (lf 954873077803057176) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503843527) (lf 8486529194683838267446) (lf 15503843527) (lf 15503843527)) (node (lf 827437) (lf 7010483400919983849484) (lf 827437) (lf 827437)) (lf 123154362793995))) (node (node (node (lf 1335431) (lf 126450682658827) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 1144024264971190300) (lf 12282290339) (lf 12282290339)) (node (lf 14027448521) (lf 8634085152666482901082) (lf 14027448521) (lf 14027448521)) (node (lf 3195139) (lf 936830093333495828) (lf 3195139) (lf 3195139))) (node (node (lf 9731940485) (lf 1008916276754251848) (lf 9731940485) (lf 9731940485)) (node (lf 11215908654132681342992) (lf 1144024264971190316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 5903651732698609958920) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 792723701350400036) (lf 3457325) (lf 3457325))) (node (node (lf 14161207443) (lf 100059182235672) (lf 14161207443) (lf 14161207443)) (node (lf 140200551833759) (lf 1026943867054456884) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369781412) (lf 7453340364479616499720) (lf 15369781412) (lf 15369781412)) (lf 3318163)) (node (node (lf 4228112407) (lf 1026940568519524376) (lf 4228112407) (lf 4228112407)) (node (lf 12101532530700077006856) (lf 1053958868151468096) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911055) (lf 765688909446594572) (lf 16040911055) (lf 16040911055)) (lf 116557292929048))) (node (node (node (lf 2483200005) (lf 116557561364532) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 1117015860944044060) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728707) (lf 9372063005305799114848) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 101165136936982) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 169328347742228) (lf 1144037459110920236) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913288357382577569822) (lf 828750301493461000) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473719) (lf 8781650069469870669862) (lf 3473719) (lf 3473719))) (node (node (lf 14228299922) (lf 119852807585816) (lf 14228299922) (lf 14228299922)) (node (lf 15235326147) (lf 954863182198341686) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 8191264170624869285896) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 53330676293663) (lf 1144042956669141016) (lf 53330676293663) (lf 53330676293663)) (node (lf 99740291233317385788735498) (lf 1144039658134208576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 7305586274501646270484) (lf 811059) (lf 811059)) (lf 136347495104523))) (node (node (node (lf 188423) (lf 100064886784054) (lf 188423) (lf 188423)) (node (lf 3020251149) (lf 123151745187884) (lf 3020251149) (lf 3020251149)) (node (lf 1728663) (lf 6493884492663606050824) (lf 1728663) (lf 1728663)) (node (lf 3293463) (lf 828755800259641370) (lf 3293463) (lf 3293463))) (node (node (lf 2214731789) (lf 1035951066443415563) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 1053942375476805684) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818464) (lf 6272640657369000624136) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 107764488405060) (lf 3162439) (lf 3162439))) (node (node (lf 18143619768329) (lf 139646432870424) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369576645) (lf 8265096208204882935862) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 1335331) (lf 119852807651356) (lf 1335331) (lf 1335331)) (node (lf 13557596300) (lf 8412724213885960978504) (lf 13557596300) (lf 13557596300)) (node (lf 7986798647) (lf 6493974571253223391252) (lf 7986798647) (lf 7986798647)) (lf 119852807454731)))) (node (node (node (node (lf 286731) (lf 109955994976263) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 125351036977180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 891813891221798932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 221195) (lf 125353386082368) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 125351036977196) (lf 16040468655) (lf 16040468655)) (node (lf 15101239497) (lf 5903633718300100444168) (lf 15101239497) (lf 15101239497)) (node (lf 3227941) (lf 7305793446681575456800) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 1144040758250029158) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 981901273039798324) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 7305703361494888349704) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 1071978764487688286) (lf 3342673) (lf 3342673))) (node (node (lf 1279039888305635348) (lf 1035937872303685656) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259987013) (lf 9371981917422762115126) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 720652913172807692) (lf 69826438291535) (lf 69826438291535)) (lf 2952986635))) (node (node (node (lf 1597579) (lf 128652189450284) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1053958868151468060) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101206729) (lf 9150612001129799385178) (lf 15101206729) (lf 15101206729)) (node (lf 3326211) (lf 6272586621870053474326) (lf 3326211) (lf 3326211))) (node (node (lf 253969) (lf 1035937874518523976) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1035944469373550636) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 6493947543058389352456) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260721) (lf 936838889426518052) (lf 3260721) (lf 3260721))) (node (node (lf 1220629) (lf 119852807454744) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 1144037459110920244) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 7305793433487435923464) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 10805829783) (lf 1026943867054456856) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614601) (lf 1026940568519524416) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485287) (lf 909828289194442764) (lf 140203773485287) (lf 140203773485287)) (lf 123154362794008))) (node (node (node (lf 9463472261) (lf 123154631229492) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 1117018059967332380) (lf 101166882275464) (lf 101166882275464)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 1035947767908483083) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1053968763756265516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 7453205256490795139080) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 7453376411968333201450) (lf 3309887) (lf 3309887))) (node (node (lf 1237015) (lf 136347495268376) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1035927976698970166) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1071931485487693832) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260783)) (node (node (lf 35736342732817) (lf 109955994976284) (lf 35736342732817) (lf 35736342732817)) (node (lf 14698504387) (lf 1144042956669141056) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 5903651739295679725588) (lf 2023635) (lf 2023635)) (lf 9328492572))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 136347495333932) (lf 3020201997) (lf 3020201997)) (node (lf 2023623) (lf 7674476113383164837896) (lf 2023623) (lf 2023623)) (node (lf 3490073) (lf 8191210137324945391642) (lf 3490073) (lf 3490073))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 116553870213172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 7231871349203642138632) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 111063023288394) (lf 3293511) (lf 3293511))) (node (node (lf 1261025489527668744) (lf 1026920777309929496) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15369543813) (lf 9150539923744552026166) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164155175485482) (lf 8781316788803793485836) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3187075)) (node (node (lf 11208532131) (lf 128649974415388) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 8486529204579442917448) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7305631310497920057364) (lf 16712130743) (lf 16712130743)) (lf 125353654517788)))) (node (node (node (node (lf 548899) (lf 119852807585803) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 139646432968732) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (node (lf 140204310388927) (lf 7305793440084505690132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269899) (lf 128649974513675) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 139646432968748) (lf 12819226791) (lf 12819226791)) (node (lf 136354475966664) (lf 828744803935240200) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260711) (lf 909815092638990368) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 1117021359777448042) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 1053958868151468084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 55531981545509) (lf 855785093397463048) (lf 55531981545509) (lf 55531981545509)) (lf 3539285)) (node (node (lf 1302559) (lf 981901273039798296) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 1026930672914726976) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538449985582) (lf 738667311682322444) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 100064618266648))) (node (node (node (lf 7158066364012550996100) (lf 139646432804875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 1026940568519524380) (lf 11208532105) (lf 11208532105)) (node (lf 6107603027) (lf 9371999951612480929882) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 6125039690877872898070) (lf 3547567) (lf 3547567))) (node (node (lf 385035) (lf 1117002667811340360) (lf 385035) (lf 385035)) (node (lf 1499315) (lf 1008926169741606956) (lf 1499315) (lf 1499315)) (node (lf 1826911) (lf 7453178234893030866952) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))) (node (node (lf 46731190542357) (lf 128649974218776) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 1144039658134208564) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 882780300735184904) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 12819095707) (lf 1144037459110920216) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 1026943867054456896) (lf 14027399305) (lf 14027399305)) (node (lf 1949872) (lf 882782499758440460) (lf 1949872) (lf 1949872)) (lf 125351036649483))) (node (node (node (lf 10000375941) (lf 126453166161972) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1117021358502264860) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531270608053633044) (lf 9372063010803357253738) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 6272613645666841002010) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 1144034160575987719) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 1144042956669141036) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 6125057697579801018376) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 882802290967740464) (lf 3408193) (lf 3408193))) (node (node (lf 10256632915856673923078) (lf 109955995041816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11953940565910847266882) (lf 8043681236124437119030) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)) (node (node (lf 53330676293649) (lf 125351036813340) (lf 53330676293649) (lf 53330676293649)) (node (lf 8634058124478159274122) (lf 8486457146985404858440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691)) (lf 100059182235659))) (node (node (node (lf 40133852274697) (lf 1035927978913873974) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719399) (lf 954863182198259756) (lf 3288719399) (lf 3288719399)) (node (lf 14161600663) (lf 5682263782215928414216) (lf 14161600663) (lf 14161600663)) (node (lf 3244315) (lf 7305658338692754096160) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 1035953265466703883) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 126450682822708) (lf 16644513974) (lf 16644513974)) (node (lf 123709957996704) (lf 8191102041038283653128) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457353) (lf 891817186803892286) (lf 3457353) (lf 3457353))) (node (node (lf 10404368998033204142090) (lf 116553870213144) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12027628456416746422278) (lf 8486484158687564480566) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129207851638955) (lf 6051225687487578062860) (lf 129207851638955) (lf 129207851638955)) (lf 3383707)) (node (node (lf 11476983971) (lf 900819985864507420) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 8634112164368642523208) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 720657311219318804) (lf 2023655) (lf 2023655)) (lf 128652189450268)))) (node (node (node (node (lf 1204357) (lf 125351036813319) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1026930672914726940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513254010252492816) (lf 9150639019429028773972) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204243140798) (lf 8191246162823429537812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 24740957921293) (lf 139646432968715) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 1026930672914726956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1558297154224275482) (lf 7453160220494521352200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 1144050653250650123) (lf 12013707411) (lf 12013707411)) (node (lf 17114325175) (lf 1026940568519524404) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 936849886690279432) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 6375612447) (lf 1053958868151468056) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874249) (lf 1144024264971190336) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 7010528436916257636364) (lf 17114718443) (lf 17114718443)) (lf 4295163915))) (node (node (node (lf 2483101701) (lf 109955995041799) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 1144034160575987740) (lf 12416589989) (lf 12416589989)) (node (lf 14698586323) (lf 9371972933313251541088) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 720658410730946582) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 1008922874092453972) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 1144034160575987756) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 6051252706886319079432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 8191246172719034187814) (lf 3522869) (lf 3522869))) (node (node (lf 46732801187861) (lf 100059182366744) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 1117021358502264884) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599)) (lf 3178857)) (node (node (lf 14966841503) (lf 1144039658134208536) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 1144037459110920256) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947)) (lf 126453166161944))) (node (node (node (lf 13221666949) (lf 136348770959412) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 4295393324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295802005) (lf 5903588682303826657288) (lf 14295802005) (lf 14295802005)) (node (lf 3162391) (lf 7453205266386399789082) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 981884780365135924) (lf 135802102669479) (lf 135802102669479)) (node (lf 9371954918371161129118) (lf 7453223270889304653832) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 909831590682116158) (lf 3547567) (lf 3547567))) (node (node (lf 12282224791) (lf 125351036878872) (lf 12282224791) (lf 12282224791)) (node (lf 14295802051) (lf 8633977046484216512566) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 15033704606) (lf 139646432804892) (lf 15033704606) (lf 15033704606)) (node (lf 14027366541) (lf 8412697192288196706376) (lf 14027366541) (lf 14027366541)) (node (lf 8121147495) (lf 693635713455046676) (lf 8121147495) (lf 8121147495)) (lf 109960223064092))) (node (node (node (lf 9740205143286557491204) (lf 1144014369366392843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243499) (lf 1035927976698888236) (lf 4228243499) (lf 4228243499)) (node (lf 16577519767) (lf 7010429355525432049672) (lf 16577519767) (lf 16577519767)) (node (lf 3391773) (lf 7305703374689027883040) (lf 3391773) (lf 3391773))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 1466539) (lf 954873077803057204) (lf 1466539) (lf 1466539)) (node (lf 15504023779) (lf 828755799051681800) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 8191246189211708604484) (lf 3260747) (lf 3260747))) (node (node (lf 14698143899) (lf 126450682822680) (lf 14698143899) (lf 14698143899)) (node (lf 12027736546106338197510) (lf 8486511180285328752694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207784521898) (lf 7231817308207136849932) (lf 129207784521898) (lf 129207784521898)) (lf 3539327)) (node (node (lf 15235113123) (lf 1026920777309929500) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 9372062992111659581512) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 7305658332095684329492) (lf 206716307161192) (lf 206716307161192)) (lf 3490021383))))))
set_option maxRecDepth 524288 in
private def p28070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c0c14f2580aa3c92788c0711e2141a614d8fe89f3b01bc7ce5067811e044c0c28172a0cb143401b46a78d761d5c3534fdd81de3f72831c06f035e0582830d061030e06146b350619b1a06246f842a784f203cc15346ab824a0c1a34fc6ab0d3d40060d1806905964002153c32b054d10863838420a0bf06cc27881dca0bb17342bf505b8cc61b3282cc4df20af111425946cf8e4e1b3a381c6d30e05415621483e08ce71dbc3395053812e06e48245051835e03827f1cfe304ad0ece02a83b2a09f09847e0421f80d2087a32bc4070b75030e32b80c2a09b01a41658fb2a097042c20280e0a093042c823c40701c13ebe7d780a4a08b02447da5043855a40da7bac6e70c7519460618f750ca1410615580e0a07f19d437443c7867a0f1a7d9cfb301853e4613e8f90a07b042c81c503b8dd21bee3b886faa073026414480e08dd7019406186510ede18ec03e80071f25195606186510caa1dbc3af863b0dd601ec0048376a06b030c32886550ede1d7c31d86eb206a0dda1ebc09b07ad40de038828b01c140c60d1808f206140d6004807ca0670b2c34c5031822e0b2c7da502f8076029232cc0c30cb21c9c3a985988d4318fc350501d81de0fd480e502b87da019419e902aa05b0194815c39506f140a607783fb0a66407232dc65b0185409e3068318a04b030c328876f0c7601f2811c45f092d4086032816702a90f1e2b683c69e47138c791501f8c7e1c2a80ec3970c530194314501b8ca2030a7c9cf93043d1d6e3b9875b0b95406602e8142a02b019480a50178c7e1ab2040c0650101405601f8078a027059c07682770d3140460328f8ea01f0194020839d00f5403619582a89f37138c211469980ca3efc3938699043a004c0038f9a9f7f019432186671f7d3ece7d98222a017198c33b4fa38032030c7d186268d4b1c9c3525009851e16c2372c75f0dc91bc636986f09f5f3ebc06146538ca6030a791c0c308463c8c3285007851e16d2802cfff0665400e31f864aa003045c0a942538122094a326c6a50e4e19327ecc09501fa3f627ffc7650db13ff64cf8963162e04dc4f7499f933e04d409d8a2e933f267c09f89369f0b10dc7c246358c6a1c527fdcf4709cd3fe62ee86008e371dcc38d47658ece1d927fbc65901851c463b987109feb058c1624ff3852a16da7f8cf7905853fbe35f86df1fdb1db478b4feb8bba3eae35f86df0eda180a7bdc0fb1f551dd63bb87751ef53fa620480e09fcf105426f462d81f218b27c6c0c9019e3e327f2c06f03760b6c0b04fe381863e8c34f469d8ede1a7234ac75f0d2918fe3af863e9fbb01a47ee4fb580ce030c7da81589fbf3de430046499fbe19227f0c69f1fbf1aac1524fdd807a01e27edc7710c913f6602c80a89f93024403481ed1f9209543498fd78ee21a7a7d9cfb30d293f560348fc89fa706640c38fd18186028c7d7c6510ede191a348c0e904d20a92316c095009e02a2312c6910d321894316863b0dde3eba7e7c655018518a606186510caa1894314863b0dd63ebe7d7807c9f9b1d7c3754fcb8d620a927e4c1ed043d3f1e19e837e9f8b04247e1c4f503c53f0606186510c4a1aa41524fbf80f200140a94fbd8c921aae3b886aa9f77026c7dcc40301c13ede7da80c29f633ec406146638ebe198a7dac6631f671d7c32a4fb18cae3cc40a946b18c5a1ac27d7c00906f13eb62c68a6a9f5702547c6465f8ede197a7d0c0671f413ea6033803f01da059c7c7c07901863e3c31d46798ea219e27cbcf970d213e9e0d081529f4b1dbc34846758ee219d2373c76f0dcd3e8e3b886529f43045c7cfc0c30caa18a433181549f3b046c0b046658cca1d4434b4f9b82a601e47ccc65f1f2f1dbc31d465d8ee21972796c09b1e593e5631686989f271a64061862d0cb13e460f6821c9f1f1dbc3284f8d80ae02a27c5c45f02913e2678d85fe9e3f177478f46c98b4a187231bc6370d913e1e0fc81fb0bb13e162298f838e2a180c31ac6350ed53e062ee8f7b0c7318e43ba4f7f839a139a7bec5df0aba17fa7bdc5dd0c253de63b186b78ee61ada318c7650c621b6419646398c721d843014f77853a0cb27bac6250e0e107a7b9c12f05893dc62e482c49edf17743014f6d83e600da7b5c1d309cd3da638984529ecf1cc431a86db065d3d962f286129ec7075419746d58daa1b063bb86c09ec31c443b9872c9ebf074c19746b98d720cbc31886d89ebb1dd43bb86b49eb70ac4162475d8eba172a7acc6810e271d9c3894f578bd21872337c6350cdd1c663bb87189eab18c436282d09ea71d9c35c4f5183fe0a5412f4f4f8522097a7a6c36b07c13d2e1e983e09e9313947a3c7650ece1cba7a2c5e5061e0b3a7a1c47b08ea04b27a0c11f02853cfe04d840b06920f5a79ec2a51e771a443b786a89e73033406e81dc9e6f01cc2fb83889e6b01b408080889e671bb4798c7510cc93cbe06980d9006d07ce0f981f50bb13cb620683d69e5701b408483b701113ca62da85bd051e3c9e20a80e089d312ec2744f25820201b41da808883cb031c06a81e083bf079406481de9e471dbc38343a9880a01cc1d4834107110ebe0368405075e0e221d9c06d020a0ecc04447378ee61cda790c5491e213c7e3008f1d8c223c6e3b08f198eee1dd278bc5e10c053c562208443006d3c4e30185c305853c460fb82910461) (q (ReplayFast.packedGroup 6 0xbdc08491190b790286050864d04a5446e2a48230a23306c408390f98916078a84ac1a1212943de2438148a03f407c20f50e9a03a192a873c56d0b2d436e04c829301c1436608881171aa53e7e0338f9ea1af06840b9900b02a9433e13181ed04a53ede03080369b9707ac13282528d3f09d4151869f04a524461fe852f06f1192632480a49217102c48848e79b9611a46e348c583363edc0ab48b19ea61b62413cf190c1d1fc6389877a829b11142574147829a007c0a3466da1ae19b446247bd86ce1492336c8271216239c3f8808f011a19b486781928cdb1fc486d86850e6a1a04389866d0fe2209c48584ed091a1ef4458813708b20e6c0b750d7904e121c48550b18cfe1cb2473c48b11cd24461a48388920b12ec27348f787a642c2413c82721ae23da467c43f08c1209e4678353104e161484e8904919f024c87b87630e36023c87c90e7118a432c46787611e321c4486c891108a210d4874910f8bba14041e984ad221e15e288bc58b0c1d439e873911586d61182889c5fb090144462fd82eca21f162c25b860ea21b0ac418782d0a2170dac29451098a0215e2883c3d3095944162818524a2071cb42724f479e8e180a880c505006d43fe25d84a0a1cf023c0498435087e439a87ec08f0126432c87dc4371ed33da438e50f9825e023c04690f70ec619fc0c987f0a1ef43647b78910a1eb1cb439787110eca114c2e08602a1e7075427650efa1de0b12878c5050a0600da877c5c30c0543b621f84aca1d343a448250eb885616d2874c585104d439e25188cea1cb16b407050e385fa12ba870cfff065d437e3b28f16a1bb04fc0c950db839a1ef286cc5f321ae23dc4138585120a14042cf857b05f6187286bc587104d43562808526a1a7023c04690d183a60642867c1370f794336203843301c1432e21b84a2a19301a43778fcd1f2a3f3c007821e9cdf024c1fc87329c93025407d80e09c6b0f5c1a183e89c6338c40d08e489c6338d471881a91cdd38d60d381a3035638d284bc109212d39260d281a31c91431e19e8397218b0de47bacf7500f9411e0d98109208d430e03387551e66056218ac27906560c52860c04101de0e7403e50bf8a0e15e285ec27906563fdc3678314a17701041c8837921733dd403d4d8da172333c0728d8ca17303b40738c6ca16f048c83150b58bb207cc01b8503042942ce0d382cb02a542c622284c9095941962879064a15f14fc2a285d8a117069484550ad8de20dda7f1c09104fe3f8a7cbcf97043d400616590010cca0872855c4050711134626890a98b56186a853c437093942960f490151f2e0872851c06f03760382850c5f3099a187a84fc1bd02c142762808524a137167c2be505180de414284cc49902f1425e27981e0a12b045c0b95093834605ca848c28d037e4122793c1bf1e4d423e19b8376a11b1684070508b87f61dda834c1bb00de41a2844c1d901463f6c3435087843e005c1bc508584ee14c42ca4f2785363c9a841c5010afd420616186b70dae0cb2315c1551e6218aa83fc00906ed3cf613b85311e7a087a83ec031042941ee14d85b6a0f305548058174a0ef15fc280850f042941d60f98214a0e70d041c450718e661082837c5f30c3541b621785bca0d70a6c825c41301c140c621485bca05f1a54385502d81f602a2814c61905360ca27d4cfa90e11408632f8fa6a03b18fc03c4fcb9f96190a350c6a100f1406e7cc8078a0271b741974fe1868e0d142ec4fd380f23e647d34fc98be6133430d4fc78d821ad212ac27504c207ac7f082549f671cc427242f182ce3e9a174c2e90ba20bc27d7c2c903da3e443498fa99fae095a7cdc1a51f413e4e0468fae8eef01a47c9477380d23eca3b8c0e71fa51dbe049901c8ecf09dc814462580d618923afc19b1f511d761f88f9a8eb309e480643c781260f1a3abc28320611d561fb8fc68ea701cc8254751833640823a5c19b20251d261f7902c8e8b0234817474384fa3f2203ec06500f901e6032807880ff019403f407b80ca01ea0b9c08f02e50876034821c814b02340524255812209520bac08f02e905e6047817886f701ac1bd437980d60de2050c08d01410f0e04983c286ef01ac1bb437f80d60dfa1bec06b06f905de0478176844301a4110422580d20892111c06904450566033815882ab019c0aa415780ce055a0a9c06702a50f0604983c0878b024c1e240a3811a028a12bc09104ad1d063b3875c8e771d9c39d46f58ece1bd2362c7670d8919b63b3866c8cff1dcc33f473d8ebe1d02347c75f0d1d1cce3b7901a8c471dbc31146f98ede1d2a36fc76f0df11b7636f86dc8d7f1b7c35f46858dbe1a12338c6df0ce11cc639987308e3f1ccc38f47158e661c52341c7330d0501363ab804c8e731d5c39e46f78eae1bda2e5c7770b9510063bb84008da71ddc39c45898da61622394c6d30ea91c9e36987448e4b1b4c394470f8da61c3a382c7270ea51b8e39387428d1b1d4439246278ee2189a319c7710dc518be3b8868c8b971d642e545898e921622200c70508010136319804c803318bc00c462b8c560062313c6270031188e31180189f2301a47c84fa7822e019c7d350678332419a7a8c0991ea13d3e04c8f4e9e8301747a04f2180e23c82118c0710461097e04c825e871301cc1c4416180de0582044c06d011102a604a80a88307) (ReplayFast.packedGroup 6 0x1f042c2878c877b0ef48b94e3980de01b471c4d4d80e601b46a68f0b073e34fa8b9c5ed0c1135361ca83931a9945c680a863b04361cca840c2b1210142ee19b90baa1ef40a42aa4f0f855e3c3618482f29d8f0354063806d03aa078c6694e399b8a38e463e806f00da393e0b18c969c7301bc6e2806d198d371671c816702d2371271ccde902ca38e2099c133091a393c0f2848708d601cc0378ec71e1a05a40b28e3b1c7e0e5c450813b10813c36099848d1c9e11ac24381e51caa3b1c2fe807300e23c346f78de31bee0e5c45088a709d61cb439a88810a66159438886dd0e4e1164199864521813c360379173038d3b1e72a81e500e601c40368029003645c463c8c8b18f6320c29981c7071e32041b9919f112607544724ec5844a19940ac4e55804a006c0a44e4f890e123409980250036079471e81451d8938f6012801b1c7a05247634e3d80e601bc72a8e4f1c7a0e5c0e34ec782ca059c6fa4ec580de01b46518cd302c6322275fcf0d1d8a3afc2978ec69e1b3c3c78585311e193c3e29985371e1d3ece45d830f110121de2f58608826721dc6e087970f5e04cc3e5879d061e3d947d9877c9b8301c403785ef056e0bba43bc133077b0ef43e5486f861e3d94436c32d08031b743bf43bd80e201b417a87930f3a1e5c158830f0bca184c3bc877f0d6e1b741618401065904ce1de81330f5e1e7441cc1d30f1104ce1de813323360bd42f4807300e201b4012801b10c620e40ea884d10de121c0a491a110ee21b409d91b1191218642aa486f80e201bc0368025003632440b190f718f520e61de813300e201b4012801b107221bc4498487029246848d4887780e601b4012801b0292468409d8c830a66322a437c5e9235521b6037806d004a006c0a491a1027631d41658c7e90c721bc0ea8862877b04cc06a80c70bd2466c0f182f500e601c40368cc119aa333429983bd235621da1dec5e923360bd406a80c703c604cc0368cd300e6333466a8071198214cc0378c8f0596332430c8555090e46c2099d19b05ea01c403683bd02661ebc3ce87971b821e4a099d19b05ea121c1de886d026612344538869235e2102746c2b1027646b2442c6b7058921b6038806d108a22f443688851b8313ac158872d0e6a1adc36e82c306661006101829d04950ef6099848d038d0816039807100de059c0b48dc11b8e14cc6e641c7914e1e8c0ea88808267009400d919b090e052406a80c70bd2078c17a807100de01b403191ab23623a3407691a122e61ebc3c0879d0f2e1e4c0e382b109ca1cb439587350d6e1b7416282c3007a04cc1018079049618f431f829d065a1e34184830b040a3d5c7e786270b16167c1ba8401077a1f028b9c16702d237341cb88e69d1b009400d814900e601c403791731c7e3a5474d8e791bee14dc0b28e9d0f2e18641658e8ca2e7009400d814900e601bc1cb8e3b1bde05948b951b191ca1eec449885510ee230c0ea91af856204ec27591ad858a3d4c39751ab80e601c42d28554a35304ec63d51a7a33e1ed28d2d17122e5468e15b82f2a3431e9c45e81d51109467e0398071233b13fc2a9519b8bd2182212bc56d04ad466632086ed072a0ddc004807a862b067418a519784ee1dda312c625043d46560f49193850a087a027c04f01f202228c8c6e50df93cbe7978388a31f104c1c4518d822606240ba518b8bea18728c4c3c30b2a1c143805187893605e2813c1ab050e409a050c275014146160d0811702b1460e03381a91fed4606223834f0bb145fe13e8224a2fb069c0ac50798342045c0c2816320f145ee1b8805d0a5145e60ea9177a1c218128bad17522ee24cc09d8a2aa2ef04d409f899aa2eb257c4f58137162545ce3c487a7027e1e4a8b8d1710fa204ec3f05171826e04d4422516f92e215644b7516d8b4a17c430d516b8bbe17fa8b4c43d22cf17ec2ec51498b82170c8a45165888a12b44858480a2c706c486d516187a60f9a8afc4ff0a49457625d849ca2b70c3c1974f979f2e01f282ec09b013241728acc58510691b262f886c8a2af161c47f513d8f9e026c04c913ca2ab16742db515382763eae7d582c4a2a30ac409a82c49fdf3fbc162465987f219628a7c09b012a10ac1f24dd38132374c8a78187031237928a7cdd3012a02646ad81851b09453621b8452a287026c04b9142908f45344238795027e1ea2423c137026a211a8a6c78b0faa04ec3f2514b886e04ec8a4c453228f0b148a2c6bf0e2d450e21f84b29ba7025404c80971af2395c0c58dd2a28300ec863c3f5218d44fe27f85d8a27b16143fb90830b0e1fba7aac8030b0a216a6c3c09b0132426a6becd871af937ae2f0913e9b0f44f46f581891b0d39667aa877a9afb35f472c513f85a2180c31b876c9bab12ec24f4d7d9baa062c6be513d830a061c6b0513b9f32054a89cc6b704de0b1a89bc1fd03fe176289ac09104ea3fda311c06903d2188a899c3f9067a14dc1bf5131829a0f5a897c09307ee1cca896c28303563f3a895c0e901e6317a894c5e30c21449e08381b101c1449608381b301c13c4e19786d70db21adc3b28f12a247014c04451218362076a3bac7750ec1447e8708f16a17342e41bb511d8826186a07dc10901f635a287cc3ef072a0b567ba837c859b0b342e182d48c9b06c416482f70c9a43e288cc56d04a9028613180a08c9b))) (q (q (ReplayFast.packedGroup 6 0xdfc89982049da7039404980711c02035c03180270dd23f3437d8fcf078609f42b3825f1c0d321603683fb00e2018c6438c7b07b2321419e8c8b0a661d5437486fb0782126424d8e3718ed237e3c4806d072a0e4c645478980e601b43c48e4b11be3872707c1e904391eae039806f0ba61734240478988560e2c7078375096e0f64725878908b612b4039806f1b8e01b464184b703ca37bc24081670be61eac3d784bb0f9539560b38dee8f1301b40398e4b19060f7c0378dc70052006c1b984970c0e467c0f291651bde38dc0b387889c1f01cc8d78ed31caa383a8d8c7170d7e0b1a769d1af00da3b4c72a8c7c9da7392c76951af80da01cc22f91af18f918d631a8450a353074c27651a781de09dc819c7331f3e18ec0028078a007400c80a502383da1dda7eac27d1b953f4613e8fd49d83155476047758eea3fe2785c5370f753bfe063801b01513bd62f08fdf1eb53b662418e549c97117c72a4e1f83ca3a421bace1b06e93466690838f1a3138662fd91a28f0f1d8c35b8f5a86eb1e1c03983751c3a01cc03688df99060e7c710478980e637646f787891ac90dd61ba878700e6387c71084ef026623bc2ae88de8f0f0dd4038806f1c960e541c883971c4e38647008dcd1c5213bc3c383d907be38946b683f51bfe00ec07288e50a6e081671585b31c1a09dc1024789830e1e22725ce4b091604ca725c06d1c96322246fc55f11ca46ac46f4e4b80da3bd40368e4b1db13bd62778ed9a352321a1bac06d09c204e41ba81331c36321c7258c889d971bb47e68f311f9e00340aa4e4b871601b424b9115087a11841ec8c8500da01c463d80731906322c6ff85330ee22422449c58b00e601c429785510f7607544494d33871e34ca711cd4f071e34e270dc0250036050a47ac7c50c063df430285db0f76157c8d348c589fe149a3b8c55d0abe23d22b4c08f0ee11556141903286eb155409c8375118a01c403985510b160e2c099806f2046388c1c885691d7a3c0c2d98fb303ca3b5c70d8e909c4704cc03880730aa2162c0378f091d8239442d98fb303ca3b6474a8e1b81de09dc0b3819b20661f1478f87ca918b01cc1c5813300de0e741cb8e2320463bfc725846b02ce467c7e843758aaa04e41c58375118a0e7470d8e23826601cc81181e51d1d386e1ce838b026601cc03790231c96059c3e2855d0f752316039806f1ca204cc0f28e9502ce1eec3e28f4922d50dd62aa8139071604cc038806f00c60e441cb85691c463af478281e51d2203b40b38e1b0f8a1e0429b8375118a3c1c77a8f1f0c321f2a711c555071604cc8114e1b9d9624222b4d0231c99155609c80710aaa0e441cb8e271c0238a470c83d907be38946b6809307ea0cf401d80e51bfe386c71582850a6e15a270dc06f1b9a01c470081330b66383413b8e1b040b08140f28df6840b018c102819b1f1d386e038806d1212092c30282030ec62154705c6b7058d37fe19e83f501b203542968fb309be1264412cf0b06fd155609c813300e601bc70e8dc71c420e7470b83d907be386c6b2803b01ca155471185b31c1637fc41291ab03ca37bc0b38fd18f8a157c3da4dff8716156c2ae88fd06d6125a412c26d1049155604980731c4201bc6e380711bfe018c2c582850a620fe42a881e5112637bc0e9819b1fa115462aa85cd0aa146be7078ed3872e3842765cf490c09397672e839d07223baa72ecee3072e3b9a6c0c01106fd353676582631da5239e4738e5d0312362a473c18b030a36023c6c65f02a504e66a6839b02720e2c099807300de1e3447381e52046392c0b38e8e91cf04e46a6878d00de239c0f2903a91cf05a40b388e6a07701cc0378e3b02ca37ba3c6d03b071604cc3c687b5092e445621e9114a35717dc8cf51898bba183a3c6c5870f1941e61e98578a07735341cd839f027204cc3e286050ec61c44097807308b21e9c22f8f00918b0b2c14188c49a9b01cc09c806d01aa031c6a68ec783ba33326a6c38b026601cc09c806d092e01bc64e8d41073234bc8118c8302c61f142af836b0f6904e620c841b026635340368393072a0e3469b838b2342408c645811100e233e420b80d901aa16d40f287c10336058c09c8ec70506137c30c8d2c9d8f0e4c1ca806d02660e2c1c68d372046322c8d08d4d01aa031c76381dd0f813b1e0cd8499022241e40aa8cbd0cc212ac37d8ec71a913ece2f891aa9f433fec3024f0ba0760f022b4c56923113b1e19e83c09c7b06847d04e3781aa00940c14cc983423f02653c86318f231640c38c7690c7218c62f8189194d218e0c5818518b9006600c86f106fd0ef606a80c703c638e209cc7811f3d04ce09980d5018e01cc038806f077a078c24685ed090e43dc4318f0b114e071c45084e70e5a1cac3888f19199203c47638e3d09aa22948a68165027238fc71d8e370a6643e2763c8bb1f663d92664c1c7114e220406a80c703c601cc038806f00da3b1c66a8cc1199a323c29982cb199222ba785c0d5018e078c012801b1e161f048d08163029246a28d6c07300da346c1c98d20a35301cc03691a890c7035406381e310d2218c78587c0a353322c1c98c82a1ef0bd46e050c5802e001c8624cc9a1ee33228d0c07300de01b4652839319393c2e039806f073e0e5472881671d291f06039806d19aa0e4c66643bd877a04cc20b85b50b3e) (ReplayFast.packedGroup 6 0xe5c0138f030d42081431c81650f0201241cb8391004e0444097838b00e2076477e849702663a4475e81a907f603b46588f9f1dae0a142d98f0683b3081431c816500920e5c1c8803d004e044427084ef1d2203b468f81d88c73009c10280490c72058c31e8689004e3b4a344c4f50d1118f6097838b1e0201b424381331c9a12dc20b87ab1c021f0231cc027040a0e2c31a863d092e04cc31c84b70f5518f60978efc8c7301b42438e010f4e1eec29287b506aa156c69b4635890618e209cc43708a1009e09c838b00920814038806d0c6a009c0b2863d1126121c47a8c73198214cc484836b0ee131ce24181e491eb0e2c0b2889308b601cc037806d0bee120c24081e519a20f646ff8cce912700a400d837323561f06038806d0c7a1f042998cf50d4233023e0c8c30276215231ec06d1a961a8466a40278c7a121c013863d0c0e18d409c835300e601bc3d3848b0f5e04cc25b8481086a1144388872d09d918f631c86350272120c3d788f50c7a1daa31ac13906a60814088812f0716058c0cd863509c21f0424b87c511ea1da40aa86f71e62190488a87b50abe0e9c01e8d728f83121c31cd1a5040918d610281630f5e122c10281630f5e0e2c0cd835302220124014801b0f8a120c1b987a702aa19a439287c10c72180c1fd863509811f062ed85df233e1eea31cc20502c61f1424187a70f02066c09c83530222012403980710c061d8c3b487610e221bdc78c86390f96184c307858b07fa0a1c2a88f9f0f7603b429783a68c7301cc03785f3099a120421a8450884318e43074139840a1f040b181390f0203d40cd804907260e54013807100da224c6398cf907ba35246438d150842011c11f8ce2990f09dc711442180920cf40368395072601c467c820502c603d409c878107de04440138d15047e338c31184209127010c44947c18092321c1ca87c09c4703d40cd83ef00c641c270bc59d0aa136de25581829b67066c0798f9e9a33094c35291348d1301b4665838f19a907660cd81111a32198c34481d9031636da68fc0ed07be406c68ccc811e0932c60888e231fb9325e1c88f0298d3181431ac4370c6918f639884ec8c4f1cc436d4027804e08140978c871c71009e036863d004e46b468f4027809201b4013863d1a31009e102806d00de18f464b811100e233ac02483df18d2010c1ec8d1d07ea0cf40138661216636cc68b81a105fa32c2013c07100da33ac06b8063004e1bec31383c319fe159c12f4db38c7a01b4102806f192e362e08881548c7b01240398395072e18f40728e5d1de20f7c6d9463d840a00f403c8049072e0e54102803d01ae01cc038806f00c6009c31d863d0dbe397475a8e471de204441ec8eef07ea0cf41e186270ace097c7664c8183520552024cc8700911a8606a80c71f851a1e70b839b073a3c22051c23f0a4d0126024820500e61a1c7418eff1cfe028c039901d1d29028e039803d1b1603943508c810c96028a640c0731b160394097903b19011a860398d8b01ca01bc71d80711cee04bc81d803d11ce1a8474581a70aa91a8603983051cf61a84132823f1ce51a8603880731cee07b413e80e50d42094a77fc20500e601bc3438e3b022201c473b812f009240ec7ee82770c761a7432f90b31d163c2c77f8d8b11ce0c148678e7aa03b0e7c1ce8e9307be3a3a785c073025e40ec0388e771fba18f47ed80ef007a3c2c749901d1d1e0e7474a501d80e60f7c0518d8a9e1701cc1cf8e948273138409c4ed980f2388e31d865f0ea135ce0768078990300f480e48e5a1d2386a343ceff009208140b480ed007a01cc03780790c7618f432f8fdb1c3635cc0888750809301cc0368205190e33340248687085634f2343c4e100da01cc0378c9d02c603d4343404980da01cc0378c9d040a321c666819b0222058c0aa86630d1219840248d3d01ea04e464081d88273138c09c404980da01cc66688e50086012463583df1a5d23967ed806d00e6239470dc18b1c35189e04881ed0c4d386e07380a29a1b17ec1794c8781aa031c0ed468780da01cc0378c9d033604440388cf1190e076434486870cc619d48598d2505fa419c65a4c8780e601b4640c18b11cb3bfc6354893831642221bac5d308c10816039806d06ea08146438c811db2386c039807100de01b41fd8f0b19de326c69b81e5035214cc66591af1a1a16cc2a88e23112623928d7c53304ee03cc864837f0022005c8cb4f0b80da009400d838f0286322a780c4971dfb10f42304ed9840a321c769c07300da39346978d3d07323502726cd331a6e0e346a54c81990e01cc0368c811c37386c6414e0180e601c42fb85529a670e4c6994c81840a321c700806d071e3202700c06d1db2322a640ce1b1901321e700839d190e01cc012801b02863882725c2cb0e95389e31d80789c3f09a40524e179dfa0e7c7804e0180e608146438e1b1c2d321e1cb839507220814781842b190e0e5c1c8820500de387c0b38e4c990f0dd41028391072a0e5c3c481a907f63c0c3c0807300e2018c75e91a71dae16cc2a88f0b1e0d237e26087250cd11e260378e4c840b392c10244558e221152102c78911be081464383970856389a643c06d0856321a642cc75072e3732102c8df06ea1e246428397190a0fec038806f1c4e38046e683d907be06a47128d6d01260cf401d80e51da6)) (q (ReplayFast.packedGroup 6 0xcb281dcf0b0276248a80dc3011fbb27242c289ee86030c047acc42b09ee2e047ac4f89814618227acd03b02992e0608385bc86032e04180922d15190c06903922b22ca2e047ac8f89027e477c1e7809b088a17b40a683010bb214143d5803706de14ac1018059058e0fa435e84170e6213b42c2901a9f1316145e64f59827e026c8ef9225152a2a1c22285ed029a05c418085d9028e077c4a084ff039a3d625c0d165027e48ac04d91df240e48949138f891fba47648d9858523ee2e028d9c5e5061e3d6c8d986b70b161b5c7bbcf770b6d47662c28c429fbb2b1454e813f088a17b40a68171060217640a381df129213fc0e58f59921647647ac4f8983a605340b88fdd1f120d4c20b852b0406482a913d2272462074c09f8585245e2ff2918c1d3027e2a9c917c14d02e23f747c4814703be0e646fb5165a456026c8ef9207244a45948ef8585227e2cfa8b2d1df14de44fe8fb84450bda05340bf816122ca0c0489f522d8b0a2eea915c09b23be481c91292298bfa125a912c36708520fa4292862d0baa419c0399224a44f31142c28ac6a44b0d9c1f485250a56174c2e680592169486e91185832435488e4eb8a4ca443161c56a5215827624aa903d207242a487e90d8a4ca43b082c7f8cff11e2d486e2c389daa4330ab407052178b0a2a3a90ad207241f160c4ebc58513ad481e8ff920723c6483c909813f242a161c56b8a81233207040e99209158548566288b89233207040e992091879484e5e192118b0e2a4a907d20d0b0e47dc56a520da3ee313a905c13f058e3f8c35e83530d060fa404e8194a40f47fc9008583240e04fc2c28acd14fa2a3c8cc81c103a62b04904c42b09ed481e2c1858523ee2b2a902c7170ce205ba901c585159548068f191ff94d229b65368587166547f62eb8306a0830ab482051fb83a6072c4ae51f9885216d28fbc5ef23ed3eb67d68a70a3ef0bd43044a698b06161453451f58bd2186a8f9c29d0b7147c610591ef85620b0a8f6c60923d708e42db51e98b0a2ab28f3c29d082e16f28f2cc3d0b0e2b0a8b5c55922d5478e09f8f0ba2923c2a8ccc30f233114461a78510a3c3100c20785b4a3bf11340c084aea3bb0ac47d551db9ee2115a8eccdef071e37da8ebc5f70a9946b68d68b40a3ab103c2d851d3a0261dfa5b2cb65061e301a8e8c027114d3fc61588ff0a1fb04fc87e51cf8be617622abc5eb0aad47360e981cb135d472e8c386029ef33de43024dff813600dc0a18dfea03b407450751c987ae10941f451c783a624da8e2c1cb237d440e1b29103023a11828e1c027116d22060138880a383074c8dfc30f223d22d601388b4a2070d940a184608c4f189c19940d98e36440a014c02901b1401680286029f0b04ec7c251bd8b0630c28ddc5e5061e18428dcc22d0aa1036606c83d6a36f0d3c1eb51b5869e0d0c2924f9386223e4a8d9c30f1eb63d7430851b186ce457a8d7c1b50246060a8d6c30f15cd3c2e30187630d6e1c447854e8394ae28ec184831f14060ac478b8deb0ec61adc38d90cb058a04ec74151a19fe218128ccc6b91eb545fe0e98194a1f743ec8bf5193827e04ec49d5181869a00cc2f6848123020adc0b051879c161d8a8bfc43722b9435e09f90d6a25b00dc895c2bf224f11242ec511b8bd242a287cd1b108ad43a6224815d222524a609f813b1251435e0e98f5b11620cca867c4bb10dd431607b8650a1870ccc7ff8600a163160c5db5097826e3e12844c42b1c6913f627e858d0add1e1e3c38f169fdf0ac409f8feea0cf10a41b383b8a07705fc0ed5029835a0382498c13b027e24c2420c027108140760e6897ca03707344c0500b852a16e2800c13f1fc53d6609f84591eb2063a7f1d1b108b1228601388a09fbb04fc7e18f5908b13f0e0e9818e9f1304fc7a8492583aa24927a8c1d309da42c40c74f4f8bd2187a785cf7108a53c1e3b286809e0b068c7f14781881e1e0277fc0f12331028607480a09ddf01a48964ed781e243e2769c1a921853b3614190009a9317546a447c1882e1f0270fc0451c3d34ce1cb8d329d7b06948c34e8b851a449a741c11721ad39fe13f82528ebb03d43ae475981e61d621e3c3f5078d1d5603587548d4306e43504db7837236da73dc0fd0409386e0218e1a9cbb03bc8954e4d8532446a71dc30f1ec938de0df90289c4706cc84b474581ca1d126ffc34308c135d629b862491a343fc4684d73856e0baa32ac6550006004485c4d499ea20c1a68fc5d50aa5338e16185c908a132c60b38554990f03bc3124c739f3201ea153c261054d1896862862491eb10540df861909bd23960f6917e912713540a6414b80ba052a3e0c3950d0d1eee5828bd5027e287a3dac50b006d1e262ee8f890c1d1e062ba91308ee307dc7a746df80960e6428e83588d43103425584de8d13048c7f2464b8a1a0f442bc463d83760ca231cc1ef046118d68058178840b016c05441d9811e045c0d08fa2822714dc8c94049833a1dd2013c027009201bc036811307220e3c65241138c6a0794037806d004e012410281d9191e326c31c8ca107be0f6462d8c9f0086062c1fa833d1c36191c33986df0782126471b8c8d022606640b94639804e46820ecc06f072a0e5c729839700de1a843c48e3f00de0f7c1cb803d01da05a44728d748223192c347820e804f012431c8391072a) (ReplayFast.packedGroup 6 0x3df6150829f01853de620b84b709c9109e2d584270b6937fe2fb8dfe845308a42a94f738706475a7b8c4b70c3d3d462fc8dff8706154a6eac1d50665315e02a824a98ab10dc6ea4c45842614aa61ad20d186930f615885e1059d1e8e01387a2971f17742f085df171d2ff621e91ce979f0af415f8036970347241f34ad78512097a561c2350c1129b67b8849e94b317e411684ff0a9d276e21a85c913b521b64368610949b46ec187886c93b73dcc23049c78dae0cca4ddc26b23dd07ce09a82c6813b3de4163402983e60274014482b89763daa04ec1f3013a10fc257817f085613dc5c081da8fff1d8c35b921f0ffe161c540915112991ffe5c4915113750bf60e6818e813b027424381f2813b07cc21f84af013a17cc17e413d86d6149204ec7ff013a07cc21f84af21120f2c4ed91e514da10fc2578171138e48d4909921f0bba074c30187630eda19fc36e90d1066609b4415813c938f2f3c62b8c5114b22ff42af86050ec619fc7e18135138d276e21f836b22be11841f480570152032c07e85b10b711ffe04e81f3087e12bc84488b5079605fc04d842d01c21ffc2d690b48fff07cc21f84af013a0f64230812f082e05c43ff915f15862b5c4ed8af91ea227ba4edc9db1ea2484a4edca4d13b63df452b4ac3958631123ffc1f3087e0f64230812f013a12bc844809b079e05c48ef8dff18aa10fc1ec8461025e42240b88143004214445618ad30ffe2cfc5738af9238227ba3ffc7ff0b0e2b54549882b027a276a3ffcbc3189e293462487ff17e12b0e6218b2b187a3df45614c55979e315c52c8c4517fa1ffc62a4dff887e118421f84af211222d48ef814313ae4402014c02923c20f5c01a803300460d346ff409d83e6121c04e50c3826a3fee0e59198813b160c04e4fad80ae0be607e80a8813b0be404e922d2405207e0ea881e9f2716145384f7d8bba082c8e542f9813a0be49214ad3856e45a217cc583013a0be2310c1d321850be65698621081e17cc1eb82f90c3d2b4e918922d246e17742c290e315722b040e984bb103f3fec301409d83e6027440f922f23660dac21f846115a604bc257817123be48f47e181d30d0a1cd4276841707d2015c0a14ac78a0a0844293409d903e07cc1b5915f087e118409784af211205c42c2809d139a2a1c5698a91151a3df43b1867f031e07344a0409d8b0a07cc21f84af2112207c1b5915f121611840978171013a2b4c7c982fd158e27644e789d51efa1dac33784811246053c0ea816a9f2717342ed910b1e0f180c101918695a710ac27b8f7b07d12b1e2c28ac70bba180c3b1867f1f86063c0e58948958f2a9c5638ad30fff3f0c7838f7c813b16140f9836b22be10fc230812f095e42240b889c914c244fc2c28a710ffe29ac7d68f7d0ec63e4c33f8a67032610ac04e83e89f2717740e987630ec21dac33f8f190e6243447e191890c2213b40218f92903f160c40f9202a20717dc2ec4a698b86468240fc1f314d2207c9074acd8452142c100481fa1c610fc25781710b06161440f913f159a177409e8ac1085613dc0e0860312961d8c09a867f031d04f60e985dd0c061d8c3b5876d0cfe1cc436e8fc321a2139c2768f5f027a3e4e1f884bf01d63e4a844c365220610a4230805707d1420619784011ec9304e14e90049563074c8ad49d7887e0d3e030805d08c107ce0f9922d069e275c6098587156118868f086208c6318c430049d783e648b42c189d69e933d247fc4f59856e0c1a741c30f2101275e8f4834f83e648b484481f313ae17a47a7911b07ae0be61a6834f05f217624ebc9d714da3d6491081f32112275c53683bb0be6187c785813f1d053d6662791e31499275e4eb81f32459275e84481f31e7e275c7a7911b064646041eb49d794d2160c7ac89d68c430f5c1a1802901361884190832301c210b42dd80fd07d1491638286eea11307cc91692452112487a923c13b08a5491684481f3248748b4907524180c20dca91fc58513a548f62c28ac4a4731614532522f8b0a2a52906c585157943ee09d8f0aa11307cc916922f077607cc536813f15ae48e42fe9089085643ea844c5fd027e0eec84490fba41a161c09f90faa41b2f0c9068c3d171248ee0e99198a473478c91acad50b0e313a87dcabb21f62b0a56bcc510b0e2b5a917c1f3245a48bc0f99239246a48c6215908989ee47841eb9231211148d609f8583077648d291cc583246f161456652358b0a2ae487d8ac0a46704dc4b351d5a00e4752918c023205948be0f98a69245b46d490bd1e107ad451e8a384588dc71b8c377520b82fe0c8c25785cf0c3d07ce89f81f28da71b4c3b0513f8be6224c17ec2fd0c3d438e2c19216a16b188430d85cf21c53d668f1920286030ab42de41f39eb20c0489f809b23be489490583cb079e026c4509101216a22840f94c218b0a30820f9d1010b6a16f48038fd90b620fa42f5836f006e11140f9522b974e489e2c28a88a41744fc04d91df244a125a85ac3d90a4a174c2ea85cd042642d2880c52b0a4e0dbc8805207974647662c38a88a27f0c0480d503b8e7a3f3a80dd01b2076161c609503b8b0a406e55685831561401e80385bc8603481c80d8300a01340242de501b8136477c912913e9447273c2c28a228603406c180903b14ae46ce2c289dca0773c2c09d903b0b0a24da8b2d1ef04d6)))) (q (q (q (ReplayFast.packedGroup 6 0xb482e85ef0b6208c443ccd430a6233c20b9c90d012e32d404c8d0301a2033c062802b005a47dc118887919e23f4434986750f7e058464e82cb022e068469291210916333447481cd02e50dd61b583752215420e04c809b210504c615a813105893f7e2f08fdf23dd4af60f8928a895b00a425652bb89b642a295cc965041626f295bca31027627c295ac5ad0b6d4ace2188300a56349ec2da51918b5216da770c5f905e5391e2cf85b5232216da253ceb51c8e0b2c770434d869a129c1eb45af8b5e1532938d271006d49ee20a927aa55f17cc26e861ea55b0bdc12452a980ca4aa2955c2b305894aa6033806b19394a9e0d08199191d0a8e1519014a32347d48488f56a31312ec8c4435986720f0c8c88358a4c7141c93152a58d5a0a92951c42b07c142fe2ce90be9dbb026414a927c9d633b742998eb0a02f0a0c1114e5b8a6629226c4c5f704520e1401b4d7f8aea097a6bac3fd1ae91006200915a8317062c0c481851b11062e6bf818b1cb537666ec8d649ba337446ac4dd99bde061c6ec4dd19ba2061c6f14e1591fe20d4105885e9c27379c6f08111808a09a40888e1e9b7b34fc24d8d3a8547405c1514c7f98fe384c1cb8e1498ef36f40b38c769af302440478d78a543148c947469f83d6098434f529f820616f294ec1631abd290e521893503aa284294dc10103c52efe29891950d361c9c2b14a49a1920de450bc011130b005c3bb493b92762efc4c281cd142d24ee49d8a49039626da49dc1d503a624ea2cac5850b294916297837f248a16522cdc3ff0b350b4e033806905a54a663318d8a95272a2c549929787a612ca7e5c0ef1f9601f294ac51b1fe14a4e2d2854ca5230fb420f528f80c20852217c42f0b69142609b8458870b14241c285528f2f1c5c38886dd0e5a1e5a902d20508b14a36283854ea517018492b4fc78bca3f1a8e8c5370a623baa643c277190d39662f28e591ec93ee60d6809702123ee205dc0f7083d006606080bb016e0062812c06520493dc607b82a5083e1c3c3594e8781320a440704e3987ea0cf41bb4db7824636da48ec1a902b123be280857a914f167c2db489d8b3e15ea123c29d048d21361848f70907303bc03e481f8c8201ea3cec8a705e5018e03185ed0bf617dc2f991c3121212144264063804a006c2fe80630f3a22042fd848505ee05241de479786661e0e8f384ec80c7018c3d781d51071018e3cb85db0f5e180c3b686dd06661dac39884ed01ee018c197827903560fc43b1867f0f06009c3284783a1a61e0a3e5c0f706651e5e2fd8797004e031c06a81e30bfa009400d82f71c7205243e58485038d1f2e2358e868f2f1f2c3ce8f81061e17ec3cb47cb8be6176c3d7889d103e1f2a45ec3bb0af1229e1848f8090f704fc7ad485d85624392426c85d10f61ebc48e88c701aa031c039807100de009400d87c5029204ec3fc81dd1eb6073435a8dbf1bde378c78c8537059644a23d7c7af090a47423d7c8bd109a229c47790fb0f5d4a260b2816319a94a1e038806f0baa173417748a7804e1234453523589fe01cc0389234a50b0a5489bd13704bd4a0e0b192829c3f03a470f517180d245c232cc0930cb13ec60338fb0a17b067485e4f9b811e3e6a765c0671d953dd67ba8376a507066c6c550b98d2e190403c8007043d3bfe0b38eff072a3cc43a88015000a42e289cc08f1c79271e1369139138d0e9e0b383a680a301440445281a39e1b2293fc4d309ed49f60848fe8a1c3438430050e5826a3eaa2d5c5ab21c949ee14791248997132c27b5009a01216d293cc4bb1ec949de04a809b07cd49d604b809b096549ce48590ab07c10bb6176823505e549c69269126a4df0dbc622526d8cee198c8c243638a060d8c292514181ca4502935c3a702ca38fa1b8c3711889438e17482330a4e17542e682ec8a8f151c2ec4457886e115a727c5f90aa5371602f8148998f17ec8714b1d962204e458e44c98992053263ecdc5198e393c63e5269967a1574586526782722a2a932c36308821182931c59d0af5493e92785b8a4af026c92b5261a49a497e2229166a4bb4164258525b80c2149292cc1b50246058292bc343006d3d1e2ee8f468da3165c39486d08d731ae41615255853616c2886c5e52219494e855918f0b713f1e8f78fc72219449e2fd9126a4a304e455b524d85724932927c0cb019a16c2926c2bb006d3c762ee8f1c8843177421051a780d2469a2e0c5c108a1492e5a8858d169d49262fd844905761762921c4b70f11343647a84df037a343232ac06b0ca948f60af9112a46f1b143bd411f823e04842ec52358bd6154a918cf5d0c1d48be0f68f0487930f9471a83c91e5948b62fb854ea443032c0648328848f080c123521f851a0ca2909c31f2141483e187832ca41b13348b651d3861e474c8dd5203864216b430e51e98abe2bb23dac5f70bb214243da505586ca4152114c50b045147961af8460a3c30ac42f28740a3af16145e14c4f9596161462751cf8b4a45b42db90910b6947262c3858315a9346613a8d189577161c2c18abaa367030c34684c0a3430ac409d82c498a348dc6284f619ec204e28c3ce3b1eba47ba8c0c355027119c6338873491633d8c45882c4a09701cc825514b8562452a78ecf1d0c05036606c849ca1c7111c2ec50b594c21614584508983aa139a7e1c4b70901) (ReplayFast.packedGroup 6 0x3142468088831309846ae4177900e20643c888032296204a0b9cd570a3a358a0a7d1f7003200ac00e885f229e050c44d87c9019e0254479929b03aa1ff409a8d55138e20d2075c099012e0c7c7ac4019803a00b410a8019019e031404a809723ee1ff470a8ca918c2453c0c381e1197d006600c817301d6010c29988f902ee053c04d80990af905de06880d3019e026404b81768087034406980cf0132025c02181778b6202842ea8329060d010e068802d0462026c6798099008633ec297857d120d03ae068802d0462026c04c80eb02ee33cc0218cfb0a5e426c48341778a662434299809b005e007404c848d090e22cc1b9838f1a0234c469c827d07ea0cf42b6924481d703ac29988f90a66361c0a7c583120d03ae068802d046203ac486802f003a123424388b306e60e3c67740eb81a200b411880cf005603ac0b08c9081d7034401682310c1603ac67b86190132339c04b8cab19da09fc0d08117013633cc1fa809518c601ac06780c50116053c0bb838b1c723f347e780e703b633020bbc02f003a05dc2ad838f11fe208c6774177917221ac24387a51086452c451414f813633cc19e83f5012e32ac0bc867b0e060f02075c0971956068404d8cf3067a0fd424d84c70e461bec1e040a1813602642bf404399ce15b467d401981a2033c00c8043014217e419440a1831203ac050814f02ee174c24041778aa6010c00c80d1019e05da0c4c01900860344067809b012e12cc2e785d30aa605de116832881430284075809b012e415a075c01902e6034c067802f003a137c0758483091213bc1b98d3311710286021809b0132025c0508cad1a0a324c684849b031102860508043019e00ac0bb816101360b6c68e4189819e00ac0b0809b012e17e416d82e31c9e174c25a860911a905de0b9852d02ee010c2968173019e00ac04b81d90dde3e540c4816083b30cf41fa852d06fd062616482e311ca32ac24d8cf682ef0cf41fa8824814314b40b9809b012a00bc00e8097191a316c6518c9f09360fec0d2833d07821bf437f8fcd0cf20de48c6838b071e31d464d845f06e5010e00c817300d6026c04a808b0132025c0ec80a10cb216bc0c48e310086323462d8c931946327c24d83fb067a0f0413f849b0e021bfc38186a50cf2196c75e8177013e004c73f418981d6026c04c809723fa12ca075c0d3019e122c26f4043814221dc32c85af0a5a02540158099012e03ac6388cbb1a1209fc02186e91fae19d46e5909519c2062480c8c888087026c6a3833d07ea025c65d809518e201ac06780c5005e00741bc838b071e34d41b9849108be322402181e30ad2334a075c1a70a5a026c017801d01320fec0758d0504fe0bac1bf837d066e0e2c6988823890e0dca175c09b0132341404a8c6d07f601ac04586e91f9a3f5c7e78dcb01d2337c11f8d1081d714b404a80970eaa1ba433a82eb01d6317408b8ebc85d7026404b8cad022e3312075c52d0eaa3f341fd81a700d6022c04b827f05d63f3c07480eb195e32e411c85b30aa116be296809b012e349c65985af19320bac6954659819e00ac0b045af81360254017801d0b5e1254248837309de0f8a2d7c09b01a6033c04b905885d7045c64740a18bd60bd405041d98132025c7ac82f7003224840ec85f90141076643e889b038b0c3c68b401980321b22050c22d0aa6175417540198b5e00648cd89170136026467f8d1d0b4a15b4691401982e6208c050860b0a5a01ac06780c50056026404b81d900320bd40e282350472058466c861903b6336c6568cfd1a164a9c13d865899b707ac6548ce5254e0a0432c4cd98026025c66281eb1952323c6704cc58132025c6568d09191f1d54637d03f1d7907660e28239008b033c04a804518ce397407b8fc518dd011607480eb01ce344c7e28cc48033028419e83f500d6033c04a802b0132025c00c8cad18ca323c8b686190aa2342c11a8cd9047201140b08cfd192609ec0ec4c8f8a5a0b2416c82db0aa2324c30c81171da6342200cc0a1067a0fd42968019038b16942a8401980d6033c04a802b012e0b6411a823902c207146578c6719b632540228117003207620e2c095038a098c1308c60838b033c0158161018a1e4440688071a3207140a881db191d028606780c50136025404c8c6d1a0a34fc6c6823519be08e402281eb04ca34443c8880d0142072c0ed8cce9b1b026404d8d05012e32dc296808b19e6154413e81ed0c32422c6a34d3f8136025463680cf01d636347e28d44904716bc82e45ef8b06245a2d7c5f10a0e16ba0b9c1730bde208c2f885a50132340c04d8d3b1a8615342b68507122d208e8a78dbc8bdf17ac30480991a06208c11c82350bde343c66e82610f21208e29680991a0600740168cf11fa21a4c7eb8823042a3372411c0991a0602547ea8c6a8bdf033c01582f502c2327404c8d03018a08e411a8d0f19ba0984411851d1a5e122c7c58ec682e7034406780c5005600b40b992bf0bde49dc17a81610462327467885311a8634fc7c58ccd1f37453c0f14f8b805600740b18f8b190534fe04c8d0303da09f4067802b02c2327404b8cb5013634ec0628ecd0f42453c69281e30f6638dc6668d3f03ae0fdc7cd52bfa29e36f46c3905d922e160c47f4dbd81a6033c04d809720b2025c65a809b1b7a235422284b48bdf466c30480d301a2)) (q (ReplayFast.packedGroup 6 0x137c47a81bd0372349464e87571969017e1cf8687090e07642da85a1200e16f400c91251d260b341da8eab05f203b402f805b1c3a36e40b490031c350be61b9834305f20f921dac06106e600d494742cd8b7a435411f8ee884cf08cc86a91f70462008401a837283b3122c0e285ed026612dc3d7807300de009c45d84bb0902111445241c59b0e167c72391f50b6a12dc277813282ef10f48814019838a00642fe914f03b2214c0ee8497085205da0ecc1c5003202642ac885724c63d520e2c01901360b340e281dd20aa1ee42af87a4838b453c0e28135003a00ac0a181d91ba602541da83bf039a37a46aa826707821624327874502de31e43358243048a1adc9558e128783374c04a8d5504ce006404b85590a361d0c6f082351ba10efe00c809911da420c93188e30ab223a21dac135077d071616681dd01321fbc0e292630b061fda166c019108e0b340ec801d0056052442380190bfa0f048a78497012e02541da8dd3013610a41f1840107560fb414f8e39067a1ba437d856b0785100604a80971be637740c38d68878300642fe838b229e125a1dfc3b50ad6374a1dac09b012a025c8308dda859b3c2c3f241dd86d649da0ecc0cf018a3e6a0e2c0190fe615643f74045880238ea00cc019008a071446a809b012e119423484b4838b01143fe80450f92453c47981cd019e03140ee8019038a1f24015801d012e217c0a181351b9d07163e488f3039a033c06281dd038a00ac00e849b10be050c09a84691be9071604d80950056007404b8e5f028641820bbc09b012a0d9c1f140a18ba60282069c0d3019e026c04b925c808b0064017802b003a00b4022848d1e5d011624391f7003a00ac0a28045018a022400c852d229e026c04a802d012e07642328469096a211c0e285b70a92092c0bb82150a26158439f8fa51fa237f41318d5883b300742f58045005e182411f88c506e649da0e2c0cf018a078404c8dd31bca1e2c3ee81d50fd501161c18018807709941318dfa8033006401d8835008a006401d91571069011600c8045007700ec8fb81d9019e00ac0b080c5012a007404b814303b607143c5829f072e1e9424a84930f66211c0e98dce838b01d40e2816502d238b20ecc0cf005647dc0b0803b00ea1e8441e80cf018a00ac00e80970286076c3ee8135038b31dc6e7414f872e1a1a01dc0cf018a076c01d8487108d03961878d7c8077007401581430136025404b814f053e41841cb803b091a1e9201dc39700761234441403b81a2025401681cb1aaa37a4072803b05ea431c29685330462378a0a7c01d0056050c3ea91f70f16033c0158099012e05843ec814f05620b1435a86bd0d821c540e28309060e175c93a84870fd245343f241c580ea026c0e281d901da059c1668dc91b8e321413e83f50c49076604d80951bde35548a08df0838b179c16782d10a6639520a7c0991ba637946e181670f15010e2998d428033006402191f703b101168418585122d010e00c8043008a053c12088c4829f053c46282330bdd053e46286c9047e16bc43e889b038a2482022c0190086026404b804507820c1c2e885d51f11011600c80c501a2010c022802d0462033c04a802b003a025c194814f047e050c0ed83b5112a1fcc3df8863039631e21dac0950132025c38083bf0a66340c66e83b519050efe04a8099012e339c66b8c7b076b099443187ce829f0064021804501a200b4118919b121a33ac2998d1a808b090412285270baa420c06880cf0132025c18383292336053a021c0190086173c022830901a2033c19483b501a200b41188095013221f442f8835121a179c15892ad0406090c8f786b50d820b3c2998d4d1b590a7e4738dd8808b00642e785f101a200b41189083019e026c045802b0132025c0b080450cb220a4351829f1a1e344467e8caf19d232541fa827d03da06843bb429fa552006484185130136022c04c8097053e098c1df8cad1a0a324c2b081a107ea40ea351c09b012a022c04c809718ca31b46358c5d18ce318c62d81ed07ea06848cb4659812a1a8c32c870198d614cc63146a39a1e14cc6744659a552026c0458099012e0efc2998ce719e632ac648826304ea0fd466443bfa552026c04c80971a76340c65a8cf1193a09f40f682630342045c41782531a321a8c1df867902f117c6068802d0b9e08c40218309012a0264433883d112a0ac42f3824b101a080c16186b50d820b3c2998d0318d6098c68745ef81a2033c8ce85f10651173e00c84ff0086034406783290be24a4a021c0430783076400c404380320f042e785af112a010c7a78f570b7a420c04a80971a9220f43ee8e230a4e1494431820306a63f8c24388888b9f00641e085cf1e9e16f489e908309de388c2f785850cb2074c40e465981360264667856b198517be04a809710c623b40e9885b105e271c62f45cf8032420c06980d10b5e16c42db404381a2006484180d30b6200b411888790a66010a2d7c4ff0bd6154c56188c48ad3092c462823087830f040ec43b5a336031400e83b48783026404b83070ba2175430482430a4d0ed61218089076a14aa0ecd083029f456448b401981a200740168019029e07641e082310ad207641e0890d01a200b41188241048a385475485331d3d0f060ec83c111fd15a610a92ac8783026493185ee85d7174468f41d9803a) (ReplayFast.packedGroup 6 0x14c405f84ab1ad60c146ad8fd10d361c3c3948423097e16622f7c003001e3e5a1f6c09307da1baa2cac5951ac2068c0d38d531b6e35422cac40d015e02f430c92550ace15d420f8fa91ab502ee13d80f701760a9429783ef0bde1d342ca45ef84f603dc05d82a50a5e0e4c39e85e78b0e158a05dc39307de02ec35945899aba09ec07b83951aea35642c485cf846a357a2c4cd5d072a0fbc07b8d57007e01f432280bb8e1e02ea28bc5171aaa418c2b5c1231aa606942abc46d1ad5145e0cc92591aa5139629b833707fa0dfa24fc0e10b56195c854447988de11942ec447588ea11e47c3449d9e2e2e2a23fc05f1345118e23f85d88803100423189d102762722231c135026e298a200c945124604fc49e43e382ce055a1d3c2850dd50be60db812c84cf0a0487341d98bd604e62ce928c81cb3e7c765801506ed036649a8a2d027627b202fd193246627ca027c48700be105c25b81c509de388c20091f708da11a417c80e5009e036413381d913362e8c0ea813884cf26645d08b1116ce0c3c71d82b11cb21de43bf86b70dba3fd419741d983b225dc5d282670ab62e42133cb470bca099c2758e951cf21cac29b882684cf073450441d9827207540e9892c827313ac39587351e321b7471d833316d60a742f191170b6d03665ed8b711756307460b89a3182207542ad84eb1c7e39e439a82cb2025013e072840100be13bc23482f908da47dc71183e3082e12dc0e2804f01b103962f6846303b2420c86a8501213a084c56385d9225a0bfc1a1857e81b30364072813909ca1cbc37a919315fa259c5868b3d03aa0d542ad926a827326dc09d8b2e81cb0394379872d09ca26dc6208bed0ab60d546fb83a71b99039635b871108a611642e48355058a2c3206ccc3f137e2e2c59b8e8d09c9013e20085ed00be13bc243860908d20be423191f71c460f8c20b84b703b2071413383b3020a0914027909d24ee16dc8b083e71e4e162c1dd86a1093e03648ba80e516ea308c4d381d523a5039621b8f69093903660728437093a036438e871f0e261df409c91bb06aa2d62072c51713ce039456f45178b0e29e44e98947027e3fea24fc567093e173c28b8a9304162bc228bc437093a1c74389813906aa145c5a291e115d90be62ce85070aad099e2f6805f09de18248fb8407082e12dc0ec81c50ad60a74085823f0556124c86a84d704ce0be42c484e50e5a1c442d085cf969a2ebc57a914b12f916862c3835524cd16265468587176d0be643782f9076a24fc2c3896e8ad7017c277846923ee10041f18417096e16dc125858b1c6e080c24f856b09ca1cb439586b71e3246ec30785c30bc60b0c572456b8ad627a44ae8b0315c204dc1878c7e8ad724c416391492461127e24f897b15e628345ca81371fc60d4c1aa909d176d127e272872d0e561adc78c860f0b86178c1618af68927137c06980e0880317b430491eb0b4616742318f8723ee08c21f1c487028d0146082805085f32df42c38a7a84cf0be413383b507832e5c1dfc587150d099e5f68b9510de2d6202fc48b00be12dc24382670b7a07141df8bed132a0a741da8b9e877f16d42ce858b077e0f044c58be917ba178c21b860f0ef21c44229813714390f062da859d0b1616f41e0898f1312178c21b860f0ef21df4388871b0e62114c24f84e7030a24aa1e0c29d0782183c2f183b517310f063be87311efe139c0ea8a06877f2f5c5e989870bc6183c3be87310925099e1338f4a876b075431384e685f326544ba886f12d5099e2da85a1200e16f40ec83b504ce06e490c4267891616d480385bd06a6017c2ce858b096e071417c85ed1fce23d40de848704ce0efc1f184010c1e1df41e0873117a6124e27381d517210f8e1f1840197da2f6c5f281390e221cb427381d5173d0f8e2f185e523462d721e0c77d0e621de4388813917ba139c0ea8b92877f263c4c389951312178c30787f10271045e2c38a7480bf16f408b805f02060154044405f8b6a401c2de859d08d2017c08b83bf07820e5c1c983e3037e06e46948cb9090e099c67a853305060b2c8c286670cd23e5437888e5044a341c00b857506fe0fd46a243e38b6a16f408b83b50b42401c0ec9218877f11b4234805f077e0e5c1c98ca0877f11b4234805f077e0e5465243c183b216d42de846900be045c1da83bf072a0f0469682ad1e4d0f06234805f077e0e5469081d90b6a168480385bd08d2017c08b83b5224a0efc1ca8cd501ea0fbc15682391e5233e40dc875719790efe0ec85b50b42401c2de8117076a44946a58e9901da3bc41808f291e4e06f40dc8efb1ca639c40b383bf047e3abc01f8fd2877f16f416582391d85045e234805f022e34cc1668f030722352a166c395071a34da08bc5bd08d2017c12281171de20e347734117871e0e4c772405f80be07642da85a1200e16f408b8d410d0e0ed41669218876b0074017908310450b3602f8f09022e350407885bd032e06f40df81b31ca23bdc74a81671dd608e4760411780be16f41228eea80bf16f402f81030112091402a8ee307323ba202fc1d90b6a168480385bd003244942ce81c500be34f466683991a5e0ed424580f509be23d40de81b9090e349464e8cb504ce045c67882cd05960fb48c28d3b0cc20f7433a8c6b030e424a1dac5bd03b20be40dc82ad1e510be61e99056859b))) (q (q (ReplayFast.packedGroup 6 0x1aa440e4843872e20be2388d648e0b1c140d88d55105e059c39fc62f18b11c163178c590e0a023c6a981ad1aaa059c414470598b2358414381970e7e059c6af8d55047208d40d98d5d1ada355c6b580ef007e0ffc3069183204a1c141cb839d073e16646b28d631ad214b41d4473f98b2358414388291aaa06b40d98d531ad60ffc421803f1aae08cc39f80ef1ab9210e0d98d6b07fe0a1c03381971f1e03bc41ec8231ab920be31781bf1ad60ffc0db8d5318b203b4058913885e30bc46a942a398b23584195827901da173c6ab803f054609846ad81f71e423c4412f8d650a5a15d48638d66905331640768d61104635743ac86ad0b9e18fc413d0151aad208e11c8d5e903b08e43d9d00d1ab91cfe04781970e7e4042140c1b1037606dc6aa8d511aa603b40b391388163037406480d518b202c4140828704f6356c6b08d5d22c606ec0db8d551aa243640b382331aae1a1e01f8ed88acb019414285310eee1ccc0038e26884701cc00c80e121b609cc14b828d1ab635646ae809103da207410f80ef232e1a6c2b28729073e42146b4856d0d0e359a0fdc28507d61044202840b0b3235ac6b48d67073e03c41f684bf084507e61408d6f04ea35740fd81f88f230e5c06080b104e60cf43c8852d0c72355c01f8f748f2302c4863873f807e1fa22b1c279050e35746b7810b081240da19bcd63066e158a11dc23b0e3e3572376c1890c5f08f46af41899ada04046ac873f1e4a18bc6b283b110463cd48918d5b004600e46ab817303da0622317c7b31ad63c946b1873f1ab235b400c810100da14cc1c7833707f60de43778fcd1f2a1c2c7e88d5b052a18bc6a881af20a249f42078d691ace1cac6ae80f7252118be6ac8d6d0a663c946b1838f066e1ecc6b583fb06f21bbc7ca8fd11ab61bb4798873f0c5e0b2c6af8d61048609140d88d570f223572317c221002624720c4d18f0a5a3f44349862f1abe083c12281888e7f3c946b78d631ada3564298873f1aae05cc413919507160e6434d8d690e4e13d42b085fd1e011cfe6b6810100a6448c79583b11ad21cfc6b248279aae05cc5df482587160e741c483411ac5208e209810100da02648b182951ac203848288283035a35446a982cb230a199c7ca8e0f0fc91e4614a8099020201b476e8d690f22038240ec0190a6614c46b2906b1add20666b783f301ee14b413984711aa2019c0d382251ab20a446ad91350e0a166430687a4844b069c03382cb0cb23f3c7da86950026089232cc00d001e3b12152c0f704e60a5c1498d591ab619646ab8fd11e760a92409cd6f101b0ff41ff8d650f4b11a46b5419d83360674307cd5105c635820fdc0910a92359403580e3019a032406580c503f6316408281010fb235a46aa8d5d07de09d41308fc1033e1e946b541fb8a9235946b680e3007e0e5c03e863b0c8607ec3588d5d08eb09d415241fb821635a40fd83ef07e635942a48d6e83f7042c6b4803f0a5a07ec76b8d6483f7041c6aa80e300ca02442a48d6f05021d7c3998d51033e183a0fcc10318b200fc0838d55021635a407180cb0336059c4068d5903f211d411882c900f23e641f141f981c6040c62c810b1ad2041c6aa880d1ab2059c0cd803f019607ec6b281f904620b2403c863b0cbe055a0fdc1071aaa040c62c810b1ad2038c77f41f981c6040c62c810b1ad2041c6aa880d1ab207e40fd847888eb0fbc1f88d6508ea35aa406c09102ce066c13e90a50ebe155416483f107e635846b58e371add201e0b3880382c23542129c27504c2094a3fbc1a9034a067c6a88d53216e35523f9c297006204a43f985d9224e17dc11847f380620a5c2a0870d04611fc6373870d1e423c446b2852d06fa0e5c6b647ef87e23c8a3f5c3ad1ad11fa66af82351aad1f963278d568fbb004c10f47d980da040c07047d5812209fc7e747cf84ee09f46ae903d1ab51f267f08fb68f7f01c480a80791aae00e40f78041006e3f846b147b99abe0b746a847b38202417a3d2c19b08da35423d0c3931ad91e460f4827707de03dc20a840f1ad6359c04987911aaa067c3be91968f23024c1f7806b0e3a1e443778fcd1f2a3f3c10e81a9034a0b246a890b71aa51e4619e83790efb14cc6b6474d820203ec62c871d007e1d16078807c8e8709e46b0473f9e4a358c19b8d6f0176357412085628e7b3574395c2451abd1c8e07b84228e3f02ec6b6471d872a0e3462c8f251ac50a9613082a48dc70b746af45638a5e358c0b9838f12221b8c2b1434d881a0d32389c1ad1aa91c3616c8d5e8e03024481146598be21962089c017022517c607b8285072a35d22f3c3d91ac5159605785311fa21a6c39485650ace15b46b385f11e7d1596184853104ee42142c983ff0c1635ac0df85e703da356c149856504460b2419445e78a6209dc79e821f0d361c9c2f345658d361c9c7c085648de714c42f786b38122023c351cd5b0caf0c146a945ef84ee1ddc0f682fb85f6356a1d3c5310bde0e9a2f8c1970be2105c34380fb1aaa06640cf86568d0f102c039853121b6356c0f68fd11e7a3e94130863b1aae0f646b190c10cb33164327c2431abd17c605f8d690176359432786590be2358232cc1ab0346195e6b584ab1aa5193e1a4840b07ae159c20f90850e0a1c322f8cd690176359413b85f11aa606840d286279aa2183e23d8d6a8be3) (ReplayFast.packedGroup 6 0xdda058cf9511c901fe0d78c5901620e2c03f8d690192022402a8d63073235b20d7c0b100fe35a40b9c39f1ad902c603f8d6902e60fc46b580b1031311a46b24173835e31640588d65076201fc6b481891aaa0b746b081bf1ad6138c07a8173036a0a046ac81970192448c0448d5700aa07a46b18777050a35bc6b682f105510b7603f8d6901ea05cc0588d6511460a046ac807f1ad203d40da8197050641320dac07f1ad203d41408d59011e02dc6a981b5036e35441128d60835f06246aa807f1ad203d41408d59035e023c001800d1aa606d40db8d511ac2059c63990b2835f06246aa807f1ad203d40b982811ab2065c43586eb1ad60a0c6b0888301021914387875c831301fc6b480f502e60a046ac8197031206b40d88c591aa6358404782830dd503d607880f505b905ce29680b11aca05cc62c83b1035d0bc60588d6506920a046ac828304fa35846ad81b7037e1e02154c07f1ad20a046ac8069032e036c6b38339083a1c2c38487070dca1bec39986df078609f46ab85671ab607c412f41af8162359406e80c90712008c04441738a5a02c46b2819701ba0aa40d7838912160d046b38d63012605ca154c2811ab20a0c10d8d61110621e417841af8a5a02c46b282811ab2065c06e80db075635b46b183a7008235bc81280910126023c6ad8d671aa615d40db92af0b6105ce0209024816301fc6b480b11aa206bc6aa80f5036a354c04781970502356403481bb1ac20a0c0de8d6b02e631641ca87ee82e70a046ac806900fe35a40588d51035e355407a83ef036a354c0478197037635841418fcf1f9a03240b9808900aa358c1c6908e82e701fc6b480b11aa206d46a9808f032e0a046ac8069035e355407a81bb1ac20a0c0de8d6b07161fba058c07f1ad202c46aa80f507de0a046ac8069032e0aa46b081b71aa6023c1d781731f9e3f343d0837c82e70a046ac82771aba01fc6b480b11aaa0fbc07a8eff02e50ebe140877d1ab10aa603f8d69016235541f780f505023564141877d044902c603f8d6907de0a046ac8189035a06c462c8d531ac203c43ab407f8162357403f81738e563162058c07f18b20edc03f8c590dda355407982811ab209dc6b68069032e03243278d57016207a41d9808902e614ac01188ad131a0aa435686a90d2a1ccc10f88630a5a0ebc6b242a99aaa03cc1408d5904ee0aa40e58a1e816301fc62c83b31ada05cc1408d591aae07a414e824900fe31643768d5504ee35b40648d63071e35940448023075e14b410f869b0d2a1c9c35685610eb217f46b0831d05ed01fe6b682811ab215940768d55035e06b40d88d511aa6358416580b10e263b343338f31000e3e54320807f0a5a405a058c56501de357405885b31add159642b82811ab2065c2b28d650a660e5c52482831ac2220c42988799f3202022b2c2811ab221ac6b58857032e21e46b380930aca220c6b08eef0d2a2254451c4711aa1225614182cb043a004c7da4883836206ec6aa81671aa1159643c8d6701260a046ac886b1ad6215c0cb80d5019e15946b78883201e01e46b1803906820ea42fb84650a7e2f3c2ec48838502356403481970c76220c8974879875a21e2441c2770b6635721d3c285074d21e61a482811ab221ac06e890b1e6e14b41ec8d6300820e7403e863b1f4a3f446ad88791e7e05fc89848798a0e15d42a74857816621ac6b583f71ace215c1ce85e690af20346b780b310d635ac1fd8d6510ae18ec1fb8d6700fa01042f3486b850235640cb81bd037e06cc6a8886b1ac1218e06082811ab214cc1fd82231ad606f40df8d510596358242bcfa50ce6197c06082811ab2215c2968fd1043e088c6ad801310c635441658d6103621d446aa4863832e03740da81bd1aa635ac1fb8d67069215d484c83d690af197c05982811ab2065c4318d6110ae35ac0de81b31aa221ae6588d5490c706c40dd81b71aaa354486c875090af0fdc4338d668503065c14088571aaa1bb40d681b3036231646a98d6b1ac202c40478d6f1abe08e411a8d6d1aba355c0778279007e16646b48863204a0fec1fb8d651ace1524433c3ad1215218e1ce83971ac635942a483a88b330e7c2cc48578e7e0a040cb816701da35446af81bb036a06f411a82391ac2354c6b58d6d1aae357413c808f007e11c46b2839707f64092421c5e71acd0a0641e8281105303cc07782dd9aaa1bb462c42819086065c06d8d5f047a08d462c8d5700ca0b7414086431ad61ac442b8d6104f244bc6b388291aa206bc6aa832b054e1c146ad8d6f03ee35fa414cd5f047a215c1408d6b1086197c4148d55035a436464048579086197c429c197037606dc6a890d902a9210e31d82dd0e7d1c1613d82a885bb35b441e82dd01b603bc0409015072e355c6b286390a9235bc23887051aa10b762e782dc80ff01e403f80f1073a0e5c6b48d630752359216ecd5705ba20f2389c1af035a35447d38d5285bb18bc62c803f059203bc03c863b0cbe0bc46af82dd1aa23f4c41487131aa50bc60d881bb036e35541788d50903b1c346b0459987e24092140c1bf036620a46aa40b1901a35b40588d59050a14c41408d5102ce35540d981b11ad6358430682cb04461a6c394859885030a140cb81af1aaa03b442183a68163019403a81970e0a02c41408d511ac206d40d78d531aaa023c07687331abe)) (q (ReplayFast.packedGroup 6 0x35b2111c2cb0439044e08982231ade0a5414d81230d55088e08982231aba048c14682890d55088e41782231ab209fc62c80650246354c08982971ac220a42b580cb011e09f403f83fd1fee1ac4172832b03b63552172c8290e0909fe08982231ab20a5c1488d5b1ac21bb46aa832b10521a7c11b8d56844720a42368d6b07fe15ac03481231aa6023c13e86fa83470e9c6b6419980fe049e2118d6c822720bc0938d6f0056009403f811301c2038c13f8d590246354c047827d0a6e0ff40d18d550332432437541a381c61bb407d81758e3a35d462c40c381861a34263412780fe05d46b0827f1ab2049c092827d05ca088c2b381a30bb215cc1948faf1ab5068e172807f02ea068c6b0422385ca00ac012807f0226038407181751ac209fc6ac8127024a048c13e803324aa14b48578d651ada0de46b386af085a38dc6b482c907de0e4c20f902f04450de6015802500fe044c07080e304fe35640918d5304fa043c1fa855700d2023c0d2837885cb00ac012807f0226038407181751ac209fc6ac80690246354c0478127024a09f408780330c2e18642ec8d6b034a0b946b383f706f3030c33c8ebc85cb15c435741a385ca0ca2089c11304fe048c093807f01ea0f1c6b48407080612d40d18c5901da07267e28d548347354c07a8d690806359c2038d6b093610146b785510dda35546ac80f51ad210146b28537147207244d4411382ea35840898d5f05b6145a089c3eb04fe356403481231aa6023c13e801f01863fdc7e786791f2a3f340d18d6f08fa102c2018d651ad214dc08983eb019a0de43a4846288fb048c6a9808f04fa0fac13f8d5900d2030c33c81a31ade3f3c7e680cd021e007c6b38ebd1ad610442038d651ad214dc19e902b06f2118e62c838b0111068e087846282eb048c6a9810f02ea130c33c81a308c71054207867a834700cc0ba8547078e048c6a9808f04fa068c13f8d5900d20494093802b004a01fc07084631fee1a94018847d04be356c0f68e7f0b0a3c1223ec0690ace11f42ec85730ac5151e0ba83c70246354c13f8d5900660494093802b004a01fc0708463098619e40878d6b0a8e354c2cd86af895e0f5a2cdc0690ace15d42b1d22f1ab5118e2cd8d6b07f60fdc6b28d670ac6118a2cdc47b1aca0fbc2168d68898705d41e381231aa6068c13f8d5900d2023c093812504fa00cc06184c31ad6166c1f7847b1ac9166e0198125024e05d40918d530346023c13e827f1ab201a41e380c30056009403f83eb01c2130c6b586af1ad203ec82487b31aa9130e1f883fb1aca42bc3f5918e878f0094015807f01c603d407084091ad105d60918d53034609fc6ac827d021e0094015803100fe35bc37080e301ea03846b48405080e100c6b28d6b1ace14dc306849b02ea1d3c37f859b078e159c12f8d5a82eb03d46b484071ad6100c6b3849b016619e43468175098613840e88f391aa91b866b781231aa6068c13f8d5900d2023c13e86e10df73f3c7e684711aca14dc375c98506fd1ba62988d6c8dc3049409183ff07fa35ac7a18d6484ff1b8c13f462987fa08ec62c83950c521b7e2978d6c84ff049c0928031046209fc6b286898a86152c2ec427f824e049401882310a8235bc29681231aa609f4344862f18b209fc1fe810f01ea35a420184071ace35ac6b6833d072e31bc1bc427f8c5e09fc62c4689824e049401882310a8235bc012802b00fe03843448c59047604146b446898056009403f80e101c6049c09280310462048c6a9827d04ff15046b783fd0a5a023c6b683970a2e18a213ec27304fe1a246b7803104fa1b7c2ce82308dbf09f44118d5d04f22072344c68904f909fe13e827f1ade1a2613d883c8cf735ac2a3cebd1acd0b8e171815884ff09f4139810f0062151c2048413082a103c6b48d651ad6359c33d823105921e8413f8d51123a0b8e7998e3884ff00c413e82730cf608c409382e705c63584942827e8cf7151c2098d65081e359c19e84151ad610246b4827d0182043c019801f004a00ac2968d6d07260de43748675179e3af42a0812b1aa5151e0158273004a01fc070827d0066007c0188bcf0892150411885b1055a0c7c3a18d5c8a8315042a343c58ee20c1a13ec2730062356413e8d5b04be356413e8d5b0506358418280330056009400f8bcf050a35bc0188573078a35ac224912d08fa04b21e2cd5904fa356c1428d6f0aea359c2b382831ac20c146a980c1021e126c75e867b0e060f122b2c2851ade01fc20487ce8ac3186c2e6857888e712dc3448fe51aa6043c092844908e211cc6b285d9072a15846b38c6f1c7115867f280330d1215846ae85631ade0a1411c8d588ac7103c2b891308ac309ec13a8d6f0f02356a260c1ab0a2e0b6c6b041fb8a620a1410f869b0e1e1ca40fd43178c1635540cd82c901c603146ae807f00ea059c0868d5f05b235842b1832b062e1b3431f8235104d09fe13f8d5a883b069c03380f50c760034399828304f220f46ac43af8a5a15243a48d64867300fc178c2331aad0b763ae8d6a855309dc3768d5501e6104c0cd806907620b742968389121611a419a83411ace35ac6b1912f0dc20aa216ec27701e6066c0f4821f0d2e3e5434684691ad60fc48c184e30e02024c6ad8d670aea3cfc24c84c085531b7c6b64281851e3fa20dacd5b035f024482740c99d96) (ReplayFast.packedGroup 6 0x5e00f8d530226354413e810f004a00ac03f827f1ad602bc0588d6f083e105407080171ad203ec82981051aaa357462c81671b65005e057827f1ad60de411d8d5902aa35940898d5104fa005c6aa819b0969005e05780b11ade107c13f8d6b06f208ec6ac81551aca044c6a8806704fa009401586ed24f61c7462c8d5d206a005c37786f11f2a191424d81510101005e0aa8d650476356438e802b004a02c46b7827f1ad649ec6ae86ed18b2321c29681131aa209f403380af06f2107c81a8e3906ee359c00b8594816302bc13f8d6b004a007c6a980b11aba414c6b481551aca08ec6ac853706f2044c6a8827d0806066c6aa86ed02e902c60aa8d650476356429b827f1ad602bc1bc81131aa209f4012802b0806066c6aa86ed208e31642f88d68815f08ec6ac81551aca044c6a8827d015e0a2c6b78537044a358414682931aba356c1528fd11ad21a6c378913309ca210a057c0df0476356413f8d6b02aa35940898d51021e02bc07a88291ad235740d1828f051205646b78d5b0cce14dc058428b847635640898d5104fa043c14d82951ac2356c0d382cb208908ee11d82911ab6024413e828b1aba20a40898d5100ce0a5c6b081a71f9e198c08783c71aaa3e7c3a8929d047a31621e3c23b019609fc82f8d6a847709fc6b5801f1aa604ac09481131aa209f4087803106f208ec6b78541083e08c41648fb5034e1fcc6b0423b878e08ec62c81551aca208c2c4423b82aa08ec6b243c784fe35ac1bc81131aa20094015807f1ad2411c2038d5501c2066c0828c5902ce05546b281131aa209f40878f9f0caa024c1c8884286f30094015807f01c603d407084071ad109fe2638d5904fe20a441e427f803e354c1bc827f059200c42638d59052e08c409581290a820c146ad80911ade14b40898d51035205546b2806704fa043c0128f9f0cb618a43788d6906fa1d542a18d67253a3ee46aa427f898e35641bc8297022635440d4801f1aa609f4087827f1f6a0244231427f82aa35941e3827e86f3131c6ac81551aca0094015807f06f2151407180f5105235a46ae8281051609fe6b786df04fd15166b0854502aa359408781131aa20de448e86690de2198c2638d590352007c6a9812900ce09f40188fb50faa00446ad837f052214b488882308a8b0de40aa8d65021e044c6a8891d0cd21bc42638d59035209f411c85431aba0ddc41480111f690de62638d59022635440d481551aca09f416488231aba357c414823d046a150c62c8d57007e01f43228379204a1bc42968d808a8708f46b6839718b1131e2a38d55098e35740aa8d650a8a35bc29b81131aa209f46af854901da150a2a4c1a90805151e2638d5d020e01fc0ed4545898e357403f841f0a8a355408381da883f007c6a98033083d15162638d5d051e0f1c0898d51035209f40878f9f02ce4a742a1c24518b114fe29b84028a2f416c18a44c79052044c6a881a902aa359413e84b58efa100a20fc0910126356c6b3840f0aea06041eb4403a192285c1bf401f8056009408981710066007c5e7853e84ff05546b281131aa2043c012802b00fe038c07a80e11ad2101c2018d6b1da6359a0aac15504fe35642a58543225509fe0898d51083e00cc0158025003e044c6a8827f0596358413e81550a5a12d4263807f0a2e35745e787531ad203d43808d5b060a14fe224812c8a2f09f441484b502aa14b43808d5b0226354413f82cb1ac217bc0478656898f0a341498d5d1ab620a438044c38c5e356225ac1550066007c012802b006220346b785450a7e44b223ecd6121b6356a0d1c1131aa20094015807f08f9055601981a3071205543f5447da122042c6b09037059635620aac7a501ea00cc0d18389022635440d483f102aa0ec462c41558066068c1c4838b0226354413e810f08fa05547cf8f310006207a23ec03303460e241c5827f0592044c6a881670756357c6aa8d6300820de46ac82cb0c9a3582231c3051ab50de613e8f111ab6024481241a384fe0b240898d5104fa043c00f803101be03341f584110816101420982311ad6359c6b48d6f1ab206a404980f5059635847cf81a30112448462c81671aa9068e1c583b10346316213fc1131aa209f4087827f07d6104420584051ad6359c6b481a9012603d47da427f803e09fc2318d6906f23164082808886f30de46ae84631ad200cc13f84490712044c6a8810f00fe11a46b581a902b23cc423e81c982ce072223ec8290a5a044c6a8827d217235643448549025235bc6a983ff22710de62318d69004a00ac03f837902160a0440944638f4a03d4019827f071214b422481131aa209f408781a907e23ed404786591aa63564094868884ff118c79886410762316423e8d59096a35741d5827f1ac512d6015807f208511f61d88c5908c63cc432086671f2a0e2c13e849b08fa3574059837888fb0e2c13e847d00f9126e41c847d800e0872231c1131aa2107c2314127824e35ba231c1131aa2043c0ac437982263544033827d021e00cc231828b051a0a246ac8d611ab6069c04883791f9e03d46b483ad071214b48be866511c9118e0898d5104fa043c012802b00fe03843a987d901c6041c6b48c591aaa059c0cd81531f623cc4001864102e601ea211cd51083f06a43d243a7904635621bcc66302b10b96208840b1ad6126c6b3427fa182))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc08741518592005c03f8151100506760578d590efa08ec62c80b304ee20a41498d6c821f043c03781a307ea06746b341a3816602bc6ac8277105212d20cec19d1ad208ec62c807f1f76068c1c885e6834702cc0578d5904ee08ec62c88291aea35bc6b682950a66356c7e8869b1f4a1bc431d837b001220e2087c19d1ad202cc0578d5904ee08ec62c88291aa2043c29681a31ade35b400c839705260fec6b5801f09e606946b081e51e4d069616590170d2e3e94798863b22fa001441c41a3816602bc6ac82771052068a087c0b3015e356413b8829021e35bc0d1c3fd0a7d043e6a8819d1ad202cc0578d5904ee08ec62c829d00fe35b429983970cda321c3b787671ace35ac00f81a31ab63f447d2863b021d068e76e9031115d067605980af1ab209dc11d8c5910520e541f7877d0c4902ee0329034815f02cc14e823b18b202bc14c8d6f033a35a405d80d18b12359205dc0d1015e02cc0ce8d690522356c414823b18b235b41cf81a30456355c48580ba81a302bc14c8d6f016606746b483f30522356c04882971ac209cc0688071105208ec62c838b0346355c0f7871f1aca35b43d2823b18b2019400b81ab0b321ccc01c87070515068e01f807d0c861ac423a419d815e0a446ad82991ade02cc414823b18b235b42e78d5704aa11d42b686ad1ace18fc087c3d92182358a05dc1ef016608ec62c80af0522356c14c8d6f04e6037c0688071002e359c2b6810f2182358c030803706820d1c6b28581072e14bc1158bf6815f01c403f80bb1ad23eec6b380af033a3592057c0bb1ad201c403f8405015d067605d8d6900e201fc0ce8d6b080e02be05780e0833b02ec6b480711ada02cc11d8c5900fe006407084091ade14bc13d876f02eb06946af40bb80e202cc14e823b18b201fc6b68019073e03840fd81751aca02ec6b781a3082a103c1188d6b1ace0b240ce87b905c638e400286f10c8a04a20fdcd6d03f60e1c6b241fb8a5a0fac11d8c59073e02cc03f80bb1ade10542078d6b1ace40ac7e6870b0e461d7427081e31aa9069626081a91aa102ce0598d5c82530e543a240b3816635b2089c8071aa903d603980e1005e0e22059c3a70166006403f85310a6635bc6b2828f209502ce11d8c59016601c403981131ab235941cb8d5f047e355c0f4803f00fa18ec3738fa5043e03041be40b3816635bc00c823b00fe06940fd8d590aa203d481c80e11ab604a414680911fa2358434a8469101a3bbc6b541fb834a006411d8c5900fe40dc1c38d650466355c08981fa834b06941d341fb847631641cb803f07d60b520d2c0b31ade08ec62c807f050a03d481c8d5b02523f447d2863b034a35941fe8292834b08ec62c88250476316403e80411ac60d041d5838881eb0a1400c823b18b201fc06f83eb01ea0a4c6b287530822102c6b48d6b1ace0e7c1f681fb034a06ac0f68d5308c63582149c3970c4903d611d81288167006411d8c5900fe02cc1478d6901c203d41f58413081e10546b28d671ad640ac04986ef1f9a3e54863803f1aae08cc6ac8eef1fa20bec6b0428b806e0a061a083491ac6359c1cc929084fb09ec7e7423b8e7a193c6b682811ade0064036823b1ad2041403f827d080a03846ab84c31ada09cc41486ed1aaa14c40f4821f1e7a1a5413086ad1ab61d641498d60850335b400c806d047635a4082807f04fa101407088290dda355414a829b1ab63584195864f0d3e355a13ec23b1ad204146b680190dda3554036807f1aca09f41408d6f0812038414c8295053635646ad8d611fa21a5435682a70fc90a066b2823b1ad235b432783b3066d09f60828d6d003201b403f85330a5e35646b782991fd108ee2618d6d04fa354411d882f04ee0fbc1c985330e461c2c7e68695210d09f613b88291ada1bb46aa819b04fa35941f783931cb509f63768d55033609dc0348d6d105209f413f8ff70d621d646b08d5f0de6090c6b782a91aad09fe1f887a484fb024c6b3808f1aa602446ad80b904ee20a41d8890b0a5a0894133c3051ac108ee3768d5509c6155a0d7c19f1aa9068e6b784151ad601ac07a83eb03de07dc6ab8d5b04ea06bc0ce87f682eb35744148413081635bc6b3817503de07dc6ab91191ab505d62058d67082235ac2098d6f0462067439f839f02e906760d481ab0c1d05d6032809304f60fac86241559aba1c346b08155012e3d620aac155033a0b244148017056e0c5436686cf0c7e3efc3df82e71aa105560b387b882571404294412998b2044e0768d5501ea35a403f8fc4821f01fc0388e871ab6190c358863b0df2019400c80e1206e0a6414b8d5d1ade358441483f91cde1c1418982668167042c140401f9aaa31640b380b3017e030400f80711ab2043c6b08e3705921a62087c0b3017e01c4058c5551ab1007e057807f003e0a3c82440af803235b200fcd5518b2357400f83eb00fe03840588d59015e043c18b90cd0592355462c80bf07d601fc26f8113093243646a9863507c5043e62c801f02ce0a8c6b640af9aaa316400f8619021e02bc089c6a11ace0fd40c440afa1b202bc6a9410f80fe4332058c74b1c960b2471b8d60815f02fc47a84990c6a1d4200fc299053635647258d60802f00cc0aa8d65003e354c094812b002e0fac1fe83fb07ea0fbc6b78d6b1ace35a425583d70ae2176430a84ef0d41) (ReplayFast.packedGroup 6 0x356c95e8d66821f08ec62c80af001235440b38d5501f6038c8c18d6b08d235941ca907f0251001e05780091aa208ec62c807f02ce355407d81090c7606946b18061000e1c1c0838d5d0006038c10f821d0a5a05440878d6d1aca1bcc14083ab231e35ba003c23b18b206946b180af018e031400b81e7000e00dc09483411ac90426001823b18b200246a8807f015e038c0328fa50d661ccc0a881a11f221a8a03fc07b1aba000c0048d51015e08ec62c86b300fe06840d4819b1aa635ac6aa80fb016218ec7d280df1aca17c46b78e3705923e4423140df8012108a058c0af001235440cd8d5501f606a46b580e304763164040871d031101fe03d8d5d0012354411d91a718b101ee00186b3002700246a880af020e35540cd80e3047631640329032800700246a880af01c608ec62c8d61034e000c6ae81071aaa059c058883d000702bc071823b18b201940048d511ac2069c0018fcf0d2a198c03d8d590596088c009917c80f701ec0048d511ac2069c11d8c5900ca02bc07180030e6618ec0078d6300fe00e401f8d57016707bc05780cb018e031411d8c59002e08c4296803724ae0d046b38d650ede35b203fc07b001235446b081a70476316403280af01c6000c399863b002e01fc7c788071aaa054c07d400f8476316402080de800701ec6b080091aa202bc06380170122024c001800f1ab6359c0598d5703e24a2c6b180df0c763e9411185cf1ab1037e05780e30476316400b807f034a01e407d811281670a7411d8203049602bc03d80b31aaa03ec084823b18b202446ad801100060a740718f111ada0e7c03e863b0dce0ebc2dc40b38476316400680091aa202bc07181670d0d01ee0048d511ac2069c05780e3018e08ec62c8017059202cc6ac80df0122024c0068d5b1ace07dc03d8d632516355c0ba80fb1aaa059c0934175801a000c16480091aa2054c31d865f22f9054e11d8c59015e038c0b9807c824f054c7cc901480f7037c0068003059200246a881a7015e038c11d8c59024e357408581071ad235541cd8167227601ea093c0df001a0b240048d51034e02bc11d8c59024e03ec6aa81670a2e054a093c0af01c608ec62c839b203e08ec0d28c5881bf0b240048d51034e02bc071823b18b20194399863b024e037c0d28d62824f02bc071823b18b201946b480fb0216355485e8d5c81bf00246a881a70476316405780e3018e031400b8d5f05ae0b7c06f8d57007e05cc81240df83de1f22059c009042e3862004c009074e02bc00481071aaa042c6b4823b18b211c42368d651ad60fbc0cf810f0506357c2398d60801320bc004863b1aba037c6ac82770efa11b40598d6a8013005c03f81611aba037c6ac82c90aae09dc11d8c59015e0fec087819f1aaa03ec38e812909360024856869a821f02bc07184b481bf005c03f86e302c102ce1fd86e7015e038c11d8c5900ca0df41bf8395002203ec0d78732815f043c6b280af016610440ba8d6a8167043c6b2823b18b202bc0ce8d51034e35840d1807f0342354c04b8073035235ac7938126815f06646b481a3021e359403980b3015e356413b823b18b220a400b807f03ca356c06f8d6300820e6c0d290250c76024c0078fa51ace087420582c921b608946b040df83ca356c04c81991ad2068c0878d6500e602cc0578d5904ee08ec62c882900ca01fc1a080df1f9e024c6b3840b21b603846b082951ade20640578d590dd219b206fc1e51ab602640cc8d69021e359403980b300fe072406f838921b603846b082951031037e34a823b18b201940598829034602bc6ac8277021e35942058d670126194c33a80df03ca356c03f81ed1ac207ec305832905920c1410e8d5300260b940bc41fb816602bc6ac8277105208ec62c80650346043c6b2840b1ace024c32d8729082635bc06f81e51ab6165c2b3846508de44da0f6c0b3015e356413b88290476316403281a3021e35942058d670126196c39284111ad644bc35484131ade18343ac84c51aaa138479c41e5833235a40d1810f1aca02cc0578d5904ee08ec62c882900ca02440f68701226a3f3c29686a50c7e06946b183410392242c8c78d6704ae35ba0e4c23b18b206646b4863f034a358c08783ab1ac90696020839b0e8906660d1810f1aca01cc05980af1ab209dc11d8c591052019403f8405033235b400c80e1052a356c04881a51f9e1c0431f852d21820ea46b141a58332043c6b28073080a01fc6b6801901c20a6c0fd4199821e359420280730476316405980af1ab220a403f81c903f6436c6ad81990a5a0ea46b18041034a1bf431f869500f205447c841a583ca043c6b28405033214b41c48335034a359c6b7807f00e607240fd90db1ab615b40d183c2839306946b38093021e359420281a300e602cc0578d5904ee20a403f81c90e0208ac23e41c9816602bc6ac8277105206946b380930476316403281a3021e359403f852d0752358c02084711f1e07246a8422b834602cc0578d5904ee20a400b807f0ee60b24112c2cb100507ee6b081a70356189a0f2c10f075a35920d2c10f1aca219c2968199815e043c6b280b31ade06646b081a31ab209dc4148225114506660878d65080a068c11d819918b1068e0878d6500e601fc4068d6f034635ac1f883f71ad2359c1d68fbb0b52242a0d1c10f03110676417810f833a)) (q (ReplayFast.packedGroup 6 0xcc20fcc1e51656089459f81f9168208ac25d8b21045f1114256422b968207bc0f28b2b09ce08947a38b3e83df2be40f281ef165508961128b3315f2079459589ef03a61e5c2f6860903ca077c4b18af9165627bc0e9848d090e2c2458b8147026e37dc22c839d06a631e4121852a844b2be40f28b2b13de074c4b1848d16121e5c2438b1704470d54284421f885a16f210ed281167107e625b8b410bba07e44b141fb83a601120fcc1e516562d0457c81d503f207ec59f41f983aa304c0fc41fb968247dc57391ad210107e60ea8f6f08421dac2c587310b72105c27541ed845e08020f2c1e5241210ac01492a303da0f920fbc02907c907be0ea896283db016c81641eb805243b20f3c44100f647920f2c4ef0b6a122c59f84b70b16079442c885b09a60c042d541e588422d020e4c36b22bd06d62c192108093067c02441afa56216f20d2c2171e89068e12e8200833b0a5c11841998b062a8a0c2c1852299062636a82ce82eb111488340138026174c94b416d80ce01940b64173a0ca15fa0abc3ef1dfd055609a813b1411054e20c84bd1e9105461b3852a82534a7c04440d981b204a409b813f12c104a64ce81351629044e2e08602821f031406781e0821b149484e85031701042e2cf85f30c390426287801281f74354030909c81c7167c30e40df85564ad2068d1ef1eba46ea060c5a3211902fe1b6846080fb02bc2ef8c2500fa17845b98a59184602bc05ec587156d02ce0e59176815f02bc03e8fc8815f01f42ee85df186617845bd80af01630e0c8dc40af8bba2c940578c3117ca157c534820b157d02be2ee85e116f6177c52c8c3280fb177c2f085dd0bb601f446c8b7b1866236c2ce8c37015e13fc462915f00c208b4108838524e102be2ee91bc81030e0c8ce407d8b4a01f203fc3e907ca0d0c1eb407d8bbe30942ef85e124262dda03dc0330046050a020c041145204d45874041826e04ec4f34005800a36a46cb82611b4d00fe13886a70585007e7b7830f0eda3c7436e858b23e60cb200bc0370a1e0974009c3d30afd003e07f80a8801317ec6b9400781e609f2002c0051d920994753400584d2098c7524003801e356441180130592003c6ac80091aa208ec62c80071aaa059c00180c1015e038c6ae810d04ea00146ad8d651ada3c443c8852d1ace42ec2f340138012354411d8c59000e35540b38003015e038c0098d5d04ea09e40028d5b1ac235946b6839701020c1431d90211aa5004e0078d59000600246a880af0026356c0fc82f08027004c6b0800f1ab200246a8823b18b2001c6aa8167015e038c1828d5306723f4a009c0af021635a40078d590012354411d8c59000e35540b38003018202f4071833900f218ec20e878c801f357c00182831ac20a146b780af018e15946b480091aa208ec62c80071aaa059c071800f1aae4054322870f1ada0e7c0098e3705b9004e00180091aa208ec62c80071aaa059c05780e3001e355c80a863b0cbe02f41648156801f000c13b823f1ab9001e00180af020e357413c8d6104ea356c13d8d6f04ee3564060823b18b2001c3f8863a800f02bc0838d5d000a359400182771ab21d343f44005800609e46b082751ab609ec6b782771ab21c347904003815e000c0098d65000a09fc07d4005800608ec00b80af021a001c6b38d55002635940048d5118b200fc6ac80050c76197c7d283ad121614b43ee8750800f00246a8823b07f20fdc00340059aaa00fc6ac80091aa208ec62c8167002e02bc086801f0006004c6b280e300f2003c0028d63075214b485c8f310ea100fe3f480091aa208ec62c8167002e357405780e3202a18ec34e8041007e356a020c6430d6218ec37c80171aba007c00180131aca02bc7888f210a5a35bc3ac8d6124421dc430585670b25005e00180af0216005c6b4401f80060b2400f8d59002e00246a880af047631646b480fb021635543a58d5c803f0b2405f80091aa202bc071823b18b2173c6ab80171ad203ec0858d5502ce049c7df815521b21ac405780171ad2042c6ae80fb1aaa1d641334017802609fc6b2401380123544057823b07de0ff41fd8d6901f6001e6b7801f1ad5000e0038d59000600246a880af01c608ec62c80650026059c6af8d5505b208d40838d572442357400b804105ee01ec8fa8d650e9a18ec3f881b480f7010400180071ab2004c00b80af0012354411d8c5902ce35540838d5d1abe0b6491082351aae038c03282f723ea3c840da40418006001c6ac8013015e00246a8823b18b2059c6aa81071abe0b6407d8e371ade16240c44017847631640048d511abe0b6405781671aaa041c07d81a91ad638dc06f80d11add004e00b80b10c761a740048d510342354c00180071ab21acc0098d5d060a356c3f4803f83d6094a00bc003000e356435980131aba00246a880af01c608ec62c80651f1e00e40028041007e3ec46b18d57059202ca003c23b18b2001c6ab81e9015e038c00180170c763e9410e807d0d3a01ec6ae82531ab6087c0048d510d660c148b881a11aa501f60038d5703d2005c31d8fa5043a000c05780e30476316403281510d661cca00bc0071aae08ec62c803f0012354405780e300f201f40b38d5502e603ea003c0091aa202bc063823b18b2005c03f81671aaa03ec084863b034a358c003869b1f2a1bc408780910126) (ReplayFast.packedGroup 6 0x934124810382060222141c3ab242908961128bd50b0e2a62112c283044a2e5c0e2858317350a0e1128b9d15da478c5034225877a07dc11284d5227d08961bd858323ee0714141822517c2452c5af437b8bd22f9c3dd8bdf229a1c44165898c8037006c1bd438580360e121bbc01b06ed0d2600d834886f3006c1bc42cd80360b3210ec01b04390cc600d8330835f006c0d74473803641020b9c01b02e5119600d87b48183006c060446380361f22226c01b093d108e00d90f0883f006c896441d80363622209c01b0b55104600d92608817006c926440380362f3a1fec01b22010fee00d903887ef006c74543f3803639221f7c01b1e4d0fb600d909087d7006c79440e18036038201bc01b006d0f8e00d8f14877b071c1de85870787273c8f18a60877b2c141d7d0fb131907de00d842b0be6098426690a11f92480c90483230b3e39240fb43ab827e04dc4ab4329838a16141124277a3ee2d6a12dc58714c1091e2c28bfa838f2fcc2c38aa482670ebc093c587033103be234855081c7006c2cf85b5114e361c2b085792122173407140d7803614041e9857f04ba035c07d834881af0f4c280857f06064a5a06ac36d002d031e00d929702fe441c1e992a31e9610b41d580c104b615f2053c0a707c902ee5b1921d154d005e00d92970302005a039c5d900e3006c832406f9ece13b2036c0ef024d009e10190d4804b024c0478e32803704cc0e383c301aa031c0398071004a006c0ed848d090a12240a287af04ee074c01389090f8a231c09b8de3048e37ba031c32f07e203dc13c81ab0ca1009e09984890f5e0f0c13b81d3090a12340e380d700e201bc8d282f700c6009c46187a7108a177c8728f0f0521009e06a80c703b601cc09984890f5e0f0c13b81d3004a006c2428145234a37bc0388de300da31e40378dbf038e009c8f190f510aa1e147b584ed0bbe06a41fd80f10176401213bc133090a12343f087f90fa2469478542478a6637da099c0270f46210409981350fbd04ce06b8027038e22bc09988b70786177c301876d0dba1d8c35b82f710821e8c038806f058a0abc12387af00c63c347b142478906009c09988b710821e8c87d88a08267035c42087a3004e01cc037860721ee121c43488a1234204ec35e8715229a229424584450265071e013807300e2071c12391c3246a17ac45585530a0e09da168c2b10bca0c3c8dd87790ef6474c35b86c51fea0b42123c1c7091a17dc700919f0a0e091a0e3c52d00e601c42a8858b1f660ca470087ab096e10842c181c686533ecc03880730aa2162c8d58e010f56240425b842085d3080c7f842778b0622d2123c9130b0623f20e3c07300e2246470b890e81af071c06b82470f4d035e06b81c70f25035e06b844f2349035e0e380d71e161f120e3c1c7004a006c123814909120ef205dc2770175091e24281c787c60ca409780d7238621040e38f0b1141071e1e1884101ae470c0138483038e0ba4123886887c7035c8e183c301aa031c0f181c1004e0ba41f1886885d301c403782e9250e0c24013807300e20cbc36c87651c9e180c2ef88ae87c7009c88f91bf0612428445d43c788be3712194c06f00da31f43d142478bc2180c3b186b700e201b415882c3048e401206bcdc1091a035c06a919b06520f0c8cd807300e2009c43488bb061e0f1c30485eb1d6222ba099cfc302650f1e038806f094d0f0e1e1888f0b0e20221e1c88100e601b483343b1a0f2174c883426584ca352c64b8f08875f2fc42c28a9e84cb1f041328d40875710942168492874f0c9c957431f863e038a1c2c0972051039646283728193039400880c886fb02340498d8286f73c542304379998e49c212ac08f04a90dde2ec8349889a112c01b43479d3a3a5429b8e7886870eac48543419e963de488343399e2e3c6c8dd417d833e06a471f414d82fa135c0a643379de6474475a40a1814249d219ac3f3218900ee01d80028663187493d861e862f141c23c403d807a03b40b48078862b02440468da0860310ac17dc5bd07ca03f410242f18ba217542a7420587ca08141f042e7a392313a172c59f0c3506260c4832e85c71adc16542dfa28a4532138c5f3068209c41c4429385261d8a16ec19504f20b5e70f8fbd0d210b5619990050dae170c44242cda49a00dc287916885971cb436b81d51ec6213427342a981d219220e8c1d11f450a9e1978fff1ff1017e02f847f146604d458d412d82ba04b2152cb930abe2eba151c58303c901060208997027e256a14bc18f0d0219f47a9871914d90a56513855f14a10a4e388914c85230cbc36b86d90d6e1d94877428f851e4adc09b813516310a3e4d08939027e2592145cdf7251238fa142ce651cae398c717874b19590a0e4c6858313210a0621585bc84ff42c45dd427d8cde1cc40b7839f09d909d60f78bbb148a072c4d9427189b64472133c583184509961c982cc847708ec36440af89c202ba0fac1f52541098e2fb838484c317cc95d4257811a35e212ac3fb1c79094e20a8d0c84773ecc8e7423589b2482a115c8df1b15087602e8f6c83f312ac79641ef83de07340ea8a1283df471c4c041e5844a2cfc0f28b2b03f207bc42c885b045612dc273872f0eca180c2ef821c8457079459581f90be62be41128b3f03de45b430f8b390612177c301876b0eda1cc436e84ed23ce))) (q (q (ReplayFast.packedGroup 6 0x4846e2415b97ee161455040b183d6020c0588ac7003243ac140830124de09f4156840f070a4354060823f02b6021c87140b1a2be0d84462842b0b7a3f64058915f00c217ec27f815f0032104471a8300883b140492441eb81060ff40f5428984be0a2480544079f0611421fec367085246c40a8909d24de0fa41dac0a91fb2493a1c3ca430396074c4d8438580320e021c1c4010b0a3ff21c0c03708460c9e1b0852485e70064295836107f907ae0f585fd0106006424b836306d644542fd852b0a4a49cc02e8f410406108c0ae90e9096e0bb41848f8112760bcc7899268863b10b421280e085e72f2c2ae8b9e83d717f404184ff15a6125a041c01903d6020c2fa84d105e60c6e2fa832709a6187a179c4730501020e041848303d50bc60e083b4810707ac244808305e20bcc0f5831d0aba177c50f8281053a0c6c4c6431d81060bc417981eb189a292c2ee8281053a26e418dc1cb20090bce5e0855d172d0bc62af80830ab22f5c51091e3160d09f6875842b23aa0c020f5c27d03d50bae2c28c4884fb037c00c8253874e098410fc473043e038210ec5870b062b3a0f5c1eb043a094c2ae8be7090a09f2152c4df1fce101c2da421d84fa094c2ae81eb043a12145fa40638c061db436e876b0e6207547bf84ed00c6401210ec27d054a094c2ae81eb090a087450f42a584fa094c2ae81eb090a2e5a10ec8ad043a263213ec1eb04fa26bc59390fb181109f60f5827d137e305c87d8b3684fb09f4129855d03d60a944af89eb10a20872152c4a71182266c10e8a2a84fb07ac5d18af523c6283a129c1eb0106313461d89b91662020c5e081d50cda3dbc3b58a4b04fa08720f5c0830ab20a94129848503d50a962ac8083054a26c40f582eb090a302a175c5590106177422a8b28854b07ac2af855901060a94242866d05d608744f690fb14590bae4ce896123c624d2152c1eb0ab2020c152848517490a96041855912fe156404190fb15ed094e4e18c1d21f62cf20f5c0830ab2157c5cc8be917f2263c0f58a2084530a74836421d83aa3dbc3b5866f02da1db436e87310bba3dac2769005065e12fc25e80f7062219420f5cf6f0eda1b743b5873103aa17747b5858709da401419784bd06223dc20afc5a7070e1532058c59d0b69021e18d831d01c1021614080fd0791020e11685f9027217f4042808309d6021c05884e302be162c2d284db084212dc0f5849682bf021404180b109c6021c27585f9045a04e400c82f10aa2057c10e81eb83aa45b426d8f6f0ed61cc40f58905163e157c580421d845208ec26d415f810a48a4058c085010608b400c920d09b617747b787611e3202c42c585a70b52184418482b704a63b840af8472816317e41168551070e0bc423882f3063a006414a408792ae157c4af4083803208ec041808721d6020c0438085016212d42ee858b084212dc10e82a51f0a120c5c8855f174508762d485a7099210ac27b8281055a0e12043c085096a17e411681390bfa131c04382f10aa208a424b847105e60c247c084bb03d60a92058c97d0abe25d2043c085098e3dbc3b08f190bfa162c2109189096e0a94058849681070214041821d010e3dbc3b686dd05d60c247bb42eb845a0bc42a8838700323b840af829588e616da10ec083010a08b42fc80190b16169c2d480871e3a0c2410e825380320adc770815f01c210cc2de421d88e6057c8d140878982120c87d84c2810702142fc822d0272020c1788551010e3dbc3b686dd045248a423882f306120cbc10e8f63039629042af8a1c843b094c10e898a84a73e0425d84e4845312dc23d879c843b157c4d74087810a131426081d5045a020c2a882f10bf211c411482f28107021411682630bf217f400c858b0b4e16a40438f1d06120adc770815d02be0384239821d092e020c232421d8ba611dc7274087810a08b4043821d04a611b47704253898a13040ea822986120a4409a8294843b08b423482ea810f021426090fb09860adc21e85a90b4e08b413185f9003242bc874923d083a038423980838106021c125821d08c102c611685f9027207aa043c06118ad02162fc822d070602c41c0822905d616942d4808504a600640708087086211cc1dc928f0495094e26784d704a5021605885a90932174c116838107060064874923d083a038423980850862092c03083b889d747a457a44e589ca157c0f5898889cb07ac4d343818b4e0e042a844e39606157c59344db961a157c59b44c7976e157c5ca44c5987e157c5f6427d826a09f2261cbdb0abe305a260c9bf0abe265225acb9f0abe2f1a0dac1b50935127e21f849e895b09e47e5816e88ab04ec30191cb1f561d8c28e85c908a9129e22791751e15127e4eb90748937475c5474499845a3d42249c58b0406034223ac4bb056249e43ba84750ef1061662a8185120911fe2c38aa688f3287c5cb91c513190ed625b9208844b0ed4243822487db17a406f83ed0b7911362c38aa0876b0ed41e083b513190fb6216844c8783161c4a143b5838e0f0423f84790be60fb40e58be7160a0ed409a82cb0cfe06541368a9e87db161c0938a9d02160c241f69178876b40141da85df096e45b45f7447f8906089223ec59f0b690fb600c85f30b3e042c453861b07da16d223cca1f0b0e273a23ac6b70a360b0a1dec58512850dee0dd84808493) (ReplayFast.packedGroup 6 0x2ad22a1c587150913be8c484ef22b915064e58a7b14ee061453c453fa0f2441c2c592428a67074c153452980ba41f40a141a3857a068a149c2931ff1147609f82c70a3e476a28bc6c30d6e146c8f7450b829a2b7422a8ae481af420c06b41a38a1e068a0f6c50b03d913de54289df14e221744a844f3812e026c258431f8bea0c7a277c58b1179089e11381a289d710047084081845a02020f6c2b903d913969288aaa89c7167c47744238bee107a1dcd0d501610dde2ce842e845706a4115414f829e0ee4112430d88460dda124c90b231e15f207fc24901fd06be71181ae8617427405842318b3e361c18e830a80ab01541254089818a02220cec231033a0c3226fd09f1fca187a26dc1b90c3d134e5c08057001e02a41f080cd236d133e01d8df8827317e4116813887ab08cc2db402f805e026c0629277040a10a41b94173806e0f540b944c383aa130a266c00f07c113263398178898f08fc45344c5928e45344a244c38396275222ac59d08a9130640d8fc088f711ec26081d5148d13064c1847b142911562838f7280df07540374431896e162c1d8416988aa24e2094c1690862322a02ac055076604a21a5c34b0af112fe298852f1d7112f60a682e688f707340e58bbc88cb147423c4455936a074c4c14425870e25fa132c26513890be62c389bc853f2af42c38c2e85173a641ca8e9482d30a2c0b481671b99062e2de85b7085a109414d906905f203820c3c29f194e0e440c5800308aa061c6eb44639216463c88444559bda0e446f744478a0e05da218d2891949109e21385310a663bb2213ceb30a5e3ada021c04319e214bc67d40438a62010a132c585129d053e0a7826487d719c40b743d788e616f21d5c6d30c0103fe1ba836b24ca2e0402c80a9019a03fc1eb8f4c861b0a6430e430b88e616ea124c36b119d021604283ea843b07345464155925205544bb414d843a05345a889731406072c05885fd05ee079474490fb03be120c5b6414d84920c2c563842b229e49bc180828121d60c9c80382ad081e00dc070814d07ad0c2e10e815a849308740ef80b10bfa0bdc7448463088e11944b4421d8162178410e85ff0ec61adc0f28f5b0862267a10ec0b10bfa0bdc10e824903920c32124c21d061617f417b80b1061a2b1c2fe82f70bc217fc3b186b706e2121424181df1d1210cc1c391ef084e080c124893a861717f417b80b1043a17842ff8763061a1adc24181df1d12129c101830a861b051c23d8e10861747bc22a421d8616113c10e430ba03606d42428583061a47fc05885e10bfe1d8436082b105a6120c2c2921b10420c2c560428387560a0c4f144b58b0a24f2223c4630396161449f4433a3f6111a124c4330491129e1b5852a886307942188ff10f0e080c097837488c7118c4fa447988f2473480e8bb688bb020c8b7415781da055a090c45d0241126e1128bf4864f140c193437d811e0df224cc44123c90cd613d83348913178442e447b8b0a100213fc2750b0611e48e6901d04fd11e6507893303aa2902232c1cd1695118e4fe81d5124d11564f08955039a2bca223c92513d110c605887ff0c09109e2c68338876b073427641bd937e25bc187897c837706f40dd861e83d7137483740bb82fe12ca058c0bb090a02c205dc0bb016208742138019244a2b1c06f825f03d60afc191817b060d0e9e21483e885d70c8c957421da436480480d40bb817602c417583a7043a1564628421d843a3132175c083017602c421482eb074f10a40a8836707d201641da42eb836a007c0adc15b14fa160c540415b8b0a161c5c440bb816246c40588485203647fc05d8ff102b6146c911415b81763fbc8ff40bb810648044ff8587139502062fb808081630bac85a815b0176177c058415b85d604ca05dc2eb0176056a175c0bb05d6157422342eb85d602ec1d385e1016302c41b59115025e10c21d3c55d08a90bae2ae855f01760baa170c13f228d02c605890b501620b8405884650106118a058c55d0176111c2ae80bb010602c41d385e123ba04fc4ec858514a502c6058858518311156041845488ef2d7c2c28a7488cb1e1c511813f05c1118e8f189f688ab2e342c28a7e85d70bac564444783ca1614535443381be08c21d3d1e314010c36112847917e90c2e78b876d0dba1dac39885e11ebe074c185830d200a13b420d84191f81053e0a78d331a5e0e6469e432584d63fc205dc0bb158e0064462915f00c213fc2fb82f3864e107a177c3d90b710bb62c281e485c32f642c28a98817702ec00c823a8487178415891528177090c26d8c510106157c05d424385c214b4093824316090b86296855f23fe090e04185dd04860ac47d5849b05c246fc18781631bd50b867b787610d823c643b186b705623fc4162849b237638ec8868f450352362c3329194848729f42c28b88846f08dc12182ee81632a642ae8aae8107020c0588019074e098413181eba5660382041c1eb01060dac17641eb810607ac05885f500320bb491490a1099a09c487482f30422057c231844705c2444a179d0e905e50bb6058808303d617d400c83a704c214ac2928c4508e6175428184230b6e494c0ae90e90c320bb2131c3250b5a462a0f5c08309fe4924116826303d510c6783852a884317ec00c90d5213a107456382b708c507ae00c88c502bf2b1c10980368243)) (q (ReplayFast.packedGroup 6 0x224c06940a7864e0014109927508060e040c084b3060e0f2c0df847320f6087a002c00501ae149c295926f0ba617542e6850504be49d4186818123be12cc18383cb07b206fc1eb40a183a62a22002c0e5000a004e1e980a1002604242be817302fe168c060831d014d001600280bb01be08d417d831d005f00748a1802e8177001418080d301760ab41558205063a05fc82b40bb81ca001418080d3206216dc2de80e901760c7414c824b0c5a01541f340bb82fe47f405d40e9885a0fbc14d84b102fe0c7201dc0fd249d0016072809b07960f3c01484ab0072001401082bd159a13ac1a181bf052900e6014809b0ba20c1c0df847300720d0c2db400580520f2c04d800509ae00e610f8473232100162888029069a0f3c1e5809b01ca176415b8403007206bc074900904fa10a41ed83d9097a135c243821f08e6051c139803b01b20a0c8ba8005080100ee001803b055238346f38dfb08ca3822074c4d901be087a072c0e907a6097c12c81ff03fa0264014834d01ca136418e85b50c2a1762072c0e907a60f3c014825f03fe1dc41e583030b7a40246ff81ff03fa008426b83fb01fa05dc07283e8860703a41e9802904be096404c84d70639097e272825e81d30c0c82b40e781ce03a474041d783ae1f2c2764329886e130218dc31b114e0f5218dc32923ee0c6c4b24329886a0ca44b24435809205344af80e388fa14540714329865224f218dc795047625842ef80830c021db436e895506360a742198332863717d43ca831b09a211ca1eac4b503c90eae28381390756149c024895e8757141c2ce83d524590d0621a835311ee0d0459342ef8bbe0eac29d4023806a008c10a426195562e842a68261181e05341778c110b3e161c2998c0885df2c442a68c0f029a2d9c2c38c090a0243542a4820318163a0c2ce82ef217d09862a68b671622098460885870b0a302460690d5092614ca130c8bf04c20bac1f6c47307d915362c28c0d0b0e302445f844a85df0a7417785248a932c4429382031fbe15743de8bd2899f0c3c43644158c720a641ea4343882a186492a4317862e0d0a212c1b303c50a0e1418987143204d457f4387870e1092134cb3b15a22f2452a84cf04d215242a5c9c7032a151e34086831ea61b6c2a382c68a9329545e481cb1381133e56884cf15a20dac2c2909d18a505ce0c08172899f161c625445b940a04fc5b743ff886e04fc87c437388b60dca1cbc587127900ee01d84ce85170a2c1ff8397072633421ffce93073e3332143c28707fe409c30686d0852f073425d82968a8f09ac199454594b205322a1c5e5059e48dc7b2454185620c3c458453f8d6e1c4429f451d8e221adc28e453f858a17249234533a21216d428ac3d92139022600e80888a1731946d083951b4913de3008ff90bbe2fe2145c28b19a913ae2018306870f290c1c381cd17710da60f8842909d613341b4805907d113ae21487bd0a020a22272cad71fe511d68c790ab0b690e3e23a838f073a3332266c1f1042913063b187610e363c6427741b3836206cc7a74145803a00ac0a244759d1e0e5c66540058ab6001222ec58708f1115695c894e85770d2488740dd85760372225cac70a020f0a1c0cac724de0e0221fd117221110c6280907887870adc292852700c20de21dfc49b09762f7a1b7c36106de102a1ddc0c10b690dde52b813f183d09a660d813f14a900ee001803b04d2380a190cac5129e07344ee427b80b2003a118c4cd07cd089e02e8214825b0adc11340dd889204b206dc0db01ba16c20e8c21503e241da039c3e300e5045e325857b04ba00da06ac333066a13a2031cef70a6e3aea024c0490abe05342898547029a018c2ce90eb08aa053428390790092157c9168217077e045c2f0825b01aa11fc158830f1e8a062436181d30d6e47c454e40d5944e286c2728a1c80c701242ac855f0a260744118842900c64a5400f8b3c80c719b45c7814d0a16280443a80d516fe018c22e4231809215642af844c83d70a7414041d18ab2161c54840d586ee123c8f18b6a818f46ec2188e3a80930534024805b8b3e042c13081eb064208c2024c5430092161c27b404980b6150c27586010eda1b743b1871b0d6e1d842c380c701aa01241b2905513b60eec0e88fdf056214542e541d194f6457453c40498c021db436e80d50ed61cc43b086c11e321d8c35b83c30a8a3bd47ef82b10262011c28a82070b960b4c024910d1c76483c187915b237614cc0d483ff04f603cc260404995162a1c4058a8d2312241421d815308ea0a1c02481d0878729ec4e58a73105629e206aca5d08962722063c14d01a610fc29f850d01aa031a02dc5430a92016c2a184eb0c021db436e876b0e621d8c38d87110d6e161c1e185410a8a112c43d8a8915622aaa2a2c9cd13aa274c4e484e5861e11d2225ca5f1562299a1e1c429029a0f4c17d405b8a8a150c27586010eda1b743b587310ec61c6c388858700b615041e18a8915562ac44e843c38786112c18785a088970d548c085a109ca14cc4e9405b829a144c1e9854b1e960f9402d83730a1a112c29f454b829a0f4c27580d3085a111482b80bb060603042be45438bba17842a144eb890613aa2a4c6010ec61adc2c38ab513be29c443d8a8489d717f42c382f7028e13aa2a2c5870a8a29c22a3c2250b3e47e22a2c9df23c6) (ReplayFast.packedGroup 6 0x24c011800511a223aa0c9c0270162064c3a387650c09064e013814d0322064c336808f01260b9427c85bf0b8a171c12c87630d6e1c6c18f88c50406128c161800510910c7e0478093000a23348658ad311810b960c881930cda024c048856f0b0a162c4108545004d064e049809109fa161441b4191804e094c0a640d3a36a030201fc7db004e20ec01f8005111643f4443880b01a6225c18f889f0b0e061c448876300460dac28086b7111a276c26040d38b0a202a01fc83b004e01240a68865112214048f180d3110d009e013879f107600fc0c881930d023d4c8a891f710c9064e013879f1076023401f8135011e064a013c0271002009c3c78027007e0644047808d039604d40c686811ea645448fb8804804f0b9401f81910652029c3d890d323ee1a043cc8f530b0a161c8f787c3004e1eda194c2e5007e072c1948173061a1a1434187350db61e0c6ea4329807e072c1728191011e023409a818d0d021a0c7a986db22a20b1c194826b1ba90ca68fb887085cb122c0c842d98b0e035201fc03f0fae47dc0c8403f8fa60b643f187cd011e024c01f826b23de1ad438c8587219616143f687e701ae1fd201fc7cd0fa60ac40468091007e080c10587ed21aa0ca216dc0050fcd0b66243819191321fec0478093032223c4869867d0e32001446990ff094220cc48f84b70b0a17cc17289148323064400288d2832322643fd808f011a0b6439086850322072c3e342d9811e024c865848311910a1676f8e8506563b5207ec13b04c103e604580e10592023c04882571cce0fcc07c80fd05b60b6414243298b0a1fd218dc1d512090c3686987d28607076458541fb944a2d845ce8bff03f62faa180c2f703be3a240b4804908f10bf619e83f506fd0bb607680f31a290b7e0b980a7086607344f0416988f605a2154c45f028d098e1b7852306f1094e075826304a50a6e1fb83308533080c0a8429583ce134a0d9c1b31f8909f639690f2843b0874491894103a6252210ec4c3043a2732050c2610142274213bc36b213a053212cc0830c0108d60418604845f00140f380ff06d60304269917b046106961e080a703b20ef44c883c101aa435410180a7034a3fc44c941a5877a26441e080d5038a26544ba91f7014e25ac0d2858b0a6506962f282b101a246ec26782030ef60a7429586c5034a015210fd001014d03a61c780e883ff0b7c7ad417f8b3a05fa0fec34506e504b6287812c831700ac0c541f9826a0bf20c0c5e11d060c3c101818083b305dc06a91f703b20dac0f8c023092d076606a8177035e0764281852b24de03040f88fd907cd07c62de800f07cd076629280d4835f10748418501056e331c0af852683030ee4318417781aa27dc23b90d50a0242741018353000a04f45ab83ff16a903565cb80d517aa2a7c24d817716b600140c08bdf035e2fcc04181870f121d8c2c286b70e221c6c8538b050f760fe416391db04120d620d7c17704ed061e0418ff8830303545ea8005077e2f9c2458b05075e2fca0bbc177096e060406a849b24122c143dd81c1233106065f38177000a0efa0bbc49b153e21bc13591871609035650f80d516b62e5c24d8b052186263206ac0d523ee2fca06acb97093622a445685dd01063fe43b0876b0eda3c6439886dd000a2f7c2418be723120efc309831301aa074c50f417382ee05cc2808013165a06040c380a322e5061e84e83d90b7906060098b2d23ee2b84579817702e614040e28b2f0af2162c21991d282ff17ac8f681d882e72c9c2c38a668027299c0c0817702e605fc2808b290b3e138c18f87bd0c963c442318527098e004a0b9ca67030205cc84e817682ff299c0bf81818b0e2c9a0bfc84f047605cc8af417785da299a0b9ca6705da0d4c59785dd06d6035c7c18b1c82130e241389104820f387c0bc818c81d33a54748839119a903964e3819481a70ba488540c1800a485a053c31b010b259c0608959072e257c011895d010a255c069896507aa177430185010652256c053843081a70e5c4af879507aa17b4193850101f62b1c20f40c187aa0e5c4af80bb8a0204f2053c58b12ca111425a81e50b3a25842ae8789096e441a042c085090a2562042c48d12ca0e5c4af802312ba1e547b787630ec21c44360895507aa0eac280909d06522584014835306ba256c22884110b92254c17b8f45067247442c583a90b6901661d991230a5500ee8fb8414807325644bb89a301a225b2017c323082500a692d8526804700a4215802f099649fc904914f00460212017c02f118a10ac0118039007649bc054405388b62ba201cc02f005210ac9048023118a0f942069008805f00a4904842b004600bc00283c8805f10ac7ec85bc805313d42de8107004613c40148204804710ac2de802f020e140421590830a4a49bc2da836107760bec0d881ad004500be280842b21064824140852524de16d4156836107760fbc0dc82fb004715d42754013884e0cda002c005005e0f4c00980d7099a0da401189d7018100be11780bb069a0014053802303f20f2c01780d3035e00e483a805d00b2018402983a708d2486c0c3813281a707c412f40bb814e00bc002802305f602ec4eb8231093e07d420885ed0979030605d924107c102ee214924104f60f9a053c0a709e6477c1c040a7800a084412f8213014e12a41a683490602)))) (q (q (q (ReplayFast.packedGroup 6 0xb82031c4bf00c500a60148ba501ce2ea4903922b0a02435456382130a4a2bbc077855d06ce2e42077c20311123f7c1318b4681cf48ac8ec8ba30bda2b1c444850101f60bca014c889244e2e9c93190bf0a0e09745448587174646d4014842281c317a495d919b24de1234065802b018a006404484df0292109409440cb891a17a411d8381021211241f684dd06f64aba064d2bb01c2104c2db828d0c39030e0dc83068177038c11740b986321b3c0454003800618aa003c003000d02de0019010816b000c8d940af80060cd2055c0031f4502760018f7c8127000c83840918006188a047c0031f3d023600187328117000c7fb408180063f02039c0030ebd01c663e801080db01c4036825b041a082c2898225010604e427b876d0dba1dac3378a87139e04d40e580b3095a0cca038c2a300da082c0cc406d8906144c112808300da2c3457f828305260014580406d810601b40c387630506382a036c513044a2f6c09d809c80af117410e403f90ee08e42d280ef22d900de0e28aba806b00d40e681cb175900d64bc81d3134900ce55d8ab90b0a30b2018caa90b0e3002013ca3b23c6300a012c587163d006e0128c39003612345f24025964a2afc01285871861009651f8025026a26b2012c025004e3f7c5bd801b17ca0b1c35f876d0c02177c0408c32804f006c5f283670615009600d829917c9006e5da801b187226b459280251856075451f813509120b545bd8083013a09ac55f4025964a006c61c89ad015e180c3b1876b0eda19fc35b866f0dba28fc8a881cb026a04c4802816b065e472c0d3827906321b2c33a8fdb020d006e4d68003164a235c2458bb5185607542438c070276005c33586d70e5a05ac6ea8f6303ae43cc84481a904f210640614017827614fa009ccf91a8214dc6a7401184ca00444d0894f01760be2008c939014e04fc00289ab229a1c5c35f82c70406435422a400d85da039c6c74003804e000c3b18235001a02e400680030ec6064401380110612042c7b7887e80230034001802310e200fc36b8f630f31003600187631e2e009a001c1930cfe000c0088027001a161c00980170cda177c12c8276802f19fc0018011001a161c0e48013807e238486987ec8023064400880130cda498c17f84468027008c01385df0c02157424780d4802306440138049056e45ac223866c801b00fc40d90d30f99000e001867f10020034011858710a1003601f8027061a004a001c02703261adc0c8808d0122000c10191ef001a0db41b581d1099a02e41ee80831b4d00360c986b70006080c163812f09320b0c2e4808b08c2233c221815f0019000e0c981910d6e000c1b6812b13b600441e9800d8e36023c049800c80231adc1b689db0e36023c04983e700ae233c006c2db0b0e128c40b400381161adc0c982af0322000c01a803308820f44286835f06a211bc039400381161adc0c98027055e1c6c39b81910ace023c049808d0022171c2e482b1006209741f1800d06ea006c05c83530106005c0128003058214846ca8d77119a15d418284a51b320a1c6c9402581160644018825d0036023c04980b707ba376c1608e60801b022c0c882af0062097401b82b1001a02d40478093025e047408d82c700e23dec3168fad0156397c0128cb71cd6059c03640ab832215dc885811f0bf602e2038c08b0322097401b811d004e17f4047808d06fa35ec2bb8ad305ed00c615885c70322022c05580cb0192095c08e8071006e442c01880b881970644045808f01260244734857f023a01c2064c19101160f341ee812b017200c401b811d01523e3418380cb01f102e6064802681570ac42e3802701160dd405580b907ba006c01880c9809221ca05cc09301223a8c1608e04815702340488d910582000a018c0270106064404580310346143c0f68117042e19b42c582ee8023064c3b08f190d6e064404582c5025e0dd400885d308860f8c08b825d0b1604b40c8803f004e012443991bb113a240a008c1930d6e009c162812f06ea022c0c885fd08c2004412e803701560f7405c80b701ba0bda05bc3dd017200fc0138093205a0c1473d80b701063b6c77c832b1d2d02e601f808f012639b481683051cf60a12055c08b03221adc01382af011e024c04680ab1b5e35ec2ba8577060a36d42ec8dab08d636c43068ad300922ff448140ab8116064435b8027055e024c04680b7010602ac2ec85771b7502de01385fd05ed02ae2e68ad28023064c35b82c5025e11841b281230322023404980911b461adc01f82c5025e118404582af062e0d9400b83d904ae36740088071006e060c10081b7035a08e46cf8d850656366a008c091011a095c8d78d71062a1adc162817b002236140ed81010a1631940b281a480231adc7fa80270156004405c80b5016e02340488ecb01920dfc2ae8da682470644045808f012602441ee83df1cd215fc768902d0a0e01c473e824902463b3c3168e4502ae3412157c5d7055e0b140978499017e100a16dc08f0126128c466419383260b94049808f0e36432c33f803f011a008c16d90d321ba05ca172c1930cfe00fc011826121a61f8a0c9c2e503260b942c38801011e19fc04690dd0f990b9638d808f0126230486580051199064e2c38810832306442c181910b0e20b20c8c193011e064448d8027029a061c3b1871b11f6) (ReplayFast.packedGroup 6 0x1d8c3b5867f0d6e161c705866f0262083405281cb151502960b7816b00ee06540c780a50342132432340d385ae0652067c027004a006c2708af11646072c03e9005053a0a0400d40cb95e2006c270807d200a09b453240bda4da05e202ec51d0b0e2aa201bc02321f6300201ac0230035009e013802b8906006a013c025147a279c0658f0b14510096245801b804a0034015803513ce05cc58f81d3006e006c0138adf00ba456c36b8711091a01b42438223161d0176012800d006a2c7c01b8084806b00948fb802b004a003401a80370bd228dc61189a716ea0b8c8a840358056009400d8035146a27ec4978541090e032a01ac01b00ba00d42c38a78806b00d400d802b004a4664243804080bb00ac012800d146e269c8618b74806303cc040402b8056121c012402b94162bc40128029027e009c5a482b1001a2ebc0ef8147006a039c6fb4027a3ee00960128bb3004e00ac5d78587151500ae5788a0b23c600a4280910b04063fc45698b48804f2bc450591e300522ec42c1822f175d00960128173146a30a40158027184e08bc133402b804a30a403e8603004a05cc51a8c29004e00ac280910b04061d8c35b91ef15a62dca015c0bd1845009e8f18260804b009451e8b23004e00ac071801b0062301409f923b16f2107446a83808063009c01580e3003614040128a3d164600c491d8ad316f100c609791148057009461a4027853e00960128027005600c451490fb125d00c68f180308057010c00d80d1005600ce51b858713a500ae2ee82350eda1b743b587310ec61adc04181d31ebe18841888313090a01b40a984ed083600ac40a80808057161c13581f3134d009e0138501027a009c01280e30036420c7b7876d0dba00ac8f18f5f08962d92015c9d301c6006c0d789fb064a0602013c0250066034c1178027247e478c2c28aa906d603fc118805d0055009606789e703a600940688adf01c646fc00d40259096112c01240d1803e01245ba40cfa4720792012c02514c9032e09a813b1451031e8f18c00803f007c164804915ea0ac450785e121ca25f200fc0430592012400f8a511e2e1d8c35b8b3722a226fa00fc2c9003e05342fe80c7053a0354065821701b6162c06780d081b70b2402480db1496430c4dc40db8a0e48b206ac2c9029a012400f80c7053a455459840c7a41e437c36c401f8592007c2f080c7099e483c2c586d90eca3fe42ae842f00d9031e18785e1045201b42ae877505e2438200fc01f018d033e10192ac81970c3c61e86371fd9031e024830f0bc2053430087750ec21db478c86dd01962ac425d80c7146d032e2f086010eda1b741878f1f0b1e1644520915b065a073c0e188dd0bc218043b186b702e626ec040401f8aba01b4214801e815f03cc0cf8080812f05bc00b866a80db025c036800d02fe04ca04bc097015e113406a409780da003406a809708fe035412d80cb00da0b64407812723ee013c53a80cf0b1616dc87583b1053a2a748678a9a819f0c3c15885e309f644a406887790ef61dfc10682070a361adc3ad86c50e761b7429c8f5b022a4434197833f02c6066c00140cb950e0b64057c00d00d9025e036800d044901b60368097015e0b24065858503b22982065c1d903c902be065806d0299025e093806d819e032c04b80cb019e035416c80db00da032c2ee82350eda1b743b587310ec23c64041880f153a2a1c4e78f5f0c42074c00283131536462405784e881b7033c11282d9154d01b603681a4819f032c28980cf059207644f1802302e6038c586883f046a1db436e876b0e621d8478c8083000a2bb458081d323120a9c19984e9062602ba067c0cb0a26038c07780230a02149c06782031fe2032c0b98b0d2382278a067c0cb0a2603bc576850105d2149a065caa501960b242c383028197071c55280cb00462fac0028be317fe12ec0fd40cb81c6091a04bc04901a9016e0218c15012e47dc02d40978086122c60a405b96d2266c5158261162617cc8a886b7059600a202cc51b0a324002021c25300b6053201dc02d003a0852015d10b06ea0dac14a400d801a00ec26e8023007602ec8fb800d08da17a495d848d09aa032c00e802b018a0064044814903c604a405387a90f361eb442381fe8077010c002803a8087123400681bf0372033c563804f04be0c9c93784ea8077003401182a48027010c009400d801a2b1c15682ab23ee12342f69173047e028c46290d50ba61754281825f08ea120492c803b0c7a0c1a01dd11b1e9e137c01590a2807306c490f400d8b7a00341db810500b100368fb8ac70b7a16dc2c58023001a39341d6824b04060c9c216925308e245b48af81c906a600ec01580cf00320f1c0f18129014e00e44238fe2807700342de83ad158e16dc8fb8e4d04960c9c92984ff0426108a006c5af001a16f48fb85af007614942e9852b0c0e120492c84af04f60432006cac700760034841850101f6181c179400d958e16f41a991f70b6e10240118097001a09cc2b485b1040602ec06580e10f16087c3d440979f8a06cc06d403b849e00ec128400d8b7a16dc204800d019e032c06d400d8bda47dc2db800d1f3a49640b08467024a062c6a485d8801b16f41b585ed24de0d841ef8ac70902174c22481210a4e057c1c28097108e00340948e211bbe38a412a8dcc81df05dc56e40e78a32)) (q (ReplayFast.packedGroup 6 0x3c2c28060816316942db40798b0e0022007c0cb016601e4073800f0162074c0f280c7025e03fc00a40e780f20794059800f0162032c07380bd83a6031a004c009017901c6004807080a7002402940118012004207bc00902d103be004826881d3002419040e780120dda072c009051d038e004885e81c3002443e40db80121ff206ac0091061034e00488f281a3002446540cf8012226a066c00913b9032e0048a568183002457d40b980122c62059c009179902c60048c42814b00245a940a180122aca043c0091589020e0048a9480f3002456a407580122b62030c009106901760048b8280af00245e840558012311a028c0091685012e0048a828093002452d4043801229ba020c00913e100ee0048a04806f00245184035826a0a5a013c0090046161c05e401f8ab601b200ac00905cd003e004802305cd002601b8009094e00dc01380830092010c23c81df1d12010c0ef804908f200dc004848503ce009c04182c9089e003c00f92730a5a08b473c8e751d2207a4110846900961a4c34b84711d3618cc7988e3f02fa0d6c00a8158803f003c02181df009211e401b8485004e020c03685fd00ba03a474c80511e01003e021804908f2003c00f803700121214485836d07b2077c036828b020608f402a401f806e009c0f381390181003e1a9804303be012423c80370012121402087690dee009c04182c900da003c296822d1cf239d474b81e908be08846fb869b1f4a011c378863b05fa0e841d18e9501e201d403c84710251003e01b800906da010c0ef804908f21214020876b0e62009c0418e75003e105c0078d8f09da09bc560401f806e121403683e5040a18b4066907305150026004801f004600ea004c01f006a0a04875842b05f60ab411f8233081e021c0044035806a00da00fc057003e015c29480a1006e121402b928f057207d403081fd22cd028677e803680af015c11a87630d6e00dc1b18371040612140ee81c906d60e0488a927300da102c2fd815d03be04bc11b80e9058e0b7a01ac48f0069010e2418037819600dc16480cf04063fc40594037819602841dc82130422080c0688043010602c42808019016600dc1308b710bba029416185c90c061d842608f190576006a052c0a10106010c7f58b70806f032c050830b06a600dc35e86bf0e2a1db40894037819602841dc820306160d4c0218083016600dc16185c9080d028606980a1046a1d8c35b80a5040602cc1c182c6814b032c06881512451028606580d30142140484180a50406034c05082350ec61c4435b80b301720d4c67140b9a13a032a052c12b06a60dbc63480b88143010c0508ab5184202cc02180a1046a1d8c35b80cb21aa080c02f82c68143034413082350ed61cc406a80a10b0a00a40028a2f1056006a050c23501a209843b587310142241405240d58196034413082350ec23c643b1871b0d6e02cc28090d504060b0c2e484ef0149034e02b80ca81a3008c06540cf82a200d2065c01f0092033c556823514561d8c33f8ba30166032c4cd40cf809245d478580b38086012406785dd016627ac589808522ea425c87a801b1ede47fc3b187110a120d0422940b3819e03440f28fdd0b0a008c531817301660292068c1af00af010c02b40cf8086033c7c981e4819f010c0248b370a02218456383c30092015c59b40b9a4be006a059cf6f0ed61cc43b1871b0e22061203ec1750035015e1fe80348093144c03e80490b0e02e40528057046a1db436e876b0e6219bc04182c90086241454b80b312a102e6289807d00ae012411a876d0dba1d8c33f8587151a27544a4832f066609e40b9813501a6382a059d0f322f237540ea831b01ee09e47d0816d035612e405c407d890600142c3801b009208d43b686dd0ec61c4435b867f010610048a684c50052298c4e882c70166072c03e83328197072c09a80e4817b02f459a40c7938e151c8bf40bd937a293c09a8bc50396152c56540a5800a006a03ec32b05b9017602e8e9107263a3a02ec399071a3a52020c235006900de2e185dd0bc20b0c5754035803e17f40f8802784ee007e0248027003e2d32013c043004d00ce1a79074804f007c0138b8b029a10f40198b7d1ede1dac39889ff03a63dac48284b7220e006a019c483004f010c0198b370066029c0198ae30066010c01387611e3200d48df8e3b0382075425b920902e500d657a8033808600cc01387630d6e1db436e803512de06f44a5916512f900d602180270eda1b743b086c10ec61adc01a802916d244348ad81631eb500d60218027002e1d8a019c043171626fc1218c16804f3dbc24e402585620c3c35c401b804a009c00d848b002100ae1aa806c804f00ac01b8027006600d4063823500ba1d8a019c035006500de00d802301a1009e00d807d0b0e2992012c01b004a01b42478041004e006c01b80ce80fb008c58f404180fa009c012806d0036012411a87630cfe02944f381cb091e01040658194814b009c012858700da006c87d848f155101f6012802700da006c5788a0b006a03445d782350ec614742478028804f01f4012806d092a006a012c025004e01f601a829e804f009c06781350036138403e80a501aa072c8e58291200a180c24490e50ec61dac15982b50cfe19bc0b58111034e02f40c640d58036008c5d740a5804e033c09a8049046a) (ReplayFast.packedGroup 6 0xc3c035910d008a00c40d486d70db21adc37a91ef1eb6083402b851f011201b40788165016d006600380010562163c2c8800b1e8a145c00c400b800e00041588057002a00a40158061228d001e2c3800080071014485834b0711000600780010b1616345e1897d23f2013c00a8029027607fc03e4001801e0c3c00082b10b1e16442f180470a6a0864005910d000e3d4c3a091ef1eb60824026886f065a1b5c33f805b0352046494c8d8b011e000c33b8661087210ec0bc865d028208ac04f90d080b7430c8d08015145501360008047000e3d4c4dd40078bc616442c7800100d214d410c800b221a14dc298830f05621b643bd832f065a38ec0cf82a1013a001c79886e504d609b416186bb0d6a1bdc2e58119011e4a0c3a88f63012602d403f84370876025402680aa80170c3c0054047861e0ac47a2800b8d861b1435b86d922c90006000800f151d000615885910bc60c3c02380670002002c05682d31f8e1b1410786d90d1e4a941964047861e0ac42c785910bc601ac7a2910d0a6a08642988537008a06a401886d70db21adc3ad86f5058a47bc08a8047041e1a2c02b865f011a02446c5805b067601b2018c32f00620cb2022c04510de00c60cd803080d718dc362877f0db2184c19780af0659006627d82b1061e178c00c82cf0a86067c36386c50e721b6429e832d00d600c202ac24500a901d611c805480e308fc02a406194be04ec4a040518076077a01bc055006e161c028803b14f5014602a8587006e24fc53981d514ba272c030829d06661b5c28e801500a1018602a84e10b0e00dc539893f03aa144c0ad800914fe077c818804f003e007474d405d861e0ac48c38e3b0a863964022820b0ef2086c0cd80f30d6e3d6c7fa92992549015602a805c80bf00d4516400982fe002202ec6090011013e027800880af123400440558bda0022008c51b0021014e01a8a2a80a300d44fc404b806a24b2024c3eb09d9009601a89e4801b0054004800d187e0984015817323ee2e1415889b704c205cc01291468087124400440358012010c01a800f23ee2da2021c035001200a40218049218600340164049801200344cd404380120034589403b8916002201ac009006a122c130403785ea002201ac0350052001458d805f017a2ad201ac00923ee00a40e985130052161c80d8a77003a0112019d1f7001100be0388020804f00ac8a3402581fa05ca011c05104f9008609d8096802314647f1400f801a00260108027000a003c0118009004a161c06680750106430c00840258046028a007c0150042009c00780530076017405280bd0095003e00a80e5004200147ad86b70dae00d4007804900ae02f402a400f802a00140178f5b0d6e1b5c01a86b51e3217942c385850012003c0198024806b033403a80831562021a019cf5b0d7a1c5422b858706a61614004909d001d00be01b80a1005202f41304027802a039400a8021004e001403a80830142033400881cb005e008c004851d0dae07ac199402f8022072c05080d5010e005c33586d70e5a05ac0eb8f631baa46a484481a706220fc40404027804e00540a380f703be161c00485851bee1084007402580fa00bc25b843e80330ac42f28188802b121c00284830066002401a80150a36161c0108083009601d40438019004900d6241848700660054180403386d642741174015802a0dc400a91150286005420e822e802b121c2418485004200d409782b700f20aa403d803301d2005422381df01323a42019c087002203a406685fb087a00cc15b800903be005428f84471c1649cc335872d1ce605bc03b83b4806b121c0048587090e001403a84830086021c03080cd01d2005424c843d017e121c00882cd01ba05c401a81f900fa1a1425b873509cd028e00485870095026e4b7801f12e10266077801f0011006e017801a812b0e2c1ab406d874601b2044c3a100d901fe1d2806c80ef0e540364071873601b202dc07700d901461cf806c80830e64036403f873a01b200dc4b1003500be1e9801a805b016c60b400380ce000a010c00500a2008406080430b0e00240118173003a035c00d817300421404020813d213a02e41a98f611ed5008600785850085007625b84bb00f9006606681d3010500162f9801908fa00142ea85bd003a091412086090a4e005200ec1f700324aec2de801d021e0a6a00ec0190b7a0ab414e803f04a600142eb80c7057e0af400e8609049a008403881bb019202cc0674021844e02ec0a5401d803211f42de80050baa028c00a80190b7a00142ea80a308fa07dc01f801d091a01b413880ca803b001400c85bd0baa028c15692bb007e480c0a7801d0c3e0c8c24680f4803b11a40a74005803211f40028289257616f400e809501360f9200ec2ad08e6007419180c2800b00642de82ad0042006423e80a9000a4aec03f401d8c3600bc30f401984a6006401f80b10be6480c0ce82bd003a0c8c26d83c4803b00fc0ce802d0639006617580df063a00641db8088803302640758d870032031404d81f703c2007414e85b30166033c2438847028a37dc7038e2b1c4a15b413a40cf8012161c03040b383ee003405d80e301a6033c07080d121ae036a00ecd87003a00b41258215001a02ca065c27f0515031e7c3819c816300fc788889d0b9a143c0ce403f8476361c058803f0167))) (q (q (ReplayFast.packedGroup 4 0x9401d8bb702760ac43968147141e077c23c914700160ed2017c0150066003c0178b4d003e2da44b780170dae1cb44ff81cb06660a742de841721e60a045be402f8b0e001401980371509009600082d0803f005400f80a7007605cc0ea8057004a077c0a3802f1bee008c01f80410091008e0ea8459240a1c44011402f802a0094053800f22ea04dc2c389c8803f297c007858715e9006e00a8035146500660ea802f21e5004e00a804a801701046fb4003806a28ba000c019006600040078003006e2b8a001c00f006600040ad80010066162c007800b0b1e1644296860b009e16d42db8003053a0aac02a807500263afc3068063065a487c31e80390dae065c35b801b0a6214bc04d8e4102ce39da00dc065068e03b4045808d1f2a18ec01e82c700e6383c721400b8002162c005803300322b6c00785b7169a29cc0388075003e082c75085371d59002e00c80010a5a162c019924b000616d2000c58b23f2002c000800f15ea16340f282c90a5a182c2c5801f009e02142da85b700060aac02a80751d7e1834031921f007218f40db81290036010c0a3400b8002182c2c580850b6a105c005401b82e612ec00d40198b1647e2005c30f007601bc0b940018002002a003c01500ae00ac0144001803214dc2988069000e00042c785910bc6) (ReplayFast.packedGroup 3 0x5400f8a4503de267c0a38df6800f005400580290002007c0068a11006604fc0038b4e801b007c00a8009006605542c18b51000f0ac400a8029000e451a005c001178200240da4001805e007c0008013002a00a40028025003500060058057005e007c00680170002002c00f802f0b0e00ec4a089490b0629344a6801d00b9005e0058587000a25440058057005e007c006c13b0562009a005c0570016005400f802f000a003c4df897d000246ec3bc86b722ea3d6a005c015005e003c00f800b00520094016400b803e00bc1588005001e04ec0058bc7007600348a380170e5a0062005c01f002e0054007801f005e)) (q (ReplayFast.packedGroup 2 0x1401d800b10f61adc36b800d0012313491d8c3a801b47348ad8c50801700045c3800902b5000e001803b03be0054000805f003e03640a38387002237da001c03b002a002400585830005002e003800900a2007c015800b0b06016400a8a45133e008c49b400b8b06007c005813f002a051c13f8df68017) (ReplayFast.packedGroup 1 0x15c00780150002000c01d8a4100a2001c00f805322ea24cc0a38479004237dc01f8022800300cc00a800300a6007c09f8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28070 : (runProg 6 (evenMask 217) (s28070,get4 s28070 0) p28070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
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
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h107 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s28070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4191 u86 86) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R Z4961 u78 78),Z859,Z859⟩,⟨Z1998,Z5762,Z1998,Z1998⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7105 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4422 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5218 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2241 107),Z6740,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3454,(R Z7442 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z365 71),Z4690,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 (R u93 Z1479 93) 94),(R Z5355 u90 90),(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,⟨(R u121 Z2538 121),Z6821,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3668,(R Z7801 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4834 u76 76) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1797,Z5490,Z1797,Z1797⟩,⟨(R Z2771 u125 125),Z6925,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4231 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z4997 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5785,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7156 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z268,Z4474,Z268,Z268⟩,⟨Z1196,(R Z5253 u86 86),Z1196,Z1196⟩,⟨(R (R Z2319 u46 46) u61 61),Z6759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,(R Z7499 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),Z4732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1594 93),(R Z5393 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2584 u58 58),(R (R Z6846 u28 28) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3741⟩,⟨⟨(R u7 Z716 7),(R Z4866 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1839 u44 44),(R Z5610 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2854 120),Z6975,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R Z5036 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2117 121),Z5846,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z7220,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),Z4567,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1296,(R Z5292 u86 86),Z1296,Z1296⟩,⟨(R Z2423 u43 43),Z6780,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3572,(R Z7616 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z462,(R (R (R Z4771 u76 76) u86 86) u96 96),Z462,Z462⟩,⟨(R u65 Z1689 65),(R Z5414 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6867 u116 116),Z2652,Z2652⟩,Z3795⟩,⟨⟨Z758,(R Z4896 u76 76),Z758,Z758⟩,⟨(R Z1893 u38 38),(R Z5638 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4312 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5196 u86 86) u90 90),Z1077,Z1077⟩,⟨(R (R Z2187 u110 110) u122 122),Z6717,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z333 71),Z4651,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5320 u90 90),Z1379,Z1379⟩,⟨Z2454,Z6803,Z2454,Z2454⟩,⟨Z3632,(R (R Z7739 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u102 Z1744 102),Z5452,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6892,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3858⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4939 u78 78) u90 90) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5683,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7068,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4202 u86 86) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R (R Z4981 u78 78) u96 96),Z881,Z881⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7120,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4432 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R (R Z5237 u86 86) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6745,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3471,(R (R Z7451 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z369 71),Z4702,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,(R Z5359 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6826,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7825 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z657,(R Z4841 u76 76),Z657,Z657⟩,⟨Z1814,Z5495,Z1814,Z1814⟩,⟨(R (R u54 (R Z2795 u38 38) 54) u56 56),Z6938,(R (R u54 (R Z2795 u38 38) 54) u56 56),(R (R u54 (R Z2795 u38 38) 54) u56 56)⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4236 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R Z5013 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5821,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3322,(R Z7170 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4489,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5269 u86 86),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2334,Z6765,Z2334,Z2334⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4738 u76 76) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u96 96),(R Z5398 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6851,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z4878 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1845,(R Z5615 u96 96),Z1845,Z1845⟩,⟨(R u120 Z2858 120),(R Z6990 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4283 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5041 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5853,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),Z4583,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5298 u86 86),Z1341,Z1341⟩,⟨(R u107 Z2428 107),Z6784,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3579,(R Z7641 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4777 u76 76) u86 86),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5435 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6872 u116 116),Z2658,Z2658⟩,Z3817⟩,⟨⟨Z769,(R (R (R Z4921 u78 78) u86 86) u90 90),Z769,Z769⟩,⟨(R u102 Z1898 102),(R Z5645 u96 96),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2947 57),Z7047,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5202 u86 86) u90 90),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6721 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z337 7),Z4656,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5325 u90 90),Z1388,Z1388⟩,⟨(R (R Z2478 u46 46) u64 64),Z6807,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z7749 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z557,(R (R Z4800 u76 76) u96 96),Z557,Z557⟩,⟨(R u102 Z1751 102),Z5467,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u54 Z2722 54),Z6896,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R (R Z4945 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5688,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z3045 121),(R Z7072 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4215 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R Z4986 u78 78) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2021 71),Z5773,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5242 u86 86) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2280 108),Z6751,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3498,(R Z7466 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),Z4707,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1562,(R Z5375 u90 90),Z1562,Z1562⟩,⟨Z2556,Z6833,Z2556,Z2556⟩,Z3708⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4845 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1822,(R Z5588 u96 96),Z1822,Z1822⟩,⟨Z2843,Z6947,Z2843,Z2843⟩,(R (R Z3984 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4245 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5019 u78 78),Z969,Z969⟩,⟨(R u120 Z2075 120),Z5827,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z305 7),Z4495,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5273 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z446,(R (R Z4744 u76 76) u78 78),Z446,Z446⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5403 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2620,Z6857,Z2620,Z2620⟩,Z3762⟩,⟨⟨(R u71 Z739 71),(R Z4884 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1853 108),(R Z5628 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2877,(R Z6998 u28 28),Z2877,Z2877⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4291 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5046 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5859,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3382,(R Z7276 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),Z4635,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5305 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,Z6788,Z2435,Z2435⟩,⟨Z3612,Z7673,Z3612,Z3612⟩⟩,⟨⟨Z499,(R (R Z4783 u76 76) u86 86),Z499,Z499⟩,⟨Z1706,(R Z5439 u96 96),Z1706,Z1706⟩,⟨(R Z2662 u116 116),Z6884,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3823⟩,⟨⟨Z773,(R (R Z4927 u78 78) u86 86),Z773,Z773⟩,⟨(R u102 Z1903 102),(R Z5652 u96 96),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4343,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5207 u86 86) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6728,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3439,(R Z7390 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R (R Z5344 u90 90) u96 96),Z1392,Z1392⟩,⟨(R u108 Z2487 108),Z6811,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3651,(R (R Z7761 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z599,(R Z4808 u76 76),Z599,Z599⟩,⟨Z1758,Z5472,Z1758,Z1758⟩,⟨Z2757,Z6905,Z2757,Z2757⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R (R Z4950 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z5694,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),Z7076,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z4992 u78 78),Z932,Z932⟩,⟨Z2035,Z5779,Z2035,Z2035⟩,⟨Z3257,(R Z7150 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4463 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5248 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6755,Z2295,Z2295⟩,⟨Z3505,(R Z7481 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z402 1),Z4718,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1579 u29 29),(R Z5380 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u54 Z2572 54),(R Z6840 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R Z4861 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R Z5593 u96 96),Z1830,Z1830⟩,⟨(R Z2850 u56 56),Z6958,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4262 u90 90) u96 96),Z35,Z35⟩,⟨(R u84 Z1001 84),(R Z5031 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2091 57),Z5837,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,(R Z7192 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z310 7),Z4508,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),(R Z5286 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2403,Z6774,Z2403,Z2403⟩,⟨Z3566,Z7598,Z3566,Z3566⟩⟩,⟨⟨Z455,(R (R Z4749 u76 76) u78 78),Z455,Z455⟩,⟨(R u1 Z1666 1),(R Z5408 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,Z6862,Z2634,Z2634⟩,Z3784⟩,⟨⟨(R u71 Z746 71),(R Z4889 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1867 u116 116),(R Z5633 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7017,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4298 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1060 93),(R Z5053 u78 78),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6713,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),Z4646,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5312 u86 86),Z1372,Z1372⟩,⟨Z2443,Z6794,Z2443,Z2443⟩,⟨Z3616,(R Z7716 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4789 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1735 u38 38),Z5447,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,Z3833⟩,⟨⟨Z780,(R (R Z4932 u78 78) u86 86),Z780,Z780⟩,⟨(R u102 Z1951 102),Z5668,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7061,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4352,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5214 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),Z6733,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3446,(R Z7421 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z361 71),Z4676,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 (R u93 Z1474 93) 94),(R (R Z5348 u90 90) u96 96),(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,⟨Z2507,(R Z6816 u116 116),Z2507,Z2507⟩,⟨Z3661,(R Z7785 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4830 u76 76) u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),Z6920,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R Z4956 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z5701,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7083,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4114 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4192 u86 86) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z4962 u78 78),Z864,Z864⟩,⟨(R u71 Z2007 71),Z5764,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7107,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4424 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1146 7),(R Z5220 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6741,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3456,(R Z7446 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),Z4691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z5356 u90 90),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R u121 Z2541 121),Z6822,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7810 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4836 u76 76) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 Z1799 107),Z5492,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6926,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4232 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z4998 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2055 u56 56),Z5817,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3317,Z7157,Z3317,Z3317⟩⟩,⟨⟨(R Z269 u38 38),Z4476,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1203 u20 20),(R Z5254 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7506,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1595 93),(R Z5395 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2596,(R Z6847 u28 28),Z2596,Z2596⟩,Z3752⟩,⟨⟨(R u7 Z719 7),(R Z4867 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1842 u44 44),(R Z5611 u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2855 120),Z6976,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4268 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5037 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2119 121),Z5848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7225 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5294 u86 86),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2425,Z6781,Z2425,Z2425⟩,⟨Z3574,(R Z7625 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4772 u76 76) u86 86),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5417 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6868,Z2655,Z2655⟩,Z3799⟩,⟨⟨Z761,(R Z4897 u76 76),Z761,Z761⟩,⟨(R Z1894 u38 38),(R Z5639 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),Z7041,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4318 u96 96),Z88,Z88⟩,⟨Z1079,(R (R Z5198 u86 86) u90 90),Z1079,Z1079⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6718,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨Z1384,(R Z5321 u90 90),Z1384,Z1384⟩,⟨Z2463,(R Z6804 u116 116),Z2463,Z2463⟩,⟨Z3633,(R Z7741 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z547,(R (R Z4795 u76 76) u90 90),Z547,Z547⟩,⟨Z1746,Z5453,Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u56 56),Z6893,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3859⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4940 u78 78) u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5685,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z3029 57),Z7069,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4203 u86 86) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R (R Z4983 u78 78) u96 96),Z882,Z882⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,Z7121,Z3211,Z3211⟩⟩,⟨⟨Z194,(R Z4439 u96 96),Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5239 u86 86) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6746 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3488,Z7454,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z370 71),Z4703,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1558,(R Z5361 u90 90),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6828,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7830 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z663,(R Z4842 u76 76),Z663,Z663⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨Z2825,Z6939,Z2825,Z2825⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4237 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z5015 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5822,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3323,(R Z7172 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z302 7),Z4490,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5270 u86 86),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2336,Z6766,Z2336,Z2336⟩,⟨Z3546,Z7547,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4739 u76 76) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,(R Z5399 u90 90),Z1614,Z1614⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6853,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3758⟩,⟨⟨(R u7 Z725 7),(R Z4881 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1846 108),(R Z5616 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2859 120),(R Z6992 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5042 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7265,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z321 71),Z4584,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5301 u86 86),Z1358,Z1358⟩,⟨Z2430,Z6785,Z2430,Z2430⟩,⟨Z3608,(R Z7645 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4778 u76 76) u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5436 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z6876 u116 116),Z2659,Z2659⟩,Z3818⟩,⟨⟨Z770,(R (R Z4922 u78 78) u86 86),Z770,Z770⟩,⟨(R u102 Z1899 102),(R Z5646 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7050,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4324,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z5203 u86 86) u90 90),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6724,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3433,Z7347,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z338 7),Z4659,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R Z5326 u90 90),Z1389,Z1389⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6808 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3645,(R (R Z7752 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4801 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u102 Z1755 102),Z5468,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u54 Z2729 54),Z6898,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3863⟩,⟨⟨(R u1 Z817 1),(R (R Z4946 u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,Z5691,Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z7073,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4216 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R (R Z4987 u78 78) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2022 71),Z5775,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7138,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5243 u86 86) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2282 108),Z6752,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3500,Z7469,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z392 1),Z4714,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1563,(R Z5376 u90 90),Z1563,Z1563⟩,⟨Z2560,Z6834,Z2560,Z2560⟩,Z3710⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4847 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,(R Z5590 u96 96),Z1824,Z1824⟩,⟨(R Z2847 u56 56),Z6950,(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4247 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z5020 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u120 Z2076 120),Z5831,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3334,Z7182,Z3334,Z3334⟩⟩,⟨⟨(R u7 Z306 7),Z4496,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z5275 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6770,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3551,(R Z7590 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z450,(R (R Z4745 u76 76) u78 78),Z450,Z450⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5404 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6858,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z4885 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1857,(R Z5630 u96 96),Z1857,Z1857⟩,⟨(R u120 Z2914 120),(R (R Z6999 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4292 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u29 29),(R Z5047 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5864,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3384,(R Z7285 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),Z4643,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R Z5306 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,Z6790,Z2437,Z2437⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z514,(R (R Z4784 u76 76) u90 90),Z514,Z514⟩,⟨Z1712,(R Z5441 u96 96),Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6885,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3824⟩,⟨⟨Z774,(R (R Z4929 u78 78) u86 86),Z774,Z774⟩,⟨(R u102 Z1905 102),Z5665,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4347,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5209 u86 86) u96 96),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6729 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3441,Z7404,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R (R Z5345 u90 90) u96 96),Z1393,Z1393⟩,⟨Z2489,Z6812,Z2489,Z2489⟩,⟨Z3653,(R (R Z7768 u28 28) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R Z620 u29 29),(R Z4809 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1762,Z5481,Z1762,Z1762⟩,⟨Z2758,Z6910,Z2758,Z2758⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R (R Z4951 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z5696,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7077,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4104 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4227 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z4994 u78 78),Z935,Z935⟩,⟨Z2048,Z5781,Z2048,Z2048⟩,⟨(R (R Z3258 u125 125) u128 128),Z7152,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5250 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,Z6756,Z2310,Z2310⟩,⟨Z3506,(R Z7486 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1590 93),(R Z5381 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u54 Z2573 54),(R Z6841 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R Z4862 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R Z5594 u96 96),Z1831,Z1831⟩,⟨Z2851,Z6971,Z2851,Z2851⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4263 u90 90) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5032 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z312 7),Z4510,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),(R Z5288 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6776,Z2404,Z2404⟩,⟨Z3568,(R Z7603 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z456,(R (R Z4750 u76 76) u78 78),Z456,Z456⟩,⟨(R u1 Z1668 1),(R Z5410 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z6863,Z2635,Z2635⟩,Z3787⟩,⟨⟨(R u71 Z748 71),(R Z4890 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z5634 u96 96),Z1871,Z1871⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7025 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4300 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1064 93),(R Z5056 u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z2164 108),Z6714,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),Z4648,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z5314 u90 90) u96 96),Z1373,Z1373⟩,⟨(R u107 Z2444 107),Z6795,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3618,(R Z7721 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z531,(R (R Z4791 u76 76) u90 90),Z531,Z531⟩,⟨(R Z1737 u38 38),Z5448,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,Z3835⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z4933 u78 78) u86 86),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u102 Z1954 102),Z5671,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3018,Z7062,Z3018,Z3018⟩,(R (R Z4071 u78 78) u96 96)⟩⟩,⟨⟨⟨Z163,Z4362,Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z5215 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2233 107),Z6735,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3449,Z7427,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z362 71),Z4679,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R Z5350 u90 90) u96 96),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R u57 Z2509 57),Z6817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7789 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4831 u76 76) u96 96),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1789 u43 43),Z5487,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6922 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R u65 Z853 65),(R Z4958 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z5703,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7084,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4115 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4195 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R Z4964 u78 78),Z869,Z869⟩,⟨(R u71 Z2010 71),Z5766,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7112,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4430 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),(R Z5221 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6742,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3458,(R Z7447 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z367 71),Z4695,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1487 93),(R Z5357 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2542 121),Z6823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3680,(R Z7815 u116 116),Z3680,Z3680⟩⟩,⟨⟨Z653,(R (R Z4837 u76 76) u96 96),Z653,Z653⟩,⟨(R u107 Z1805 107),Z5493,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6934,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4234 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5000 u78 78),Z943,Z943⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5818,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3318,(R Z7161 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z270 u38 38),Z4482,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5256 u86 86),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2321 u61 61),(R Z6762 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,(R Z7510 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1597,(R Z5396 u90 90),Z1597,Z1597⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6849,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z4876 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1843 u44 44),(R Z5612 u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2856 120),Z6977,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5038 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5849,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),Z4571,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5296 u86 86),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u43 43),Z6782,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3575,(R Z7630 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4774 u76 76) u86 86),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),(R Z5431 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6869,Z2656,Z2656⟩,Z3800⟩,⟨⟨Z764,(R Z4899 u76 76),Z764,Z764⟩,⟨(R Z1895 u38 38),(R Z5641 u96 96),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5200 u86 86) u90 90),Z1082,Z1082⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6719,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z335 7),Z4654,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R Z5322 u90 90),Z1386,Z1386⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6805,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3635,(R Z7743 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z548,(R (R Z4797 u76 76) u90 90),Z548,Z548⟩,⟨(R u102 Z1749 102),Z5465,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6894,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3860⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z4942 u78 78) u90 90),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5686,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z3031 57),Z7070,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4204 u86 86) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4984 u78 78) u96 96),Z884,Z884⟩,⟨(R u71 Z2018 71),Z5770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z7126 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5240 u86 86) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6748,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3489,(R Z7459 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z386,Z4704,Z386,Z386⟩,⟨Z1559,(R Z5362 u90 90),Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6831,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3694,Z7831,Z3694,Z3694⟩⟩,⟨⟨(R Z673 u30 30),(R Z4843 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨Z2836,Z6940,Z2836,Z2836⟩,(R (R Z3982 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4239 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5016 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5824,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3326,Z7173,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z303 7),Z4491,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5271 u86 86),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6767,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3547,(R Z7550 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z436,(R (R Z4741 u76 76) u78 78),Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6854 u116 116),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u71 Z733 71),(R Z4882 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1849 108),(R Z5625 u96 96),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2860 120),(R Z6994 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨Z61,(R Z4286 u90 90),Z61,Z61⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5043 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2128 121),Z5856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7270 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z322 71),Z4627,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R Z5302 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2433 107),Z6786,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3609,(R (R Z7650 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4780 u76 76) u86 86),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5437 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z6881 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3821⟩,⟨⟨Z771,(R (R (R Z4924 u78 78) u86 86) u96 96),Z771,Z771⟩,⟨(R u102 Z1900 102),(R Z5648 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2955 121),(R Z7051 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4055 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4330,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1092 54),(R (R Z5204 u86 86) u90 90),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6725,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3434,(R Z7356 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z339 7),Z4660,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R (R Z5340 u90 90) u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6809,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4803 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u102 Z1756 102),Z5469,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2735,(R Z6899 u116 116),Z2735,Z2735⟩,Z3864⟩,⟨⟨(R u1 Z823 1),(R (R Z4947 u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z5692,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7074,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4221 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4989 u78 78) u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3254,(R Z7143 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4452 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5245 u86 86) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2285 108),Z6753,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3501,(R Z7472 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z396 1),Z4715,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1574 u29 29),(R Z5377 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u54 Z2567 54),(R Z6837 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3713⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4848 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1825,(R Z5591 u96 96),Z1825,Z1825⟩,⟨(R Z2848 u56 56),Z6953,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4248 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z5029 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨Z3337,Z7185,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z308 7),Z4498,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R Z5276 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2347 u125 125),Z6772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3563,(R (R Z7595 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z452,(R (R Z4746 u76 76) u78 78),Z452,Z452⟩,⟨Z1659,(R Z5406 u90 90),Z1659,Z1659⟩,⟨Z2626,Z6860,Z2626,Z2626⟩,Z3764⟩,⟨⟨(R u71 Z742 71),(R Z4887 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1859 108),(R Z5631 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7000 u28 28),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4294 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5049 u78 78),Z1046,Z1046⟩,⟨(R (R Z2160 u44 44) u58 58),Z5865,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3385,(R Z7290 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),Z4644,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),(R Z5308 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2439 107),(R Z6791 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4786 u76 76) u90 90) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1726,Z5444,Z1726,Z1726⟩,⟨(R Z2664 u116 116),Z6886,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3825⟩,⟨⟨Z777,(R (R Z4930 u78 78) u86 86),Z777,Z777⟩,⟨Z1914,Z5666,Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,Z4349,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5210 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2226 107),Z6731,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3443,(R Z7409 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),Z4674,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1429 84),(R (R Z5346 u90 90) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2498 108),Z6813,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3654,(R Z7774 u116 116),Z3654,Z3654⟩⟩,⟨⟨Z621,(R (R Z4826 u76 76) u96 96),Z621,Z621⟩,⟨Z1771,Z5482,Z1771,Z1771⟩,⟨Z2761,(R Z6915 u116 116),Z2761,Z2761⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R (R Z4953 u78 78) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z5697,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),Z7079,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4107 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4228 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z4995 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2052 u38 38),Z5782,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7153,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z247,(R Z4466 u96 96),Z247,Z247⟩,⟨Z1182,(R Z5251 u86 86),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z6757,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z7488 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1591 93),(R Z5390 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2576,(R Z6842 u28 28),Z2576,Z2576⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R Z4863 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,(R Z5596 u96 96),Z1834,Z1834⟩,⟨(R u120 Z2852 120),(R Z6972 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4264 u90 90) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z5034 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5839,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),Z4562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5290 u86 86),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2409,(R Z6777 u116 116),Z2409,Z2409⟩,⟨Z3569,(R Z7610 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z457,(R (R (R Z4768 u76 76) u86 86) u90 90),Z457,Z457⟩,⟨(R u1 Z1672 1),(R Z5411 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6864,Z2637,Z2637⟩,Z3789⟩,⟨⟨(R u71 Z749 71),(R Z4892 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1883,(R Z5636 u96 96),Z1883,Z1883⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7037,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1067 93),(R (R Z5193 u86 86) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2171,Z6715,Z2171,Z2171⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),Z4649,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z5315 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2446 107),Z6799,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3619,(R Z7734 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4792 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨Z2674,Z6890,Z2674,Z2674⟩,Z3837⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4935 u78 78) u86 86),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u102 Z1957 102),Z5680,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3019 57),Z7063,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4364,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5216 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2234 107),(R Z6738 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3451,Z7428,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),Z4686,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R Z5351 u90 90) u96 96),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨(R u57 Z2518 57),Z6818,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨Z638,(R (R Z4832 u76 76) u96 96),Z638,Z638⟩,⟨(R Z1790 u43 43),Z5488,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6923,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3885⟩,⟨⟨(R u65 Z854 65),(R Z4959 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z5704,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7096,Z3071,Z3071⟩,(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4196 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R Z4979 u78 78) u96 96),Z873,Z873⟩,⟨(R u71 Z2012 71),Z5767,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3107 108),(R Z7116 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4431 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1149 7),(R (R Z5235 u86 86) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6743,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3470,(R Z7450 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z368 71),Z4696,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5358 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2544 121),Z6824,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R Z7817 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z654,(R Z4839 u76 76),Z654,Z654⟩,⟨(R u107 Z1808 107),Z5494,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6937,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4235 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z5001 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z2062 120),Z5819,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3319,(R Z7165 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u102 Z286 102),Z4486,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1206 u56 56),(R Z5257 u86 86),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,Z6764,Z2332,Z2332⟩,⟨Z3531,(R Z7520 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4736 u76 76) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1598,(R Z5397 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6850,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z4877 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1844 u44 44),(R Z5613 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2857 120),(R Z6980 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4276 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z5040 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5852,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3372,(R (R Z7255 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5297 u86 86),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u43 43),(R Z6783 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3577,Z7631,Z3577,Z3577⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4776 u76 76) u86 86),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5433 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6871,Z2657,Z2657⟩,Z3805⟩,⟨⟨Z768,(R Z4900 u76 76),Z768,Z768⟩,⟨Z1897,(R Z5642 u96 96),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z7046,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4320 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1086 54),(R (R Z5201 u86 86) u90 90),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6720,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3428,(R Z7333 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z336 7),Z4655,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1387,(R Z5323 u90 90),Z1387,Z1387⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6806,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3642,(R (R Z7746 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z551,(R (R Z4798 u76 76) u90 90),Z551,Z551⟩,⟨(R u102 Z1750 102),Z5466,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z6895,Z2719,Z2719⟩,Z3861⟩,⟨⟨Z811,(R (R Z4944 u78 78) u90 90),Z811,Z811⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5687,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3033 57),Z7071,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4205 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z4985 u78 78) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7130 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5241 u86 86) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2279 108),Z6749,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3491,Z7461,Z3491,Z3491⟩⟩,⟨⟨Z387,Z4706,Z387,Z387⟩,⟨Z1560,(R Z5374 u90 90),Z1560,Z1560⟩,⟨(R u121 Z2551 121),Z6832,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,(R Z7852 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4844 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1821,Z5502,Z1821,Z1821⟩,⟨Z2842,(R Z6944 u116 116),Z2842,Z2842⟩,(R (R Z3983 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5017 u78 78),Z958,Z958⟩,⟨(R u120 Z2073 120),Z5826,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3327,Z7176,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z304 7),Z4494,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5272 u86 86),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),Z6768,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3548,(R Z7559 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z440,(R (R Z4743 u76 76) u78 78),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5402 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6856,Z2619,Z2619⟩,Z3760⟩,⟨⟨(R u71 Z736 71),(R Z4883 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1851,(R Z5626 u96 96),Z1851,Z1851⟩,⟨Z2862,(R Z6995 u28 28),Z2862,Z2862⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4288 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5045 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),Z4631,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5303 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2434 107),Z6787,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3611,Z7667,Z3611,Z3611⟩⟩,⟨⟨Z493,(R (R Z4782 u76 76) u86 86),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5438 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z6883 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3822⟩,⟨⟨Z772,(R (R Z4925 u78 78) u86 86),Z772,Z772⟩,⟨(R u102 Z1902 102),(R Z5649 u96 96),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2956 121),Z7053,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4342,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1095 54),(R (R Z5206 u86 86) u90 90),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6726,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R (R Z5342 u90 90) u96 96),Z1391,Z1391⟩,⟨(R u108 Z2485 108),Z6810,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3649,(R (R Z7757 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4807 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u102 Z1757 102),Z5471,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2745 u61 61),Z6900,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z4948 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z5693,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7075,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4990 u78 78) u96 96),Z917,Z917⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨Z3255,Z7145,Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4455 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5246 u86 86) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6754 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3503,(R Z7477 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),Z4716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,(R Z5378 u90 90),Z1578,Z1578⟩,⟨Z2570,(R Z6839 u28 28),Z2570,Z2570⟩,Z3715⟩,⟨⟨Z705,(R Z4860 u76 76),Z705,Z705⟩,⟨Z1828,(R Z5592 u96 96),Z1828,Z1828⟩,⟨(R Z2849 u56 56),(R Z6957 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4251 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R Z5030 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2089 57),Z5834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,Z7189,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z309 7),Z4506,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5285 u86 86),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z453,(R (R Z4747 u76 76) u78 78),Z453,Z453⟩,⟨(R u1 Z1663 1),(R Z5407 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z6861 u116 116),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z4888 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1862 108),(R Z5632 u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7014 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R Z5052 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5871,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,Z7295,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),Z4645,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R Z5309 u86 86),Z1369,Z1369⟩,⟨(R u107 Z2440 107),Z6793,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3615,(R Z7710 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4787 u76 76) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1733 u38 38),Z5446,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2665,Z6887,Z2665,Z2665⟩,Z3830⟩,⟨⟨Z778,(R (R Z4931 u78 78) u86 86),Z778,Z778⟩,⟨Z1923,Z5667,Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨Z159,Z4350,Z159,Z159⟩,⟨(R u7 Z1135 7),(R Z5212 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2230 107),Z6732,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3445,Z7416,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),Z4675,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5347 u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6815,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3656,(R Z7780 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4828 u76 76) u96 96),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1787 u43 43),Z5483,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2764,Z6918,Z2764,Z2764⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z4954 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z5698,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7080 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4229 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z4996 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5784,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7155,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z261,(R Z4467 u96 96),Z261,Z261⟩,⟨Z1184,(R Z5252 u86 86),Z1184,Z1184⟩,⟨(R (R Z2318 u46 46) u61 61),Z6758,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),Z4731,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1592 93),(R Z5391 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u54 Z2579 54),(R Z6843 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R Z4864 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1837,(R Z5597 u96 96),Z1837,Z1837⟩,⟨(R u120 Z2853 120),Z6973,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4265 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R Z5035 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2115 121),Z5842,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R Z7200 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),Z4564,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5291 u86 86),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2411,Z6779,Z2411,Z2411⟩,⟨Z3570,Z7615,Z3570,Z3570⟩⟩,⟨⟨Z459,(R (R Z4769 u76 76) u86 86),Z459,Z459⟩,⟨(R u1 Z1674 1),(R Z5413 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z6866,Z2651,Z2651⟩,Z3793⟩,⟨⟨(R u71 Z751 71),(R Z4893 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,(R Z5637 u96 96),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z7038,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4308 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5195 u86 86) u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2177 108),Z6716,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5319 u90 90),Z1376,Z1376⟩,⟨Z2451,Z6800,Z2451,Z2451⟩,⟨Z3620,(R Z7735 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4793 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u102 Z1743 102),Z5450,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩,Z3854⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R (R Z4936 u78 78) u86 86),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨(R u102 Z1963 102),Z5681,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3020 57),(R Z7066 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4367,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5217 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2235 107),Z6739,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3452,Z7437,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 (R u93 Z1478 93) 94),(R Z5353 u90 90),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨(R u121 Z2535 121),(R Z6819 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,Z7800,Z3666,Z3666⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4833 u76 76) u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1791 u43 43),Z5489,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6924,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u65 Z856 65),(R Z4960 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z5707,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7100,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4189 u86 86) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28070 ok28070)
