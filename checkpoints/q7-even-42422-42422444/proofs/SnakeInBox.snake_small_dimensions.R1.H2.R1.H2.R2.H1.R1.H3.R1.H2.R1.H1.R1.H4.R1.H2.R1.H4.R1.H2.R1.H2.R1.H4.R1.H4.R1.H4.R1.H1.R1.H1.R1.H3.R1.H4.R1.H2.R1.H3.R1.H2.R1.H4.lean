import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s25565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053941278180196404) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 98963563511860) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 675614713043927048) (lf 972891882010476680) (lf 972891882010476680)) (lf 2023635)) (node (node (lf 221195) (lf 1053962166686400523) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1008911876493148224) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933443) (lf 909804095509102604) (lf 5704933443) (lf 5704933443)) (lf 3227925)) (node (node (lf 3422740499) (lf 8043645190834743672856) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 1053962166686498906) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 7305676347593705472022) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 828746454143238280) (lf 1053936877918912556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028256) (lf 134701985955872) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 828753601907441700) (lf 15772442787) (lf 15772442787)) (lf 3187075))) (node (node (node (lf 1597573) (lf 105562176651328) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 100062269702198) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463885) (lf 7674539163777948139528) (lf 15906463885) (lf 15906463885)) (lf 7986798647)) (node (node (lf 11610988677) (lf 9060532324) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 117654589980756) (lf 7449600047) (lf 7449600047)) (node (lf 5973385237) (lf 8191029990041315360788) (lf 5973385237) (lf 5973385237)) (lf 3244321)) (node (node (lf 46732801122309) (lf 8265105198911463276568) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 128650914381924) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 8191246163922941165590) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 10403094669) (lf 1008900881376870444) (lf 10403094669) (lf 10403094669)) (node (lf 5033746499) (lf 1103512761596231716) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1071957877524906022) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 774702707851493400))) (node (node (node (lf 2483134469) (lf 123154362794068) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 1008906378800791606) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (lf 17248821441)) (node (node (lf 1433739) (lf 128650914381835) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 128649974808660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881943) (lf 693636808134836246) (lf 122610110881943) (lf 122610110881943)) (lf 3326251)) (node (node (lf 84023517546408279848181766) (lf 83569729634328) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 1103490769484300296) (lf 12416639129) (lf 12416639129)) (node (lf 1008928926708908190) (lf 882795691481792544) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391845)) (node (node (lf 6375858207) (lf 864790090139303988) (lf 6375858207) (lf 6375858207)) (node (lf 1459221259480481796) (lf 1103500667773452336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211051) (lf 999907981276201030) (lf 7584211051) (lf 7584211051)) (lf 83571944325144))) (node (node (node (lf 319495) (lf 9060679764) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 105559827841088) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 8191246156226359771144) (lf 62128917192721) (lf 62128917192721)) (lf 3260681)) (node (node (lf 5435957257) (lf 8264952076524132401176) (lf 5435957257) (lf 5435957257)) (node (lf 1482931) (lf 117655261184086) (lf 1482931) (lf 1482931)) (node (lf 66526426882073) (lf 972859988789952534) (lf 66526426882073) (lf 66526426882073)) (lf 3359031)) (node (node (lf 48930482233367) (lf 810742498443296812) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592303) (lf 134702523645972) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 118759604551712) (lf 141302345490641) (lf 141302345490641)) (lf 3457393)) (node (node (lf 10625756967207516176400) (lf 963869283015376948) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13356277897) (lf 1103496271203270726) (lf 13356277897) (lf 13356277897)) (lf 131407344681134) (lf 1053936877918584843)))) (node (node (node (node (lf 155655) (lf 100064618512438) (lf 155655) (lf 155655)) (node (lf 55528357404677) (lf 1053941276905127988) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 6493929528659879837704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691)) (node (node (lf 1269899) (lf 119854821228555) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 105559962189888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 828753600296828940) (lf 6107586627) (lf 6107586627)) (lf 3227927)) (node (node (lf 12013707411) (lf 8633941001194523066392) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1053962167626055770) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489244826) (lf 855785094336987158) (lf 122060489244826) (lf 122060489244826)) (lf 3342663)) (node (node (lf 972878684850651272) (lf 8265105209906579554348) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197744825) (lf 134703462531104) (lf 141300197744825) (lf 141300197744825)) (node (lf 195719848542244) (lf 936849888569327652) (lf 195719848542244) (lf 195719848542244)) (lf 3383707))) (node (node (node (lf 1204363) (lf 1008911878707740736) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 100063611879478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906414733) (lf 855758700152094728) (lf 15906414733) (lf 15906414733)) (lf 206716307161176)) (node (node (lf 647185) (lf 7517011979) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1008926169741606996) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 101165002129428) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 10268876947) (lf 963853890657894424) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322647) (lf 128650914431082) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054815) (lf 747682203089240090) (lf 6376054815) (lf 6376054815)) (lf 3178841)) (node (node (lf 10335977612) (lf 94566053871660) (lf 10335977612) (lf 10335977612)) (node (lf 13356277955) (lf 1103489671985922086) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 8191327237512327004198) (lf 131407411765419) (lf 131407411765419)) (lf 83571944095768))) (node (node (node (lf 4630814725) (lf 6845792263) (lf 4630814725) (lf 4630814725)) (node (lf 1515685) (lf 100062404050998) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 6494019600652427411464) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 1695879) (lf 6715389545532692463640) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 7517028436) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 7305604289999667413014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457325)) (node (node (lf 118208171548823) (lf 1053925882802782232) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 1103503963624030216) (lf 12953526425) (lf 12953526425)) (node (lf 6510338137) (lf 101166210138144) (lf 6510338137) (lf 6510338137)) (lf 3359079)) (node (node (lf 12819095703) (lf 8633941016587685855284) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 134703463465030) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897103) (lf 972891881070067792) (lf 62129856897103) (lf 62129856897103)) (lf 810742494416699403))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 105561170018368) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771728) (lf 675616912067182604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195149)) (node (node (lf 9731940489) (lf 810731503327019032) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 1053959968065929302) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 828752501456273430) (lf 66526963769369) (lf 66526963769369)) (lf 3375425)) (node (node (lf 48929945329673) (lf 8264961094718503436332) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893667069982) (lf 1103478675795738646) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140752589668568) (lf 909831583300042784) (lf 140752589668568) (lf 140752589668568)) (lf 3391859)) (node (node (lf 3422855203) (lf 981883681524891700) (lf 3422855203) (lf 3422855203)) (node (lf 1777863) (lf 6051162634893771505672) (lf 1777863) (lf 1777863)) (lf 202317723713584) (lf 819754097288069172)))) (node (node (node (node (lf 286739) (lf 100064618643510) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 8043645207327418089526) (lf 11611185315) (lf 11611185315)) (node (lf 15772246211) (lf 7674521149379438624776) (lf 15772246211) (lf 15772246211)) (lf 991351)) (node (node (lf 9887652990688889487364) (lf 123154362843232) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 1053947873035337792) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 972878683977744396) (lf 14430134467) (lf 14430134467)) (lf 3490073)) (node (node (lf 14161207443) (lf 981868287690965016) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 123153356193888) (lf 34638307581975) (lf 34638307581975)) (node (lf 745557) (lf 936849887629803542) (lf 745557) (lf 745557)) (lf 3178833)) (node (node (lf 10404368998033136959498) (lf 963864886311043116) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231119024) (lf 134705073340448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 56631493189671) (lf 828759099599880230) (lf 56631493189671) (lf 56631493189671)) (lf 3506559))) (node (node (node (lf 1597587) (lf 1053947873035026439) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 963870382661222454) (lf 12282290339) (lf 12282290339)) (node (lf 129755929673868) (lf 972852292208558088) (lf 129755929673868) (lf 129755929673868)) (lf 2105589)) (node (node (lf 647215) (lf 128651921014886) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 119854284357716) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 972858889278324756) (lf 52232641470535) (lf 52232641470535)) (lf 3227943)) (node (node (lf 12147925125) (lf 8634058094784834912280) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 134699301470216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 936833390257373210) (lf 123710025195679) (lf 123710025195679)) (lf 3391835)) (node (node (lf 2214846487) (lf 94566053969964) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1103503965637296166) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458493610) (lf 8781541988576371720240) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 83569594793991))) (node (node (node (lf 11074117765) (lf 128649974677511) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 1053942375477198902) (lf 1515657) (lf 1515657)) (node (lf 16040730831) (lf 909828288926007304) (lf 16040730831) (lf 16040730831)) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 774702705502683160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 8053981268) (lf 12953460881) (lf 12953460881)) (node (lf 9076798002144061472918) (lf 747680004065984534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244337)) (node (node (lf 7896026202252887867526) (lf 1053925883742339096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12752142506) (lf 1103478675124649996) (lf 12752142506) (lf 12752142506)) (node (lf 53332690018337) (lf 936839987327189024) (lf 53332690018337) (lf 53332690018337)) (lf 3391851)) (node (node (lf 53330676293663) (lf 1008905279020630068) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736550504854511622) (lf 134705074077790) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449960551) (lf 1071978769453793374) (lf 7449960551) (lf 7449960551)) (lf 94563637493771))) (node (node (node (lf 9739988966106397196292) (lf 117656804786262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8634040102376557953088) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 7305586270103599759372) (lf 15101206735) (lf 15101206735)) (lf 3326221)) (node (node (lf 14026940553) (lf 8043600154838469885976) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 1008926170144309338) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 6494001593950499291158) (lf 123709622509721) (lf 123709622509721)) (lf 3522881)) (node (node (lf 10330573015638421454856) (lf 7896071249239915102252) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691372719) (lf 1103492969447112726) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 936856480001851424) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 3422904355) (lf 981883682867068980) (lf 3422904355) (lf 3422904355)) (node (lf 14027366537) (lf 6493920521460625080328) (lf 14027366537) (lf 14027366537)) (lf 974899) (lf 98961684070411)))) (node (node (node (node (lf 1106053) (lf 100064618741814) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 864791191529979958) (lf 12148056197) (lf 12148056197)) (node (lf 8634058124478159274122) (lf 693629111553441800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974951)) (node (node (lf 11611021453) (lf 1053965465221333003) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 105561170247744) (lf 3154468903) (lf 3154468903)) (node (lf 5704933445) (lf 6493929535256949604372) (lf 5704933445) (lf 5704933445)) (lf 3244315)) (node (node (lf 46732801122323) (lf 1053925882802634776) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 128649974825060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 8191210135125922136086) (lf 53332690034775) (lf 53332690034775)) (lf 3293521)) (node (node (lf 14698111123) (lf 8634058105779951190060) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 134702523777060) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 909828290939273254) (lf 1925227) (lf 1925227)) (lf 105562176487435))) (node (node (node (lf 1409359877) (lf 105562176946240) (lf 1409359877) (lf 1409359877)) (node (lf 1368229) (lf 981884781036519478) (lf 1368229) (lf 1368229)) (node (lf 5436465223) (lf 6493992579054663139336) (lf 5436465223) (lf 5436465223)) (lf 210014640652382)) (node (node (lf 1302673) (lf 8053899275) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 1053965465221333076) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 891813891221798932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162411)) (node (node (lf 30238650343447) (lf 1008889886260592664) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 1103478674856214536) (lf 12416639157) (lf 12416639157)) (node (lf 122610245099679) (lf 972878684917268506) (lf 122610245099679) (lf 122610245099679)) (lf 3318163)) (node (node (lf 4228112411) (lf 8264961099116549947444) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1103486374122078256) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 972885284000301124) (lf 15906726061) (lf 15906726061)) (lf 83572212678680))) (node (node (node (lf 7231862348606289805445) (lf 7516880903) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 100063612108854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1071957875511640072) (lf 14966972615) (lf 14966972615)) (lf 3383707)) (node (node (lf 3288473613) (lf 7084360455804573614104) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 1008923970986836054) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 882787994900365334) (lf 66526426882133) (lf 66526426882133)) (lf 3391797)) (node (node (lf 18143619768341) (lf 8043591158634331406380) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 134700106776596) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 936845484885409824) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 10625612834976808763408) (lf 98963563380788) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 963883583311200390) (lf 1103492972534120516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927727) (lf 8781623065464292442182) (lf 7449927727) (lf 7449927727)) (lf 94567060504620))) (node (node (node (lf 10268844169) (lf 119853479051275) (lf 10268844169) (lf 10268844169)) (node (lf 11068262641749675245580) (lf 8634058116775067467840) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 747674506507845644) (lf 15101206673) (lf 15101206673)) (lf 3260687)) (node (node (lf 1543675923) (lf 819738702581776408) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 119853613351002) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 7969741119849947774998) (lf 1794139) (lf 1794139)) (lf 3227973)) (node (node (lf 119307280507017) (lf 981879282807242796) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144030826654) (lf 1103473178505953306) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 999907975236206624) (lf 6913024035) (lf 6913024035)) (lf 3449251)) (node (node (lf 11476983971) (lf 1008905280094470196) (lf 11476983971) (lf 11476983971)) (node (lf 1777873) (lf 7969660047360073564168) (lf 1777873) (lf 1777873)) (lf 2023669) (lf 1008905281637974068))))) (node (node (node (node (node (lf 155653) (lf 98965107114036) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 98964100382772) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 352267) (lf 119855828041818) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8634085138372831739968) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 936825693675978764) (lf 6107619411) (lf 6107619411)) (lf 3277077)) (node (node (lf 3422773267) (lf 8265006119719660945432) (lf 3422773267) (lf 3422773267)) (node (lf 1098979476296319140) (lf 119854284456026) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765570287405265141786) (lf 7305703369191469744150) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227975)) (node (node (lf 972861642219094152) (lf 94565516869676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047604256) (lf 16443179040) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128658095751330) (lf 7969759141945038684196) (lf 128658095751330) (lf 128658095751330)) (lf 3219847))) (node (node (node (lf 1138823) (lf 105558753935371) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 100062403919926) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906513093) (lf 738665108095631368) (lf 15906513093) (lf 15906513093)) (lf 7986667575)) (node (node (lf 1417357) (lf 6845923339) (lf 1417357) (lf 1417357)) (node (lf 11879702699) (lf 1053959967663112276) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8781325800401094754324) (lf 48933972254741) (lf 48933972254741)) (lf 3277089)) (node (node (lf 10182836929063844724740) (lf 963853889852588056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 8053981284) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087631) (lf 8781587010278994346006) (lf 6376087631) (lf 6376087631)) (lf 3490133)) (node (node (lf 10335977612) (lf 8634085127377715462188) (lf 10335977612) (lf 10335977612)) (node (lf 5570617411) (lf 1103478676869480486) (lf 5570617411) (lf 5570617411)) (node (lf 1630361895557480490) (lf 8191210143922015158310) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731504870522904))) (node (node (node (lf 4630618117) (lf 9060515924) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 1008906378935009334) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (lf 17248813248)) (node (node (lf 1695883) (lf 9060679792) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 7517012052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441649815) (lf 6125012669280108625942) (lf 119311441649815) (lf 119311441649815)) (lf 3375405)) (node (node (lf 84023517546408279781031942) (lf 1053925882802765848) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 1103492968507588616) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926440472734) (lf 891802890870751264) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424613)) (node (node (lf 10671579287) (lf 7896071253637961613364) (lf 10671579287) (lf 10671579287)) (node (lf 1614019) (lf 1103503966308384816) (lf 1614019) (lf 1614019)) (node (lf 62129856929871) (lf 936859785516154954) (lf 62129856929871) (lf 62129856929871)) (lf 83571944390680))) (node (node (node (lf 581639) (lf 8053751819) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 105559962058816) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791076880) (lf 8781541966586139164680) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3293449)) (node (node (lf 3288604689) (lf 810731502521712664) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 117655798054998) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 999881586956828694) (lf 66526963769429) (lf 66526963769429)) (lf 3522871)) (node (node (lf 48929945346057) (lf 819749695819005996) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 134700240994326) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 122058139484192) (lf 141302345441489) (lf 141302345441489)) (lf 3482023)) (node (node (lf 1335331) (lf 963869283820683316) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 1103496271471706186) (lf 14564335815) (lf 14564335815)) (lf 16040706222) (lf 94567060602924)))) (node (node (node (node (lf 155659) (lf 963870384875814966) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 98964100481076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698537163) (lf 828744803935240200) (lf 14698537163) (lf 14698537163)) (lf 1108019663920054450)) (node (node (lf 1400971) (lf 119856096542810) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 1053947873035321408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 828755799320117260) (lf 6107586579) (lf 6107586579)) (lf 3277079)) (node (node (lf 14161191059) (lf 864774698855563288) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 119854821408858) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122060489179290) (lf 882806692101259286) (lf 122060489179290) (lf 122060489179290)) (lf 3162443)) (node (node (lf 1269787) (lf 963864884968865836) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 134703730999328) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603336999258325028) (lf 972878685588357156) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408255))) (node (node (node (lf 1335435) (lf 105559827677195) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 8043744286519220420662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129756332376260) (lf 882780298318970888) (lf 129756332376260) (lf 129756332376260)) (lf 25233924214)) (node (node (lf 385031) (lf 9060679780) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 119853479051348) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 882786895388737556) (lf 52232775721031) (lf 52232775721031)) (lf 3227941)) (node (node (lf 12147925139) (lf 963853891194765336) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1103458883646619656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 101165404782618) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211609)) (node (node (lf 1212556) (lf 94566053888044) (lf 1212556) (lf 1212556)) (node (lf 13624713411) (lf 1103492970520854566) (lf 13624713411) (lf 13624713411)) (node (lf 129207851638955) (lf 7969786166841337839658) (lf 129207851638955) (lf 129207851638955)) (lf 963853892201398296))) (node (node (node (lf 9463472261) (lf 9060532308) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 1053942375477182518) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 7969786148149640167432) (lf 14027448523) (lf 14027448523)) (lf 3260675)) (node (node (lf 1433759) (lf 774702704428941336) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8053899348) (lf 12953460911) (lf 12953460911)) (node (lf 8191327264458147414166) (lf 7453178242589612261398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522861)) (node (node (lf 118209782161559) (lf 83570400739352) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 1103512759717183496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338129) (lf 855775192826560544) (lf 6510338129) (lf 6510338129)) (lf 3408231)) (node (node (lf 14966579351) (lf 864790092555223092) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 134703731900490) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 1071971072872398928) (lf 62129856897071) (lf 62129856897071)) (lf 864785690750451723))) (node (node (node (lf 1630343) (lf 117656804687958) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 8265105220901695832128) (lf 15771984035) (lf 15771984035)) (node (lf 1513271053890756624) (lf 6051207673089068548108) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3244301)) (node (node (lf 11879456909) (lf 810731503863889944) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1053959968602800214) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498068) (lf 7305649325995941199894) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3408193)) (node (node (lf 48930482233353) (lf 819749696892747820) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 134702523662358) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 936853181466918944) (lf 140752589668560) (lf 140752589668560)) (lf 3424627)) (node (node (lf 2886000675) (lf 981883681659109428) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 6272523563778688778248) (lf 14564253833) (lf 14564253833)) (lf 1657386792661942320) (lf 864790088797028363)))) (node (node (node (node (lf 548883) (lf 100064618659894) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 864791190724673590) (lf 12148056227) (lf 12148056227)) (node (lf 15772377291) (lf 7969669054559328321544) (lf 15772377291) (lf 15772377291)) (lf 8121147495)) (node (node (lf 1206973497100812292) (lf 123152148201483) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719399) (lf 105561170165824) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 7969885229540465754124) (lf 14430134419) (lf 14430134419)) (lf 3522841)) (node (node (lf 14161240211) (lf 1008889885857841176) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 123153356210272) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794709) (lf 972878684648833046) (lf 794709) (lf 794709)) (lf 3211601)) (node (node (lf 1302683) (lf 8265123224305089069100) (lf 1302683) (lf 1302683)) (node (lf 140750441922744) (lf 134706147213344) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 855785095410728998) (lf 61029808136231) (lf 61029808136231)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 1053947873035026443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 963870383332311094) (lf 12282355879) (lf 12282355879)) (node (lf 129756332327052) (lf 999873890375434248) (lf 129756332327052) (lf 129756332327052)) (lf 2105581)) (node (node (lf 81605370723245044590002182) (lf 128649974824971) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 119854821228628) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 999880487445200916) (lf 47834326425623) (lf 47834326425623)) (lf 3260711)) (node (node (lf 810731505810817156) (lf 981868289167409176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1103472077786349576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025162959) (lf 999883785980084250) (lf 123710025162959) (lf 123710025162959)) (lf 3277149)) (node (node (lf 4228128799) (lf 819754093865517108) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1103512761730449446) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 8781623053369664536624) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 83571944226840))) (node (node (node (lf 11074183301) (lf 128651921014868) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 100063612026934) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 936849886690279432) (lf 13893198023) (lf 13893198023)) (lf 3482023)) (node (node (lf 1187857) (lf 8633850929201975492632) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 981902373222563926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798001593970114710) (lf 792716001010778134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309873)) (node (node (lf 7896026205551489900678) (lf 83570937692184) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12752142490) (lf 134702523580428) (lf 12752142490) (lf 12752142490)) (node (lf 53332689952801) (lf 972868784883023904) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 35736342700049) (lf 98962758074420) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 134706147819630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 8781541999571487998020) (lf 61030076833871) (lf 61030076833871)) (lf 981879285827190828))) (node (node (node (lf 1188959098322862084) (lf 117656804851798) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 963875880890449984) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843409) (lf 7674521151578461880332) (lf 1843409) (lf 1843409)) (lf 3162383)) (node (node (lf 14027202705) (lf 8264961083723387158552) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 8634085152666482901082) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384921) (lf 828753600967917590) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 10330573015638421438472) (lf 8043645201829859950636) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691372703) (lf 1103496267982045206) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 972885277557686304) (lf 7181475939) (lf 7181475939)) (lf 3375481)) (node (node (lf 11476967587) (lf 1008905279289163828) (lf 11476967587) (lf 11476967587)) (node (lf 1777861) (lf 828743704423596040) (lf 1777861) (lf 1777861)) (lf 811059) (lf 963869285364187188)))) (node (node (node (node (lf 1138821) (lf 100064618807350) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 963870381587464246) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027415749) (lf 6051225685288554807304) (lf 14027415749) (lf 14027415749)) (lf 974935)) (node (node (lf 1187981) (lf 123154362925152) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 981902372551442516) (lf 4228243499) (lf 4228243499)) (node (lf 5704933397) (lf 828744804740546580) (lf 5704933397) (lf 5704933397)) (lf 3277083)) (node (node (lf 29138736029701) (lf 83570400591896) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512784544503480342) (lf 7517028452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338139) (lf 8781532967083465801750) (lf 6510338139) (lf 6510338139)) (lf 3342673)) (node (node (lf 1794203) (lf 981879284283686956) (lf 1794203) (lf 1794203)) (node (lf 4765294659) (lf 1103489671851704356) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 936849888703545382) (lf 61030076604459) (lf 61030076604459)) (lf 9060384779))) (node (node (node (lf 2483101701) (lf 105561169854475) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8634058111277509328950) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 7010501413119470108680) (lf 6376005711) (lf 6376005711)) (lf 210014640652350)) (node (node (lf 1433745) (lf 9329115238) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 123152819290196) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 972878684514615316) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195179)) (node (node (lf 47832447000599) (lf 8634085116382599184408) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 134702523547656) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008928926708973774) (lf 7969885237237047148570) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490145)) (node (node (lf 6375596059) (lf 819754094939258932) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 1103489672657010736) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941677) (lf 909835988728627270) (lf 1941677) (lf 1941677)) (lf 1053925882802143239))) (node (node (node (lf 1105927) (lf 9060614228) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 963875879145603136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 7674701293364533772296) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 5435957261) (lf 810731501447970840) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 1008923971792142422) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603545) (lf 891795194289324054) (lf 48934106603545) (lf 48934106603545)) (lf 3424565)) (node (node (lf 13745439023113) (lf 8264952087519248678956) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 1103472078591655956) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738332016672) (lf 104465953177632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375473)) (node (node (lf 10625756950164884619280) (lf 98964100251700) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027382981) (lf 1103503967650562116) (lf 14027382981) (lf 14027382981)) (lf 16040935630) (lf 94564711235595))) (node (node (node (lf 1187977) (lf 119856096378970) (lf 1187977) (lf 1187977)) (node (lf 1351106279510458404) (lf 981890279399964736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 101164465258508) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 1812111379) (lf 819738703118647320) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 1053962166686482522) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087635) (lf 8191102048734865047574) (lf 6376087635) (lf 6376087635)) (lf 3260741)) (node (node (lf 119309428007063) (lf 1008900880974118956) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 134701180551200) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 936859778536783904) (lf 7181459523) (lf 7181459523)) (lf 3473785)) (node (node (lf 12013887651) (lf 1008905280631341108) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 8191020976244990836744) (lf 14564335753) (lf 14564335753)) (lf 2007267) (lf 98965107015732))))) (node (node (node (node (node (lf 286725) (lf 98965107179572) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 98963563528244) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 6124994647185017716744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859795)) (node (node (lf 614411) (lf 119856096477274) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1008911877164236864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 1071933684510359564) (lf 5839151171) (lf 5839151171)) (lf 3162391)) (node (node (lf 10134659219) (lf 864774698050256920) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 119854821326938) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 7969786155846221561878) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 7969822186296669536392) (lf 94566053740588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926222913568) (lf 134702925594656) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 7969786163542802956324) (lf 55531981545509) (lf 55531981545509)) (lf 3416479))) (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1053942375477051446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027366541) (lf 747672307484590088) (lf 14027366541) (lf 14027366541)) (lf 16577650871)) (node (node (lf 253969) (lf 128649974808587) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 117655261069396) (lf 12819243183) (lf 12819243183)) (node (lf 5704818709) (lf 747678904554356756) (lf 5704818709) (lf 5704818709)) (lf 3326241)) (node (node (lf 10182981044251920580612) (lf 963853889986805784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 128650914381926) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087583) (lf 8191327228716233981974) (lf 6376087583) (lf 6376087583)) (lf 3359063)) (node (node (lf 1261716) (lf 1008900882047959084) (lf 1261716) (lf 1261716)) (node (lf 6644359235) (lf 134702523793446) (lf 6644359235) (lf 6644359235)) (node (lf 131407546245347) (lf 7969885243834116915238) (lf 131407546245347) (lf 131407546245347)) (lf 819738704125280280))) (node (node (node (lf 2483200005) (lf 6711574539) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 1008906379606097974) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 7969741112153366380552) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 1302663) (lf 8053981195) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 8053882964) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415255) (lf 828747003898052630) (lf 135804250415255) (lf 135804250415255)) (lf 3391789)) (node (node (lf 118207768879251) (lf 83570400722968) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 1103496267042521096) (lf 106115288703129) (lf 106115288703129)) (node (lf 1004422578034032798) (lf 936838887815544864) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457381)) (node (node (lf 12819095707) (lf 8043645206227906461748) (lf 12819095707) (lf 12819095707)) (node (lf 1613957) (lf 134702926594110) (lf 1613957) (lf 1613957)) (node (lf 62129856929839) (lf 972888582535184458) (lf 62129856929839) (lf 62129856929839)) (lf 810742494416699399))) (node (node (node (lf 1122439) (lf 9329115220) (lf 1122439) (lf 1122439)) (node (lf 15772000427) (lf 1053947873035190336) (lf 15772000427) (lf 15772000427)) (node (lf 1513271052884099088) (lf 8191327221019652587528) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3326217)) (node (node (lf 5436088337) (lf 810731502655930392) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1053959967663243350) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1071939182068498454) (lf 53332287332377) (lf 53332287332377)) (lf 3309887)) (node (node (lf 18143619751945) (lf 7896026213243641315372) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309039) (lf 1103472078725873686) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 130854232637472) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539313)) (node (node (lf 2617548835) (lf 963869284357554228) (lf 2617548835) (lf 2617548835)) (node (lf 1712327) (lf 1103503968455868496) (lf 1712327) (lf 1712327)) (lf 62129856716849) (lf 94567060668460)))) (node (node (node (node (lf 286731) (lf 981884783385329718) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 864791189650931766) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 7231799291609604079624) (lf 15772278987) (lf 15772278987)) (lf 2007221)) (node (node (lf 1663115) (lf 123154362826848) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 105560633278528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102157552558725185994768402) (lf 7969759128750899150860) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3293463)) (node (node (lf 10403111059) (lf 864774699392434200) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 123152148234336) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 891813891356016662) (lf 120410617757850) (lf 120410617757850)) (lf 3195211)) (node (node (lf 1270031589404983306) (lf 8634040091381441675308) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 141300197695665) (lf 134704133701664) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 7969885242734605287460) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023))) (node (node (node (lf 1597579) (lf 105562176798784) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 8265105215404137693238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362766885004) (lf 891787497707929608) (lf 114362766885004) (lf 114362766885004)) (lf 206716307161176)) (node (node (lf 385055) (lf 8053882891) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 119853613269076) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 891794094777696276) (lf 52232775720983) (lf 52232775720983)) (lf 3162407)) (node (node (lf 10268876933) (lf 8265123213309972791320) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 1103463281693196296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195735) (lf 855768595756744730) (lf 123710025195735) (lf 123710025195735)) (lf 3227993)) (node (node (lf 1302559) (lf 1053936878321745964) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1103496269055787046) (lf 14161584323) (lf 14161584323)) (node (lf 1071986469458690250) (lf 972878686393663536) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 981868290710913048))) (node (node (node (lf 10000343173) (lf 6845792267) (lf 10000343173) (lf 10000343173)) (node (lf 1515697) (lf 100063075139638) (lf 1515697) (lf 1515697)) (node (lf 14027448519) (lf 855785093397463048) (lf 14027448519) (lf 14027448519)) (lf 3318163)) (node (node (lf 1695903) (lf 7895981166252251250712) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 128650377510996) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 7674539171474529533974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 83570937610264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819194011) (lf 134699569905676) (lf 12819194011) (lf 12819194011)) (node (lf 6510338081) (lf 882796790993436704) (lf 6510338081) (lf 6510338081)) (lf 3457383)) (node (node (lf 14966841503) (lf 963869282075836468) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 134704134553680) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 999917876880851032) (lf 7584211023) (lf 7584211023)) (lf 94563637493767))) (node (node (node (lf 1122313) (lf 117656804704342) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 963875880085143616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712335) (lf 6124994649384040972300) (lf 1712335) (lf 1712335)) (lf 3260685)) (node (node (lf 14026940557) (lf 819738700702728216) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 117655798153302) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565912) (lf 7674584207470803320854) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3440961)) (node (node (lf 10330573015638421454868) (lf 8633895976193365557292) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953575599) (lf 1103486372377247766) (lf 12953575599) (lf 12953575599)) (node (lf 140752589619408) (lf 1071961172301299744) (lf 140752589619408) (lf 140752589619408)) (lf 3506547)) (node (node (lf 3422871587) (lf 8634058110177997701172) (lf 3422871587) (lf 3422871587)) (node (lf 1630345) (lf 6493884492663606050824) (lf 1630345) (lf 1630345)) (lf 202317723467824) (lf 98961684070407)))) (node (node (node (node (lf 548899) (lf 100062403674123) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 864791190858891318) (lf 12148121765) (lf 12148121765)) (node (lf 129207314800843) (lf 8191029983444245594120) (lf 129207314800843) (lf 129207314800843)) (lf 8121147479)) (node (node (lf 9887652990688889487364) (lf 1053965465221332999) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1053947873438023744) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 675621310113693716) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 1220629) (lf 83569595285528) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1053965466160939104) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 191321466421332) (lf 999900282413105174) (lf 191321466421332) (lf 191321466421332)) (lf 3244369)) (node (node (lf 14698143899) (lf 981879283478380588) (lf 14698143899) (lf 14698143899)) (node (lf 140750441922736) (lf 1103473179177041956) (lf 140750441922736) (lf 140750441922736)) (node (lf 13208400242012121219142) (lf 882806693175001126) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83571943604235))) (node (node (node (lf 1089541) (lf 105562176880704) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 963870383869182006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (lf 2007277)) (node (node (lf 1187979) (lf 9060614246) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 123152013983828) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 828753600833699860) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 1237015) (lf 981868289704280088) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1103473177297993736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 828753601236353050) (lf 123710025162911) (lf 123710025162911)) (lf 3244383)) (node (node (lf 6375612447) (lf 7896026217641687826484) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 134702523826218) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 909831590682116158) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 83572212662296))) (node (node (node (lf 13221666949) (lf 128649974677515) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1053942375879884854) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 972878683709308936) (lf 14966972619) (lf 14966972619)) (lf 3514795)) (node (node (lf 1140957193) (lf 774702706844860440) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8634058128869695373398) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 101165136347158) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 7896026205551422750854) (lf 6715425585324827770924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752076954) (lf 1103500665357533196) (lf 12752076954) (lf 12752076954)) (node (lf 6510288977) (lf 999890383049900064) (lf 6510288977) (lf 6510288977)) (lf 3457387)) (node (node (lf 53328528744465) (lf 98962892292148) (lf 53328528744465) (lf 53328528744465)) (node (lf 14430036163) (lf 1103489673596534846) (lf 14430036163) (lf 14430036163)) (node (lf 61030076833839) (lf 8781587036667273412678) (lf 61030076833839) (lf 61030076833839)) (lf 981879282806915083))) (node (node (node (lf 1188963496369373188) (lf 1008926172358901850) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 963875881427320896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712273) (lf 8781325796003048243212) (lf 1712273) (lf 1712273)) (lf 3211535)) (node (node (lf 936845489248239752) (lf 819738701776470040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347856932) (lf 1008926170815397978) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101272217) (lf 7305658333195195957270) (lf 15101272217) (lf 15101272217)) (lf 3178821)) (node (node (lf 84122774184073) (lf 8633941012189639344172) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 1103503964563554326) (lf 12819292335) (lf 12819292335)) (node (lf 6778806307) (lf 936857579513495584) (lf 6778806307) (lf 6778806307)) (lf 3408249)) (node (node (lf 12013838499) (lf 1008905279423381556) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 7010429355525432049672) (lf 14564237449) (lf 14564237449)) (lf 679987) (lf 981883683873701940)))) (node (node (node (node (lf 1204357) (lf 100063611633675) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 981884780365381686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027415693) (lf 6125012661583527231496) (lf 14027415693) (lf 14027415693)) (lf 974903)) (node (node (lf 11610988677) (lf 123154362990688) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 1008923970718318676) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7305586274501646270484) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 46730922074117) (lf 83570937462808) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 8053899364) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338135) (lf 7674737329858134196246) (lf 6510338135) (lf 6510338135)) (lf 3277139)) (node (node (lf 14698143899) (lf 981879284820557868) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 972878685722574886) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123154362793995))) (node (node (node (lf 4630585349) (lf 117656804573268) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 981884781841825846) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 6494001586253917896712) (lf 7449747535) (lf 7449747535)) (lf 210014640521278)) (node (node (lf 1695889) (lf 128650377510919) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 123153356161108) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 8191246162823429537812) (lf 119311441748119) (lf 119311441748119)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 1008889886931681304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 1103486371437723656) (lf 12953526455) (lf 12953526455)) (node (lf 8265145767599913156766) (lf 7969930273233320935450) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3514795)) (node (node (lf 4228112407) (lf 8633895980591412068404) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 1103490772168654896) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 936857586492899398) (lf 1957999) (lf 1957999)) (lf 1053925884748972056))) (node (node (node (lf 73735) (lf 7516880907) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 981890277923520576) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 8191210127429340741640) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 2214731785) (lf 7896017195049270280216) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 1008923972329013334) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 909809593067241494) (lf 66526963769431) (lf 66526963769431)) (lf 3473717)) (node (node (lf 48929945346069) (lf 810742497772208172) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211743) (lf 1103473178103300116) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179345) (lf 108863999754272) (lf 123710025179345) (lf 123710025179345)) (lf 3408241)) (node (node (lf 10625756967207516225560) (lf 8043744285419708792884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14564253893) (lf 1103512763743715396) (lf 14564253893) (lf 14564253893)) (lf 16040935598) (lf 94567060521004))) (node (node (node (lf 1253513) (lf 119855827959898) (lf 1253513) (lf 1253513)) (node (lf 1351106279510458380) (lf 981890279936835648) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 855760899175350284) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 5570207763) (lf 864774696976515096) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 119854284439642) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087627) (lf 8781397859094644441110) (lf 6376087627) (lf 6376087627)) (lf 3342661)) (node (node (lf 119307280490633) (lf 94564711563308) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356162593) (lf 134701314785312) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 1071971067906097184) (lf 7181459491) (lf 7181459491)) (lf 3506553)) (node (node (lf 15235113123) (lf 98962892423220) (lf 15235113123) (lf 15235113123)) (node (lf 1712265) (lf 8781316786604770230280) (lf 1712265) (lf 1712265)) (lf 2007251) (lf 98965107032116))))) (node (node (node (node (node (lf 548869) (lf 98964099989515) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1053941276368257076) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 6272568599774962565128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1859763)) (node (node (lf 1155211) (lf 119855828107354) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 1008911877701107776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151123) (lf 7969732107153134878732) (lf 5839151123) (lf 5839151123)) (lf 3211543)) (node (node (lf 10403094675) (lf 864774698184474648) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1053962167089184858) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060489244874) (lf 8781442895090918227990) (lf 122060489244874) (lf 122060489244874)) (lf 3293511)) (node (node (lf 972878684850667656) (lf 8043744281021662281772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 134703328296992) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 855785095276511268) (lf 195719848542276) (lf 195719848542276)) (lf 3359103))) (node (node (node (lf 1335431) (lf 981890281211904064) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 100063075008566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513037) (lf 101164196823048) (lf 15906513037) (lf 15906513037)) (lf 16577642678)) (node (node (lf 385041) (lf 9060614244) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 117655797940308) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 792714901499150356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178789)) (node (node (lf 10182981059645083369476) (lf 8634040080386325397528) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 8053981286) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 8781623039076013375510) (lf 6376054863) (lf 6376054863)) (lf 3490135)) (node (node (lf 1261708) (lf 1008900882584829996) (lf 1261708) (lf 1261708)) (node (lf 5570650179) (lf 1103486373450989606) (lf 5570650179) (lf 5570650179)) (node (lf 131407411962027) (lf 8781541983078813581350) (lf 131407411962027) (lf 131407411962027)) (lf 864774700399067160))) (node (node (node (lf 4630683653) (lf 9328951380) (lf 4630683653) (lf 4630683653)) (node (lf 1450149) (lf 1008906380142968886) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 8191102041038283653128) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 1433735) (lf 6641602569237720039448) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 128649974825044) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 7010456384819777716246) (lf 122609976533143) (lf 122609976533143)) (lf 3440941)) (node (node (lf 100615985504407) (lf 83570937593880) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 1103500665089097736) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 972867685371379744) (lf 1843297) (lf 1843297)) (lf 3539301)) (node (node (lf 14966579355) (lf 864790091213045812) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 134703329247300) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 1071967774337515594) (lf 7584211047) (lf 7584211047)) (lf 810742499986800684))) (node (node (node (lf 1237127) (lf 981902375571374166) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 105560633147456) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 8781650052977196253192) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178765)) (node (node (lf 5436219409) (lf 8633886957998994522136) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 117655798071382) (lf 1499315) (lf 1499315)) (node (lf 66526426865689) (lf 6125057705276382412822) (lf 66526426865689) (lf 66526426865689)) (lf 3350935)) (node (node (lf 48930482233365) (lf 8043600165833586163756) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309023) (lf 1103473178237517846) (lf 4228309023) (lf 4228309023)) (node (lf 123709958062288) (lf 891817184522125344) (lf 123709958062288) (lf 123709958062288)) (lf 3359091)) (node (node (lf 2885984291) (lf 8265123228703135580212) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 1103503968992739416) (lf 14027382921) (lf 14027382921)) (lf 202317723713616) (lf 94566053412875)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 7896071254737473241142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698504387) (lf 7305586267904576503816) (lf 14698504387) (lf 14698504387)) (lf 2023543)) (node (node (lf 1155085) (lf 123154631262304) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 105561170149440) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 7969786150348663422988) (lf 14698602707) (lf 14698602707)) (lf 3408153)) (node (node (lf 12013723795) (lf 963853888913047576) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1053965465221365856) (lf 34638307680295) (lf 34638307680295)) (node (lf 794715) (lf 909828289865531414) (lf 794715) (lf 794715)) (lf 3342667)) (node (node (lf 1270064574955216906) (lf 963864885774172204) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 106115624272048) (lf 134704670638112) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848296484) (lf 828755801064947750) (lf 195719848296484) (lf 195719848296484)) (lf 3473791))) (node (node (node (lf 1335443) (lf 105559961894923) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 963870382527004726) (lf 11745419427) (lf 11745419427)) (node (lf 129756332376204) (lf 936823494652723208) (lf 129756332376204) (lf 129756332376204)) (lf 25233924184)) (node (node (lf 647199) (lf 9329115236) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1053962166686400596) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 936830091722489876) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 12147957909) (lf 981868288362102808) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 1103464381204840456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 909811792090497050) (lf 123710025195727) (lf 123710025195727)) (lf 3277145)) (node (node (lf 2214846491) (lf 1053936878858616876) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1103500667102363686) (lf 15235326147) (lf 15235326147)) (node (lf 1071986469458690218) (lf 999900284157935664) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1008889888475185176))) (node (node (node (lf 10000375941) (lf 9328967764) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 100063612010550) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 891813890416492552) (lf 14966989007) (lf 14966989007)) (lf 3416479)) (node (node (lf 1695919) (lf 8264916047727113371672) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 128650914381908) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 738672804677025814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 1053925883205468184) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013887643) (lf 1103473177566429196) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018385) (lf 891803990382395424) (lf 53332690018385) (lf 53332690018385)) (lf 3359083)) (node (node (lf 35736342749209) (lf 981883680853753908) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736546106338197510) (lf 134704671424600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 1071975470918910040) (lf 7584210991) (lf 7584210991)) (lf 94567060373548))) (node (node (node (lf 9739988966106397196292) (lf 117654589980683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 963875880219361344) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 7010438364923710062604) (lf 15101206735) (lf 15101206735)) (lf 3293453)) (node (node (lf 11879456905) (lf 7896026202248525037592) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 1008926170010091610) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 7969732112650693017622) (lf 15101272279) (lf 15101272279)) (lf 3473729)) (node (node (lf 10330573011789929414664) (lf 864785692092792876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 1103490770423824406) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 891820483057057824) (lf 1859683) (lf 1859683)) (lf 3539315)) (node (node (lf 6644097059) (lf 981883682330198068) (lf 6644097059) (lf 6644097059)) (node (lf 1712325) (lf 6124985639985762959368) (lf 1712325) (lf 1712325)) (lf 974947) (lf 98965106884660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053942377423388726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 8633941017687197483062) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 8781325793804024987656) (lf 129207314768067) (lf 129207314768067)) (lf 8121147447)) (node (node (lf 1206988890464952330) (lf 1053965467167572064) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7449485359) (lf 1053947873974894656) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 6124994653782087483412) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 29138736029715) (lf 83569729503256) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578646) (lf 123153356292192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1071957876451164182) (lf 1826911) (lf 1826911)) (lf 3260753)) (node (node (lf 1269907) (lf 981879283612598316) (lf 1269907) (lf 1269907)) (node (lf 140750441873584) (lf 1103478676735262756) (lf 140750441873584) (lf 140750441873584)) (node (lf 13208400242012121219110) (lf 891813892429758502) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100064618266635))) (node (node (node (lf 872488965) (lf 105560632983563) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 8265123229802647207990) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 6272631650169745866760) (lf 5436465227) (lf 5436465227)) (lf 17181868268)) (node (node (lf 1187975) (lf 9060679782) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 123152148201556) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 8191102047635353419796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 47830433718291) (lf 1008889886126374936) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719541) (lf 1103475376321282056) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245099727) (lf 909828290133966874) (lf 122610245099727) (lf 122610245099727)) (lf 3277151)) (node (node (lf 2080595991) (lf 8043600170231632674868) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 134702523875376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941739) (lf 972881985465417790) (lf 1941739) (lf 1941739)) (lf 83571944243224))) (node (node (node (lf 13221798021) (lf 128652189450324) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1053942376416755766) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 999900281473581064) (lf 16040714443) (lf 16040714443)) (lf 3547567)) (node (node (lf 2214731789) (lf 6715425574329711493144) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 981902374564741206) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 855766396733489174) (lf 53332287348821) (lf 53332287348821)) (lf 3375413)) (node (node (lf 1253401) (lf 810742496564248620) (lf 1253401) (lf 1253401)) (node (lf 11946770586) (lf 1103464382010146836) (lf 11946770586) (lf 11946770586)) (node (lf 6510288929) (lf 1071947978161569824) (lf 6510288929) (lf 6510288929)) (lf 3539307)) (node (node (lf 53330676293657) (lf 1053941275965423668) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430101703) (lf 1103490773510832196) (lf 14430101703) (lf 14430101703)) (node (lf 7449960527) (lf 8191327255104513048646) (lf 7449960527) (lf 7449960527)) (lf 1008900883591462956))) (node (node (node (lf 1188963496839159814) (lf 119853479051271) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 981890278594658368) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 693631310576697356) (lf 15101206673) (lf 15101206673)) (lf 3244303)) (node (node (lf 1204243) (lf 8633895965198249279512) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 1008926171352268890) (lf 169328347856916) (lf 169328347856916)) (node (lf 123159866687640) (lf 7674593214670058078230) (lf 123159866687640) (lf 123159866687640)) (lf 3195205)) (node (node (lf 101715094462613) (lf 963864884029325356) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 1103512760656707606) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 972886377069330464) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 15235063971) (lf 8634085131775761973300) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 7305577260705321746440) (lf 1613961) (lf 1613961)) (lf 1666396739890462770) (lf 981883684142137396)))) (node (node (node (node (lf 1335429) (lf 105558753935367) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1008906378532257846) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 7010456377123196321800) (lf 13624713357) (lf 13624713357)) (lf 7986798679)) (node (node (lf 1155205) (lf 123154631426144) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 117654455763028) (lf 7449468967) (lf 7449468967)) (node (lf 5973385285) (lf 7969669061156398088212) (lf 5973385285) (lf 5973385285)) (lf 3211553)) (node (node (lf 46732801155093) (lf 8043744270026546003992) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 128650377511012) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 7969885235038023893014) (lf 6510338127) (lf 6510338127)) (lf 3375445)) (node (node (lf 14698111123) (lf 1008900881242652716) (lf 14698111123) (lf 14698111123)) (node (lf 5570601027) (lf 1103503965503078436) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 999900283486847014) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060679691))) (node (node (node (lf 1409392645) (lf 119855827861588) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 981884782378696758) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (lf 210014103650366)) (node (node (lf 1302667) (lf 128650377510923) (lf 1302667) (lf 1302667)) (node (lf 62126769446929) (lf 6845923412) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653084887) (lf 8191327227616722354196) (lf 135804653084887) (lf 135804653084887)) (lf 3309867)) (node (node (lf 84023517438318590189256710) (lf 1008889887468552216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 1103489669972656136) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008928926708973726) (lf 747687700647411744) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375461)) (node (node (lf 6375596055) (lf 819754096281436212) (lf 6375596055) (lf 6375596055)) (node (lf 1459212463387459588) (lf 1103496269726875696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129856929895) (lf 972886383511928902) (lf 62129856929895) (lf 62129856929895)) (lf 1053925882802143243))) (node (node (node (lf 188423) (lf 8053751815) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 1008911876090396736) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 7969885227341442498568) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 3288473609) (lf 8043591147639215128600) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 117654590095446) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 936831191234117654) (lf 53332287348761) (lf 53332287348761)) (lf 3522869)) (node (node (lf 18143619768329) (lf 8633886968994110799916) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592311) (lf 1103478675661520916) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 114361557975072) (lf 141302345490649) (lf 141302345490649)) (lf 3441009)) (node (node (lf 10625756967207516225552) (lf 8265105214304626065460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630405) (lf 1103492972668338246) (lf 1630405) (lf 1630405)) (lf 131407344681134) (lf 1053936879865249836))) (node (node (node (lf 106507) (lf 119853613269003) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 1008911876358930496) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 891789696731185164) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 1812127763) (lf 7896071238244798824472) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 119854821310554) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905995) (lf 828755799991205910) (lf 52232909905995) (lf 52232909905995)) (lf 3162439)) (node (node (lf 119309428007061) (lf 94564845781036) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223028272) (lf 134701583253536) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 999917870841004064) (lf 15772442819) (lf 15772442819)) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 1053941275965554740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777801) (lf 5682272789415183171592) (lf 1777801) (lf 1777801)) (lf 2007219) (lf 1053941277911760948))))))
set_option maxRecDepth 524288 in
private def p25565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a063b886808e171e0475646458f021912379c7810e151bc637986f08dbf1bcc36f46cb8de61b2a349c6f30d251cee39e873a8e4f1cf439347238e7a1c8a3a6c7630ea91d263b1874c8e8b1d8c3a2464b8f12192a39bc7890e9d1c6e3c487488dcf1b9c38d46fd8dce1bf228ac7590a2912363ac848c8e671d6439b472f8eb21cba351c7590d4519263c186488def1e0c37b46a98f061aa22fbc76f0bed1c763b685f68c971d9c2fb45158e661452246c71d0919005e32580168c93192400b46458c8a005a037c0dd00ba01ba76bc1af1dad0aa604582a8860f183418343098c1a0c2211ac069046909b6045826c829b019c0a6415380ce054a0aac06702a905460338150829f019c0a743058c1a0c12185c60d06150c0e30683029d3f05dc74f4dfd8c1a37f26eec0691bb939fe21386369cf30ac473f406f9cf201ba76bc0811dad3ba62bf80329dcf190c31b4ee584fe3b8e36e86c98ec61b22770c5bb050d399614a80e306fa0b0235dce650d753a4e0dc8e971d26076274bc1b900c20c4474b43d980d60f6276fc5410a861ce6247850c8dcb1ce4372468d837a1a3276ec51d130d1c3e373870e8d2b1e0434a4edb80fe036413b804101213b6607c8159027919e604481c71da5089e0308226816719e40594ed781f60632356c0d70d593b5627a856c9da703cc22780d09da30b2c0684ecf849a0e4a341c7590d053ac61be81d88ce702cc75886729d9b1bfc32d47658eca1bcc3788384831f02040c74ecb82d6076a764c0eb034d3b1e380870d8f061c32762c05d016619cc3c0865b00e600147204ebf81a2021c0d34e618166398409f4703810e10ba33bc0b30ce619dc3c087710cb61c0c75f83cc8833023420c4ec38e22118a760c5e508c93afe00380729d7b0c443464ebb8cbe1af275cc43700ba0e841e74eb780ba0f3a33ec67d01653ad605986730f02196c0394eb38aa63a72758c7810e221192757c65f0e293ab633980b29c83390411347698f0a1da42fb4e9582be3a52752c05d1d493aae32f86d09d53057c753c0dd00ef017403b4ea5807601ba751c037012139a60af80dd05261a3272ac37d05891ad62a984688d1b017434687390d6a089400880051ca91a3602e86630d1a39a2750c6890d31395e00b80b31cae192235fc7390d7d1be63b886f89d3f041473d47098dce1c2233ac675016539660598e5903191586059856108c53a7605984690ac315843394e9b9d220e1273cce7903b13a6632f866a9d2f03fc09e42578106095a74ac05d01ba06c40ec813d1d271a243504e918eee1bb232ac6550e451cc63c287308eef1de43bb467b8cf602ca3c8c7270e7a1e42390c7850e413a3e051828c9d1b28ec2888a249d1738a417a4e898c36147431e4e878c2218aa742c24307293a0e2738a249d03023c0d547878f121e1c717467f8cfe1e0c32e4e7f88a2034273ec45d0a8139ee03381c90642053235cc7810d711ac63b886b09cf31a8432fc7710cbd39de0af81d89ceb0eac219409580fe09dc04a4e739c5218aa715c5e514a91b66715862a8c9f193c10086d905e919a63c186689c7b38f41614e719bca1cfa725c5890bee392c39f4e5f8f061aea356c1af0166024c33987810ccd193606c82770585191e35686b50c8e193432d87071cbd39be33b80b29cbf397c0394e6d8ee21c0a735c6b50e721c1a734c06f000604f2733c091058219a4732c7830d9d398e046844b01a11a263b886889cc31a243b886768da719343694e5f800e0f3a342c7810d0939760378e3b816638ec32d469b8eb21a6a728ce510d59396e3c086ac8d2f1e0c34b46ff8f021bfa72cc6971caf1e0c33a46b38d3a076a345c68b0eb21aca72ac13d00de394e3428e518f02196a727c69f1c9b1e0c33f4e4b8f121d9a724c0870112069a6fdc08d1bf5391e32686b49c8b1e2c3a8c7850ea1390e07281d89c831ad4059864d0cf538fe1608e3d81661b3471dc7810ce51d863c785e90ca7194c3b04e398c22196431d4e378a2226726f3c6111bcd1b8e4ca851112f9195e32b86e28cab19543be46598cb21e1a71ac09b086538ce1dc84329c63184c3144e2f8c2218f2716c62d1c570bdc714c7751c4f1e1436c4e258c1a3892328c7770ca21bb41bf46598cb21dcc3164e2585be0c12711c6110c5907d60fa80329c43187431e46e18f121b8270fc7870f121b5a70ec2d705ed386e09d83168ed71dac2fb46918caa1a42392c7890e4938661a9835505da09b236dc7790db5385e04d81a69c2b04ec25c4e138bf618da708c2bf03a60e12154c2a904d9122e23f848b1c1f0efc00b86f50f021912706c5b7082610aa705c61d06be0c52704c35306ae022c0f982ab04d9381e046845307621062702c60d06860c0a701c4590396131c29e4e018e0a37fe3ac868a9bfb0b8418141f78186032401941f583ea07dc3054dfb88aa10626fcc45d01a137de65f8ca1095e32f26fac4631be71bfc2b0c7810e21134615385e28997134430084ca8a7f158431b453b8a7e033429d4df18c2e13a43164def8c5616246f6c7750e831e143a04deb813e18cc23b8de9886611e602a81aa8227042c08981a488e311c423c80d09bcf18ac31d87731bcb1e243c34de38c2a13843164adb9bc62aec26c8ada9bc713742718aa49bc3185c3164ddf857617b26eec1f9055208d26edc2bb04f5) (q (ReplayFast.packedGroup 6 0x144c40450198526122a323c647044d405e1738352a02b070c2618179029d404e0f29011853e089a776c4631dda1c520a1c1b701fe050a807c491201b0ed4305500b816e02d41d5805500653cf62058f3ca0130cf41c9500788ee15aa802c7750e82161a801c6250c15400632086369fff17cc17c4ffd8ae6161a19dc33b1c493fee7fd87450b1217bc2f9862b1c520be27fdc6dd0ef60be42f8862a9ff3167472286389fef104c218486f90de0bda7fac633081a10ba7f9c5c11ea315cc7a8859c9fe317042c685730e7e1cdc2ce4fef8b7e15dc2ce4fed8b76028c1444feb86be0e0239ec73d0ebd3fa62b985891147228c3a34285842a0a1274bce9700e53dc67b8827a9fcf0234044850a9fcb0e8472b4fe380fa061a7f0cde50c753f7604680870b6e3f722dac5e30b693f7e08f8e2c9fbb11cc2174fdb8c2e37ba7ecc5891faf1d1436e4fd5818602fc04680891f9a150c2854fd3840e37ba70dc6231c353f462b985889f9f185c18b862d0cae1dfa7e6c08d01121ce27e5c60d0c6d3f26239856c8347021c04481a29f8f1d0c3c64fc583f607f43054fc381060a4433d4fc180c207943224fbf810a11043854fbd853a07047374fbb83ca082a7dcc6190c753ede7d48ace9f6b2c142888aca8f0f1e1c3b94fb38b1e3ec66f6862a8637019c18d4faf891e3d8a2c6c5730b193eb67cb80d101120d5a7d5c51114f13ea62888b089f4f3d2c2cf4fa58bd23e8e329877a9f433a446f0431b80d6132a189c3130be20c6a7cfc50108093e7615283789f37166c203469b8d363e663368092831b06dc07f818c9d333a640484ef7808e3bda7cbc08b055603427cac5b70b5d3e4e25184ec8cff128c038867f02493e46324865c8e9f01c432e86690e9d398602f8e608bc302f405d85e08d770a4416086bb04ad3e3e14881e704e209627c6c5e505893e2e0e1810d02a93e262cf8f8786b209541a84f8586d60b9c1a845d78a46175c31c4f83814606aa7c0c45d09a13dfe2b885889efb165c38d873e9c9715c47254f7b825e0c127bcc215060522e62e0863a902b205445c4f6f85560de27a8c5870e7a1d4a459c7570d96376a451c6df05e9224e2098f30902b205443fc7751d0d20564518751102a22ca437c5f30b0d21361708356902b224c40a884c8a07148428148158ea23d44288887f082620541dc8f6e902b228c308851110fe3cc443784d90c521dcc6f287410b0e15bc2d685bd102a18ea7bbc07f01063d727bac2e106113dce16b835f062d3dc639b86c29edf11cc7064f6d83363dae209850c9ed3145c71748b39e9e22ca197c62502960cba417c26506ad16862e085a0902b0d640cd83530bfe0b9c31b88150c820d7c4174f678c820e4a7b2c4130a0d3d8e0cd85089e9b3d3417b4f618772161a7a6c5f10c59224e7a688929ebf18543168e919d220e027aec2bb04f93d6e365827e9eb309942d74f5782fe06927aac26506a13d4e0f9826c9ea316dc45988a31e9f02140418f469e9b144c4264f4b8eee1d4a7a4c7770c593d1e2b985a29e8b01843838e6d1c8e39bc00682269e870214221870a9d7f385c75f4e759cea10627a0c6690e013cfe1e78ecd00e53cf629b8f3b891e141a79cc5bb08613cde27a85669e6b0df40d9806e9e6706f4188813c9e63123c29685069e5f05340aa84c103113cb605181a69e5700ec0394ee98b023ba272cc0830536396274bce51044d1a2e1888e970d160892628c24f18a139ae73582289e530b7c1814f2788b20f62792c43b0e153c8e01b80929e43019c0e480d09e3f00dc7814f1d8dce11a278dc1cb02990a9e15382d29e3316dc2d94f179e2a0de235cc0d5006e01c212dc29b0d2a1ae478b801104b53c5e0dc818c9e2b0b9c1ab4f1386de0342769c2a5039a3b4a788c1cd1bf13c3e2ac84629e1b0e6c1e64f0b820a055273cc1c900ce39e2784c1db012619a434f432988ba3bd2192c329064a182a6fcc2b11bf139ae73583d09e0f1a043354f059d5e118a337c0e3007e19ba781c77900e119be139866e9e030bd471386eb06fd3bfe2ac81da845b1a2c1164efd827e37fc00b4eef81fe3bba77dc6610d46076a77cc02f04393bde25181248d671c2c3594ef58562178a779c683002d0ea61d483d89de3037c139874e9ddf143c0c84eed8cbe01ca775c60d06953b6632586d69d770e6c1e74eb7820a0532756c03f01213a8e2db86369cd3197c03b4e678cbe01c272ac5b90511390675d80728cdf096435f866f01210ebe3788380875b0ebc1d6860a8f130ac41bc478585261db606c804104ee1db2199c333029d1e0e180878180a604ca3bcc65d0cd2024a199c62506590cae195860306651dc6115876f9cd60f3a3b6c07f1ccd122e0308e4089131224245464780c6191a3b5c0e108c51ad621d86b48ecf0a5472a476383623b623acc1b11cd11d5621c8eb68e9f01fc751407380ba01ca03ac05d00e901c602e8070831b02040c6422580c2089212cc08304b106460408190879f018c1e7409180fe0242203c085080d0f3603183cc87a7018c1e943d180c60f42114c061045108b6030822c84570184115414380be050a09fc05f027d050602f8140827b017c09e4405810a1012049c07f0125025e03f809684b7020c12d4409810a10223a1c7790ed51cf63bc87428d8b1e14362472d8ee21cb2355c7710d55) (ReplayFast.packedGroup 6 0xd422a6c35f1bc244943b9854d1bca38828c1c5d1227239147dc5181943a143c50f517f92f2143c4bd517d8ca218aa8bdc37906a145e6103835f1e0145de7e9897aa2eb3ec47fe51739566143c55e51719556143c55a50e1a1c244e28b7d1391c8a45a28b6c51114f945ae288851315e545a62e886190c71459e16b9066a2cb144c2888af6a2c7144428989e6a2c309547c2515f86ee3e5a8aec77722793d2e7a5859ca2b71c6c3b951598ae23f667ec900ca2af081c8aac5710c2637ba8a9c2d70c42192a8a8c4e313e943e61a9862d06b243e43b9514f8eea389c17a85f31bdd3f5e7eb82faa29b25ec103857321bd452e81891168dbb15cc16b861d201a1b7436b87450c9612642c65149840e44b68968de0a28f081c745c2d71d1618b28a2c51314fd450e31687750e82389c2c684a505f542ce8598f469f5b385c7d6514183f242f289fc1f9067a42f289ec6130c5544ee103900d85ae0bd21d9c3b320192b6626c84e315b144e62bb85d10b3944de173836b06a544d61008deea2673f5c17c45838ba22c4a1dac3b50b051e4e1ac837e833f125c0cf8508875f38bc1d78792a2630d7c50e512f88fe29da896c2d71d1544ae87e862c889738a431744198832112c2195129819a0de27a4c6111e91449e19e832aa24b0d7c7d040218062008409951238ba22be2890c2d705f1447e23a80d0a23b415c159845f2161446e2488032a2333a6c31451178c3a0d7c31d51158326069a84cc5770c264262889c45f0ad5444688390e5a1ca1e32887c5c71c7142fe1af89bc8ea7184485f8752a21b403c20c510b8ea244263ae85e6a20f18642e38638a20b2a542e38a90a207171c56351018b82174456450ff8a36147454d50fda0c21dd287dc4930c1543e66f28e88a1ef0d643c350f58a222bba854d0a9030d43ce2b98deea1e3028c0cd81a6a1df170420250ed859a0a32875c5c11c71196632c8e88a0db41b46f050e98b421704873c74d0f1e18ea872c7771d0d438e2e38fb8a1c33d2c71850df8c2237ba86ecf4b0b41436e03e818297cf13744874b8f971e153c2ac8b90971f2e3c2a98be69ddb03847764f2f83963cba72cc1b91cb13f0e06b8fc2a10718648414f8d81ce3e327dec0611f793b2e06e8eca8d170a74345466f852219ba852c615214937e60438df8a13b16e484e50d980763eea86bc0db0125140e2418502a1ab036c78f46b581ca1ad23b3c0e30ecd0aa621b82a8a02b043480a50d386be3882868c1cd0f111d8e02f8762a19f0b841a8433b825e0cea866c0510439432e2c98646a193066c28550c7833614243048356a18b117415680d0a1870acc1ca50c1840e09fa85fc7770c553d6e12e80d08eaf3d3c1038f5b0ead42f6173832ca177145c3c350b98eae1b2c13e50b78eba17a285ac4f3099542ce7a5862ca16317b47d1862ea15f037c32350ad8c120cc2729ce5300e13cd60b280391e6942ae1708352a153054c78581889e7f115c15685a90bbd191e79f8646a14f11740e68540a14b136423e84baa147326c62a50a19936302c64d8161184d1d3e01b874ea12f1cf42f44df980ca03a46fc44058c22425a154c39d080907e60fc82a88e9f03543a74e7b821a39ea84fc5b70afe10442d645dd85be04ca2edc5db019e177284ec265050d3df62b88f7f0b8e3df226fc4db09be138455e50058c2615c4802862aa137426c42084dd1079426e27184d910d14266832862aa023164c80850978cb218e27e1c03f1e111afe12b86bf1f851db60da81da8d5706fc25a813e812b09dc0f282930eda02541bd866b0d561ac47dd822505e20c341a5509585760e12849c1bd1d7942260d890889ccf399c3505091807e035c049508f822a06aa783c03f01ae3c1a846c6330865422606e9088a1170c443ac508982be3bea843c77b0c5d0e361c68636a10b079411250838b8e165232ac6550c5d42062e3835f1f7141fe41f851310e9158e2b18636a0fb1854316507b818e03143208378a0f307ac2454efb9df601c283bc20705f63f5c2c7507591860aec41c47878f0e3a1a839ce731c3941c60cd9016a0df1e1c31450298c4a40a2836c7751c4e3872835c5110f593a9677d8ea4a0d310940d541ef83de07b432550678c5241963258772a0c71c147368dff1cde002c09f46ad81021ab275ec29d1d79418671382faa0bf06c4694505d806e397282dc6110c71416620985aca0af16ec0518432a033079480c505587421012829c7e5100a081c45550518ae2161a827c2070b1d3c1e0498f0702493cfe00a80051e7d32a603380651951413632d86ff07993d067a080929e030b5c780504b9db20bd2822c8a31efd3aae75582c29aa70324062806b00ce150c8228540988b01a40338065188a33e40af8d52a0931bdc1df504780d6019c0328c65182a12bc6305045891e133a821cc5502c2302a654cc9b19522fcc0338065208305646054ca980ce326c0328c26993732a40af8165193532a6654815b19a91a6e34d8190a07f057c6b1503d80ce019460a8c3302b22fea81dc35f105940e6289884aa06f21a481ac513107940ce1af8e2120630dfc817c6f10f2540b60cd81a4a057389c17b502985ce0cd2813c13b10254096035806700ca3434627815f1ab9408e034806705be0cc2688c06700ca3444629815f1abd40863d7901f8a261ea280ec80f2037))) (q (ReplayFast.packedGroup 6 0x3ebc2859255080642ca432cded040238122c1d26b10ca452c8ea8b15134e27ec2c1820705ce1b7452345838b0647548a589fb10ca45944d38207113e2c540cd913706ae38248c58a4703f20b5c30e927105f22b722c1c86522ca47545438b150ae6452c4fd89a7113e066c936835306ae38248c58a4706b20ddc12a81f903fa385c8f0840b2192145c2c1863ea4e3066c1ab81fd06a60dbc7d785371c2e478292ec19b0c120b9c17792291ec614347e6853924b747fc06391dfa45648528a5c8652296477c8b2514b90ca4594170819b1c1237f419c91d505c2066c8558359162a00ac7b7914b0a16100c8c18b12866f0b841a291cd066d477e170926ea3ab144c432cabd24ba47544ed88651452496c89b4865959e477c2b9819b10ca0d4c1aa860904aa3d8c28b8e4515a121960cd886110ca0d641b7836d1c2e03442058f3d0a1a2a9c23d87430f1a3a228eacabd24e2477a19bcf8506d60cdc0fc918d0c4a4752722c5c1240239142cf527185c24974937c19b1c12381292ecabd23be2af492e89db14d22b3c2b98861130a066c9368a2905ce0d4c1ab835906ee095470b8f970816432428b863f0ba22b2a936c20722760b5c30e8e1f0dae192c28b847b1ec549768ef82e114d22b3c0cd90ab06ae38241ac825524ba1bac37487511bca3d1c74484030e722a9a935cb110a262b12934d209125948be9178ddaa4cf11fc8b352658a222662843c745210d498e1389232a4c315cc7ed46bf85221afa92fd209122149761708309025e0e040eb891c946f144451b51678c2e459a8a1c50f15353f5e8a1849f09423f5a92dc19b23bd49661038ded8c5237b47e8525789ce1364490525589d22f9a929d0f314c93b2676482d2a43f100c7a34fe19fc21d6a399c0b30e6614aa57ad21f15e94636173918d2179487e2888abaa0970b5c82542f98ae611f4325873f0dae163425282f8a0630aec81851cd805e47322f5c5730f161e3c3a086c50ea2194c2c682810b3a487c2f552519326493e288897aa49b144452f4ed98c463b64806524b8c460b5c76c5249813e06aa915c19b081e48ac8e5524795f649162888ac0a487144c560524185ae48fe08f82f68e870b5c31187429df3014c77c523d9ce23f4231fd2331c8a18fa90fc08f0772100c90f523b8a26460291cc50f246f144c4bc4edd8a363b7270fd0d31c3e4032772c2071dc948d628d851d123d439e87392338ae6167a918c2bb206548be3658fd0a45b027c0d34f579eae05f4129504f840e413c13f86cb8d961d1a915c12d013e06a2913c19b244d48a60cd850d1ec6102c8f68542a44f00ac7b7914b0a16489621081a6a4472bf42888ac2a433144c90c517f8a2645fa8f3c51323cd488616b8fe9840e3fa23b2c7650bd9487e22f842ca43b144c4eb51e98a2647a200fc01f2315486e3a08ffca433143c555521788aa14f288fc46d223d48560d281a72427013c0995211817a150a377c6530ddd483e27392091275483624883d5076d482e1709209868e3dea1a2c3451ef5481e248860aa40b17048da520383420c228f7cab1057625e2898cab112f229742e09130a357170488b4f6f86ae3dbc1a94f89857617a200fc01f005e47ba151c2a306a117be3ae875b0ea2379431c863f0bde3e227c3c75d0eb61d446f285a11f0e46aa900c5c10c3a18e28ffc3791c3147f62e082bb236947ee8d98fa31c610cfe3bd87490b2d0cbe19f832ea3f317042f351f7857645f27d3cfa70c553b9677282f4a3eb14442898a36a2e745948b950658c2615dc8328e30a3e7185c3098a22a3e315dc2e8859e8cab1954253431585ae185c18a51ef826606928f6c0bf229547ae22a8542a3bb47748b191e98a1e273a011c089004647428f3c50f156147960328186a3c7472c1a851e1804e07fc13380d0a3bf143c559402b811200ac8c548df91be144446d51dda2c6274241fc5130a1e20fa346cd131b3a31546d68cbb1b6e0a74188815b01be1a328edc3f9030d476616b9098a3af24d4288891ca3ab44dc1b58193029e0caa8e0c0bf2381474e2bb85bf0b3d277628e851b13b93a167428392a3a30d4c1aa808b2395473e044808b06a947360cb918aa3970bb41778032a393185c30a8a0ea38f41d43f251c596520aec4d749658576259220cc4190861470e4d18a8305760dfa8e0c1c72295393e0928e4f03b546fe2e0905aa37b15dc2e88f891f7146ee818863aa37317043ba87730ea237942d084fd20b546de290905aa36b3e9474351b38b8e179a8a5c0cb039a3862898ca1d057644c48a551b184e217a28c4c2552311175e2e0861d1d0e379c3ba877b0ee60d941b387510ca637942d0859d0bd2179c2eb857d01ce1afa8d7c5210c711b1e36386ed06fe0d641a881ab04aa46b6047827ca35717042ce85ef0c7544fe1b58f850c4a44fa8d4c6c90dde0dfa8d3c11503493fee10388a3094a3fea8d1d1a3234b144c2878aaea34745ac55c51419f0a0dac8a051a193462c3c8cfc207233b18448a7519b960e29e44cc8afb14763c0615d82071e01112e22582faa33304547fd514fa29e3a1a451c2071f66413c2f888a2a32f0d7c7445195933a44ec51f519383420d528c8ca3f06be29f28c7c5210a362b728c6c1f906a1462e1ab8353055609b28c4c35906a9461e3038350a30b37b43144fd79fae1632710c2e706ea) (q (ReplayFast.packedGroup 6 0x155e56c815589ba2a7a00fc557003e0b842c6815513ed13fe2b9916721de13fc2eb458d9132160c2ab858d0c22215c44a8207249d215e30885731fae45da2c6c89910ae160c2ab801f05ce0b5449d820724c2287c24f84a10b1924ee00f8609033614349148fcd0c06215c26a8f631aa6160c2ab922b21e522662ab801f05c227448b18557003e0b842c182e71372185c2b9860903363d8c286851708063fe42e089f890af160c2ab801f05ce215c44c85731276081c8968a37143d24ee4bd896924ce264a44cc8570b06155c00f82e70c12066c7b1850d0a2e100c44c8207225a43bc522489992d2185c44c48578aae007c17089d122c6160c2ab801f05c218247b1851721de27e2429ca3b229226622abc557003e18242c1893b09d2138c48c885710a64694523c19b2456143249dc01f05ce160c2ab86111276144c5129147130124ee00f82e10aae48722c6c207226616322abc93b0aae160c00f82e7148e138c8cf897912c6146c4c190e524012bce103914e948f24ec2ab8583003e0b9c8bf8207225a48ea4c3c2d101a124ee49d85578336007c304850d0806155c7d785171f9a160c301898709aa13a42718d53245645bc48b49878336182428684030c22226631687750ee61d446f28f47231238ba2abc899003e182491485830ae60b9c2ab85490a1e261a2abc50f148e155c7454899803e18249148898934711fc833493b803e226617091e88a9b0b8492e43af8b820aec2f58638803f15341d7801f02ab46842c1401f803e15cc2c1854d075e184449d9176803f421c26a801f0b060ebc8e6819b1dca0d4c89b913f06de05541a48fe2803f0ebc2a68583003e184444c893b8a22225244cc3af0a9a45342c148959552264c1038fd6803f1534178819b0a7238241a98357003e3b9c1ba81f9068201f476482528a9b0ebc2a689f715722254937851115e522561d7854d13ee2ae42c1920f13462a0c3068ab911322254308862d0ee61dfc288916b1bca1bc40cd8e0906a60c241818359025e3f141c0837f1c5e18ec8e1893b09ee06d40e982b50a2e11240d38e9d0cea432434b841d031e34f22a6c583075e3dec4e891430a9a13644ef8ee522c5452e0cd8352a2870ebc7bd89d10b06450c26c89df22c614e629c8a86a2873dec1d789d10a9b160c308862d22c6066c1a9835706b209542a64f7b8b060ebc8438f7b068a44fc7728343060608047e8873f1bca1cdc8de8ab709ce144449650f392f6139c4674f7b875e3dec8a1830304023f4439f8de50e6e43ca8a1c583075e3dec27c85730c22493c19c924d1d0e37bc3ba87730efe14448c087511bca1bc41af90d306fe13f413885a29ef7421c2c183af22960c0c7bd8e090336450a8a5d0870c1a160c1d7914b02ae04bc1848e09033649a28a5d13f1f8a450e55484e712593f160cd848f150e0d4c8c5835706463f1289fd257153a13844895087a10e160c30883af0c5a1dd43b987511bca43ce8de90b38a222ada843c5830c7e18441d7862d0eea1dcc3a88de5237a2bc231fc61103360d4c1ab835904aa18fa432c61710c941be30d813b21a61e463c884b8875f143c1d7504ba1ca46fa7b4c2550ea248ca44fc61120dd19668438588875f0ebc32c8ee50b06227c7b4904b09aa13a4271891112f2081c1a4807d23320622825c3af0cb244fc2c18611113e0ebc32c8f691dca3a2c91b4fad852a039c71f4e8b840e3a2c91d4f699dca47a27a4c33d228119661d78583113e19648f491a50aae184492c8edd1e92265a556c5131559261e4bc8967130e11f48b34f498ba2101232cc5830c22227c0cd9229226e0d4c1ab847b0cb23d2426e84e30a92286c55182070ae6412a7a4c3591ed23eb44c68e891e921e327d6c25506b2066c2a68e229ed30d6430882070a2637b4551851d0f0d19660cd913704aa144c4d989cd13ae14742b98e4513b118fe316854d8eea1dcc3a88de51e8e38bc20185170a150ebe1d7854d0b06227c29c91e9246e1844103863f09c643cc557463f840e18446f691a48a73066c7d78353231614e429b8375004e3eb21d7c5830c2218fc1d79237040e43cc8d2455789ba138c54d43af8b06066c1a98359075e144c2a486110cb225da2a4c4dd09c625da1d7c19b0c22081c2898f6909ba155c2a483af14b53da68d3912a8c7f227c8f4889f03360d5c12a835306b2144c4eb89cd0a3a18fc2e889d48a9b160c7b490b3150e48dc10385130a9a460452e85491c3d42ce2c18ee70a26153426e91429ed3227c8598f69150f066c5438faea167227c7738f69a2c6273a773c19b24523dbc2fe91ed0a16069c2108ee69db3081c16b8ed89dcb00ac0cd8e0923160d5c0fc9270962b0b5c7724a878a723dba44fc513113d291e30a8617145527ee10982190065227e44f91a513f6227c2c18a8709d2291a543c337068a2444476851b1c0a08047e8873f1bca480448d4a478c2221924fdc89f234a227c2c1861113f60cec287891109d218b43ba87730ea237948de8aac93f71534274850f24bd1536287923b0a9a297244fc5830c2200ac0cd835306ae38248c5835903f20aac1848027025e227c1b7927124aa3afc316840b0ee643246f28f68913f066c7048309025e37f444f8a651232075c27491250672289244fc19b1c120c240978dfd06ae0954308889f23da0ce47b7489f8336) (ReplayFast.packedGroup 6 0x3fec4cc4103803e0be4059819b06a60d641ab81a7231607e41338ec91c12473471187731bca38bc28b90c9083a48542b38f57034902ce17c80b302051d0e711877b0ca61dd43a8857321de17042f4859d09fa47ba081c1030a2218fc3a18b070c2218b43ba87730ea237948de8b028e87144431189991c460aec3bd86530bd2171c58046c786be0dfa31fca7914f6188e2e08e391c460d643ba8f6906a1145656a851708fa3852081c103159a29944c082bb1c461dec32991030bd1040e2b9810312f2260c87785c11c4613f47a541038ae6145408145398b823e9471145158cb211ee1008b10877729745338a450c2217047118ded04fe17a2081c573077611ec5588a271bc20d7c3ba877302061d446f290d309fa3d1c138865888f70aec23d8e9d143911ee15d86171bc2040c8ba90b10eea1ddc1ac83b908be1d44363835306a2068412a921f08590eee52e8a67141a291430b85c10bd2388c929827f84e246e213ec3b92009040e3288de081670be40cd8e0906060d4c1848e9f025e04541ab82ab04aa462c0f18359003e22cc2eb81ad0a620ddc7b190c9034e11ec201841d011e02cc31787750ee61dfc39087511bca1b8437884a71e8e0ef41dd8103135a25d44c687e112da234c88b90e30b9e17341c0813b03a6122c18941038c221b1413f827d0b0a1da471c8e2f052e112428a810302020b747158ccc8a2b145445f88bd152a192415c86748a2b0aec15e88331062395a059c19b06a60d5c15585d706ee06b47048309025e0d6427c801f0a8e18fc5668a6510aa214451289191c7244940e985cf0b9a145405942f98a720be47e286228e4f13bc7e44623803e0be445982e705c215362a686230a2229f44ce8a3f1616464478046238a2227c22a6c985159e276c5148a69156615cc2fb42f985ce0b842ff82d50c12007c57586410c6e188c2a68fcd1f5234f4288899d15ae081c17c454d9c920b845538861159e1c74559854d0a421d0a38ec2e105de18240cd91df0a19188e32089db141227944df857308fa188c38e872708e6155c2b588eb0a2e3852575c2e705c20b547e3858d20de160c2b989af15d62c2452b8b29152e1484918506f85ce0b841778609003e066c7b1850d0a62023492d458d930a2b3c5148a690b1a15cc9364fc79396276c5048a0b13ca26fc2b985c108fa186c7e345838a222b5c23e85828b1b2a9c4c28acf14521634559506793e214444ed500f803604cc0d14ff98a2229e451d835f23353f8e5328acd1302275c51282bb22f13f7e28889ec9f8f3f1c88b458d890616327e6c19b244a1432459c52d1f5d14e629c88b2936326c41038a0a8a7314e47e2c01f1f0f11cc36e4ee78e82442236ec64109de15b229cc5391dca3ea477285391c6e14e47728ee70d9745b42888ee50a72007c4f88b0b040e1b7451f862508e60aec4f88207003e13bc7c3808f0d953e1e00f8f7b8ace15b429986330c6244342174ee79dce38da7b8c5170acd3b9e00f84731d1627ee28886250c1a4734015888706720c141818e0913f6068480783ad08593a2e8b68511232228fc585861d1d153b9629c8a69159e2acc4c28ed915a117de103861d2276387c16b86df09f617da76cc2bb1d3b170452285e8863f00ac1a9918b06ae0c7c0fe91e09ceb29142f34b1186720c0a459c8b310ae3edc4598e9d0a9a2c442908e750a221d0e30d857315a2276c2e086390f161e343a88743246645845144e758a420d1419b851115a2247451485c1027639d274ec857003e1904559899d15ae2c2c30d85c11d3a27c410382f905ae28fc7c2836b04aa0e5491982b31ee13a7642b8ab315ae11f400f8641068a0cdc49a8a3f027639d428b84730ad539d630d87910c7122ce4598acf152e144458491c5135e066c1a9835706b209540d3808f235209f2588c511154d1b2e7e886cb050122ce5888e750c7714442f5ca7d133a2b5c58582bb0c36170474e89f1040e17ac31d835906a2095445992329d3b2b5c30d899d14fa4734745835923220d4c1a8833b032607e40a7833906553a2e2e082bb237539d600f819b06a60d5c1ac82550556175c29883772192100c8c18f470e9a1e3c69e863b0b822c9a69ec61b0c3a28d2588caa7130a29a4568861b05762c34559854d0a420ebc100820713b64824181891d067241bc5144b0f88aa39d2586c01f03360d4c1ab82550556175c29890c9034e100c04790b91e8d291e28b856a948b17042f784fd1f0d28de3a8926292771c34389489986ea0ddc2eb48958a2e11c42b5488f817a151242bc19b06a60db41b785d78056007c0cd918b1c2e009c068840b0a5e43222c6c5731db1160e51f924b2329155e2398ed48a9b11fc2418aa6803f155c00f854d111a223c5888ab515b2139c288893715de066c247850d2456160a2abc01f0a9a22344478b11156a14443088aef0336155c30482d505c214344f9922b1fbe24da2c1cee50a71155e00f854d16221844587862d0eea1dcc3a88de5237a2c322a6c01f2486007c2c1854d0aae13a428986092432211c4218a471229155e2ab85130b06007c90c8faf0c22145c3168ac30ee637948df45578a9a182400f9229243115362a68583003e144c90c8ee50aae2a7c28e90ef1585153600f858d0a9a48622c6c58d003e14e490c458d8b06144c00f855724322a7c0cd861121f1)))) (q (q (ReplayFast.packedGroup 6 0x13fc18f84d504ce0b9c365458d85f20c7c1738ee4863f02cc26a82f904ce007c2c6831f0e3a3edc1d784730aae3cdc31991c10a8a115421583b90bde228c7ef45ef9146275a18fc0b305f2163426a826705ce007c18f85ef08e6159c28b863b09b2412c4c7463ba096260a2f7c95f0ae617ac2f78ed90e8627622f7c5731382299c52d82070c22170429085891ce218e22f5ca5d156247bc902431f81660be426a826705ce0c7c2f5851113090c7e17c831f0165163626a826705ce0cec27f85830bde0ebe2c684d909ce249a133c2e7003e066c1338e1706ae462c1a9846f004e457a18fc4d5063e0b9c1d7863b05ce007c0cd8b0d04ce385c1ab835320ea11bc8af431f89aa0b9c19d831f09fe17be2f784d909ce247c4948ed911fd17be2f788951db22a94473c4e11235225652d84e111f917be48884e115350ebe5348ad1075e0aec58685ea875f276c5348ad1154e081c30d8521075d099e0cd8357231626f413385d689ff135427f8985063e38da27fc4d5063e17bc7db448986060c148c68e0906ee0dd40d084fe863f0b9c00f819b091242ac70b8e0908de0ddc18f83028bdf135417385ef1dca007c239848905ce27ea2f7c4d5003e11cc244833b05ce17ac43285c10ace145c2f785111f1229a2432cad112a6136c576454d94ea136c486448985ce066c85589bd06ea175a213cb0f085d0be617c80b30912109c2a6871da4ca26022a6c95f134625bc38e8962884f1354213448990ca0be405984d5003e153421388951fc63fe4244851708e63cda244c489139122564af85730c223f4c4ec89c11366170438ec35f1bcd109e00f819b034e1c74213841d0a2a43242fe853e8bef46fc24f921b0f1515362a685f68e87081c86f45f79fc618442738af311cd153600f84d50a9a22cc239874312be17da3a1c6090c060bbc3a1900f00d6381c1ea91cb013e22524afc611119b127c8ba45f7803e22cc89885731166159c28b895f119a48c42fb495f941a289c4d982070c220eba2fbc5f713b1219600f80b305f2219417084d508e6159c3938517238218cc7b7920912be26bc27388f7132224224d7ca65144a26461af87869267144449949018a2224024afc4730c2215cc6f7917504020ee418481a10865233630b857314ba299c9298e45148a17048d84865803e13542398864805300a480745838b06136427388cc8b0725dc27088ca8a9b160c2a685730b1b2a8c27089188a9b15344e68a1b040e3f6a2c1c4d909ce249c46e922111dd153630a84e11fa6236a17cc0b312be007c17c88b30a990be626a801f05f2160c31986310e3a14fc4c886091ec5160e00f8473135d0be617c857320ce160c2c6471d833626f47b786090a2a02348ff80c70e3926f600f91ed0acd26be26a856d003d268e2e089829323007c0cd9227034e14fc20e90c892bf0b8405984d5003e11cc43285671dca145c4af8a57152e4714819495f91663a2c71b4895878a10b2432c2e1003e15b42b3863323823dbc0cd8545019e11544329203085d21961bc8f53219d214e4c2899109b623523a1c4cf1e36132231fca17121204ec53845a39f16069229cc255066d14560cd850c89ff11c47bd43bb8c322b9a17cca57152e0d7c17c43378806168a17cc9af1412295c5948f01152d09fe1019233080609548c9842c840715cc2ce410388e61002059c0b310ca040c00f80b30c820be410183bb04fe18242ff86371f9a214a13fc3bb10ae214a101c103003e02cc17c82e110ae080c2888611068a24c451d8e230ee61c9432084730e4e14542b54203803e19045668a251bc21dec3b986531bca080c22f856b0a2e441c56342038bda0acc1a183968207007c0598641020617fc31b82e705c20b54304857305f23f34101827f066e18444d141038166040c42b801f0c820be443282030e86215c4328203003e09fe32085110c7e452429c89ee8407080c4bc89830f9a255c27f8962840709fc1014865803e188e320849986d6402213fc27f0c4626ca13fc617229209fc4ec42038c46273a081c1030166007c32082f90932080c3a1c511066f14e44cd420389320cdc00f86410406144431fca3d0a7343ac29c83592185080e24c85110c2e080c3148ded0a721dd42e08a368407185c00f8e490c82220c702862d1c123a143b9819306b20db46f2820289330cdc00f86410932260c4b18de10ef6194c87785c10a2e444c2f34499866e12644328a270c2209fe711853904fe37b224cc8651439080e44a863c820749bc059c2f901660b84173820320de18fc24c85110205126628889d68913281c4af92311379080e10180b305ce0b8416a82f909121264288874289333fa4288857312ce185c8b3849922e926fe2888a3c8e8715cc4db86171bc245d43ba84990ed1122683780b2841304ec689420381660be416a82e105ce26fc8378743130627947f485730fe21fb44d986171bc237b48ba87750412080c2448768947f2bcc4eb49e5939e452450e49bf938225bc8a48a0c90a7144431fc85313d90eee4eb81039302452451240b385f202cc08183bb0c7e25d44c688bd91a6081c3088fd68c7f2b344c189d90c47184492c43bb82060be405983bb0c7e188c45e49ad857614e231fc74313ae467c4c043bb8c7e144453283bb12dd26362888b0692eb14444cd48d38a2227ba45ec51113da) (q (ReplayFast.packedGroup 6 0x18047b1489b8b7a1012448c5930809223603383111a2921d61dc845f0801146e0f4851d0a36219a434c51d10151fe63fc81e910d2019c0328875030e407a43ac51306921ea2434c1e910821fe40338065004a00640ab84e902662402420c1e9107f144c430482990c214447d78886901f144c3f747f983d220fc25f8fae8f5f144c0f4c06b00ce22740f488691122226c41487f910ea189440782d70b8e3a1c27f87750a2e389c85a87af247e2102414c8290c0620a4304889d11362244309862b0ee637940f4886900d6019c6464829991e20a444e88910c2618ac3ba87411c0a22341008f7e991f227444d88910c2618ac3b98de503d221a43eb9081101d21d644e889b1122184c31587731bca07a4434806b00ce210443a8c8d89a6145c883487583d221a424788748faf18943eb4bf98a2e227a43ac51110e9225e7d1862a8faf0ce481141e983d222422c2c06b00d2365c25a8d9e83d307a4407889d0c2a18ac3ba87410ea2226c4468f7f040217243fc82070b0a1f5a2e4c3391bf9161644e85c7112d07a60f4889d0c2a04ec3d78585068e18ac3fc877505ae389c44682f7200a129442045858b0a227430a806900ca094c159889d00d601a4032862b0eea1dec3a08653113622347bf85e9200a17b42e480491dda30fc2c98c4e8b0b227430a82010c561dd43a08f7f111907a60f484d517f2227430a86290eea1dec3b987410ca61c94646884108fa429425c84450b0a226c448888d0b263dfc2f38c0d80763bb22c2c4d5113a019c0328c0b06820d1c12483f3101e1fe46018c0d111a16148b34c8d83d230c625484f68707037c06e8382917b038407281708f3b10e477641e9913a01ac03381e91a3e12a484d41e9913a12a484d8c3103d20d1c3fc8341101e0b5c44e861500ce01947168115030507a66188bf9113a019c03287af09c2304c670890101ba07a41a18339060220a44078cef1bc6079401d877300e6379432d8e5b2022445a0f4c06700ca22743d784e118262fe467080dd117a18543ce87f91bc638b489587730bea07a401d872500e612e432d865f088a396c7de90111c71321e2228fbc9863227425480672136344a5fcc06900ce33cc5fc889d0c2a12a41a08347101e1fe416b83190cae1dfc84d862c97f3019c034889d09521ebc27084f719f12fce7c88072962301ac03284b502be2fda44bcde706b20b9c1a8825504ca48cc44b4b0fa466080412a828687230acc1c84b0d95ee09948c34af78b723d62579c4a92136218426b889c95d718647be4ad7852e3e3253ac15914e92ace0518f38956319042b54aa9839a37e2551c5b71fed2a6e06b8eac812b035404a4a9781ba3a9253cc05f20c51dbe2c9876f202129d60d888fe94bb00f403842cf859e0b240684a578b7a179a522c5bb0c6d28fe748862a8f0b36b46c58c910f0a36723a1c4b51b7d0ba617487428047022404580bf01823c5c0114a3d82ca05646044a3b8d2e19721ddc611077528de28b8568943b0c4468b4a078356069c083878093f7015409949e5825206a22f5d18f0bd62bda248c033032e47421dbc491076d26f63129206935f326c613904117e5268e044808b06ad24460468910931f07341a9495792ae36ac64782751b09255e4ab827104ee32324abcc8704e6360a499c48f200524c61ac8de6925b070c0a749278086435a490c2e10609247e0e1810d02990d16170834492230eac0194901917a32c45fc815f193d23fe07c813e917b22f4609816519c122f60ac815b18610cc6198832d0392053a447c0b9111d0eee30d83ba912b354c18d485ba3d6143242bc1a10311214630e8f728f9b0cec16f833386660caa088c3310222182a3a1c62521f50b96095803285c70b8c172803285d30ba43a1431d863a182a3c9c1cb030d1d0e17580328e3b367c62b8daf1a2a1d646b145eb8a3a2b5a17cd0ff0bd509fe13f82f88927189424982eb0c151b2e28b84fe8c77028c21745f7825e0c2a2f7cdb71b5a0df46b045eb953a1484554458da46a24b42908920832b065428645618212042c305454d838e069a292c099034d13fe872905a89130d7c71c447b86da3c4a18fc5b920010be62a68a6884ff225426c889509ce23fa133cecf072900ae00f80b300563e1c00f84d50c8215a48e0856d08de15140cd8857034e17fc73f402b8166135417c826700561c7405982f90056007c2a3827f063e11ec26a82670b1a3f7a23dc01f0a8e135418f84e704ce0cec2888930863f2b345328611147e0aec42888550676246474391b50ef61dfc2e685cf0ca61bc46ef90951c22073c2b0427f8166135417c82671f6e00ae17c831f01661354133801f09fe00ac4af8573130625e44d1896f0f9a184413f863b12ae14942918e871bde46d410291b9057e1afa13fc6110ae60b9c2398e871bde45d46f3877504020ee41ac875104fe0c22015c4d504ce007c015847b091222f22c6c49f1145122626a84731ee217da23dc4e709aa099c19d893309ce240415d849f1ffa1d042e090b68057099c01585eb08f6467c4ec447b85ce3b648cf89c08057189413382e70056007c23d885b0672122223dc2e70b1a11ec15d8fd1245e1d1c12a86f10f26433a2c6c62504ce0b9c00f8a5d0b8239d422f833906060c1470481a11ef513fe17c80b309aa099c27f8e37130913fe2c680b305f2) (ReplayFast.packedGroup 6 0x2a7455e8ab513a205241eb919f12f60a1c04c8f5a8deb13545c78be5171901d607683e507de1bd402380748deb2cfc5c38ba917762f5c06e82931b563cd45ee8e7917a901d625186f516822e2403a80dd0cba19fc37b8013077d1bd6251839b083a0efc38e86f500ea1bfc4348b428e3b196c32e86ff0dee1c745eb886917b11c76251871d077e0e745ef479d9cce107c3ce8b39168a2d0c5a08df70ab210e46fa88688f3b00e403a865b0dfe1e744348be10ab210dc776479d97be2f8c2ac879c9ccf2e24598803900ea196c37f8869083e2e2a701c5fd098e380c7c583d90a192f962a8855917c9394e7a088689c9f0f7c59f4a5d81c22972722c4a109d9326e2b88c9a947f185c51f44cf899e18c42b4856d0a6a11c271bcab709d2245a49cc4e309ce24e249ec4e309ce24f20a4c149030538c608a81a29c5717fc4d144cf8bf217f4033806b099d248e27389229c33047c4a94e15808e1c72702d23d117137e62bb85bf1f4d2c3e1598b0e85d30ba40194ce3882643224c7c1c7131d06ee0db81af0376338a6fbc0df01c6039c6174dc1836e06bc6004d5981c203746ac47918c361e4431e4db781f206c47274daf8b82167a45ec43d11792b9e35786691db52536573894d09b62b2a6d5c4472195368e06a80729b0b06cc072867c9b0740bc7f5476f888e1dba44bc8970bd93416821816b02be344a625cc4b02d6057c6824c4b98120584625413f81fe04fa6bfc0ff032135e673381e09ac706c40af806e998f06cc6634bf1874210fc1e74a3d8396054a2a1c543147a2fc237ec6970d3d1aee0f382710d7519c637e86709aa7039477f492d821a24b269ec04d02650f6622983b107b118e67a283cf001e0054245405f80be018418c451f8b9a147c31c4d25820a0542690c1c902a5346608f902a9a2b037c755807299df10dc2324ce180ae0872666c561026532fe28b9032997b182430184cc919f32dc46784e3119523564c289a709ca235265bc4e909ce25ea429c58310a532ce2f3873d0b0d0e466f391b506b20e42650c5c7212e3dfa64fc43b03823eb264dc5c70b0e1cfc6f2871b21c6165c64cc359043e0cb2647d0e31ce23dfa587c5730e8a1d34587858898c317044988395056646d22ced10b0b39317602b8910982b0a4c8574af394fe28ee2898a6093230d4c2ff8355011618dc2db85bb1c312406134825d003d22f60738ec09137017475a46d581ce0b0c23286e70da9220e01c80fb01ba064451d8070895b06fc25688fe90d310fc1d083cc908303ec0d78190901f15440da8eca8cff00e433f471d8736191e25183be8a8705940af8c988a3b037c039422d80d6019c67084b51aed07560f4880f206e210411684d5019203142a181e90e3a075428e888302ae05fc1a088690c8d220e27b822c8a3b13540f480c9018a150c409833d06821854035806900ca147441688830f6d191e44d806900ce019428e8405117a33ec6aa8c470c8e32da45ec06b00ce164c6308d791a4232f4323c0dd0ec600e472941d5845a210481b871d09aa07a483e87731bca0b5c8cb81d50692323a0eac22d09aa21040f490370a3a41f43b98de5019203142a1806b00ce01940ea87b7220e1f020ead07d0ee6379474483650a3a10143be873b0d221b8430a813b063230546908891088e191c45e81d50ab51c7626a81e920fa1dcc6f280c9018a150c38e84d503d20324062854320fa1dcc6f2806b00d2019c28e8e891b82367c1ac88910656204a38ec0690a3a1c74744482980ce40f44148cb302be3282414c15b02ca338a116c829019203142a181e900d601a403388410c22240471187731bca40dc28e8e89208e375c6d48d251bee327c14e84b3112203e40de815b027a07bc1164901a1362102446c19b0c120d4a414c0c9018a150c0f4806900ce009400c813302ae40dc28e904715e636a46928d7f01ba06c475e851d113e20fa38ec88d1b3d146e0f4871d1052138c28d909b104207a438e882909c61354312831b0a2e264440448298a361c7430180c9018a2bcc41488730a8218945434829905221ca38ec71d1081227664781e88e3b07a4287871d20fd1e9e0358067101642d43d2471d92021e9c28d860f0192031431687731bca22742548c9b0a861c74416910710691c76186860f0c5a1dfc378806900ce019465f838106fe0acc38e83231b4631743ac8d18997f01a4033835906820caa64dc1e92036326c307862d19631dcc6f290d28447088c2cb4c9b83d2146c647c5131041227644e80c50a3607a43d390350c0603240358067216a2a1c2a0489d83d2180406480c50c4a150c7b18c8e8f4f07a428d860f01920314035806900ca1e9c44e8c9b0c4a20942a188829937146c3d3802500320d2c0998ca898af20941af880a9867345481f8c56913b12a406480c50a86326a441c89f080a0a840eb8d551af230cc88c8447112242ba3d3c1e90a36180406480c50f4e227c1af87a50c4a150c2878f630f591fe622381e50edd146e3fc889d0a3607a442084050a1e21f42e388828ff31fe442081e909ba22746474c9f80d2019c6d483111a49227606487f9018a150c44e4c9b80d601a40338065004a006409984f71b5234946328dd7197e056c44887b698cf081c7bf4c6180d60194630859318cd323e2878866991b1df4718451b8ff2146c480c517113b))) (q (q (ReplayFast.packedGroup 6 0x3a62771c26b03fd3b660cd918a855f3524679815f187d08d615782349d9f171c8da475f8a2626144bf85c70ebe153c27f475fa36645743af4ecd88721192338c043077e19c404943d7840e1d0471383d70b113b2e260892c9d9306c40ed4ec582ce3bda441c165110539fe2608a3c8887110c73f44ed8b8248ca1d1c4450aa212ac1e683a309d919fe07d867e9d8311047cf4ebd97da10e48264a37810a28da75dc10b22353ad62db90588d37010c06b869a8bef0d1c2fb4eb38b7209941454ead8e82389c7ff85889d57448c57d421b8262086a71bc1151f052b76317816d0d221df254ec5bb1f9524fe10a85c88437086c7ba44df89be24fc27384e9153924e649c8e36927f137c49f8adc954f11cc219493f89be13945534913922624fc48e84d712553a960e3921697cf4284851491397ce495c4894be789c62f9a659c57119652fae14c8bea82c734140b1427984f23b8c17a4ea18b7e179a71ec0e31c793a761dc840315653a5e0948f829d1f168c0c04e8b8ae6459a68cc2d71a321dd46f14e898b7209942d9432386460e241bc48958b6e16ec00f463b8b7618ea28dc51b112939c60718e709d0b03947924e7f873a3e6a73bc5db0bc6115c2d94e75810e027c2484be183622f8252dc4dd09c6296a739c71508c5342601e8bec845308a401d8d089ce30a5c7374e6788723aea262c0d300e50c760bd814f029a12f4262831c9cc306d47df4e51889e157429e4be597ca3b12727c311044900c6018801d004a4742719c10f06a532de0da8cb69c6310f41508e6e879f111c2c983ce9c3310e47874e1181ba05ac0384a7994f20f32707c4b507a1380e070889a9b0710dc1ce84069a1339440394cb788763aca64dc1b3052a1c2a643c083053639ba633ce51045531261128e5100ed30e60e5814e986f004411243d387a6164c3838e4720252fb6070807297d7020c83c4be98b26111c73686b1079e00548084be58002003474b43d38b260e6c22383d288cf039c21e85e508cd050e0a18ea103192f8e27384e91569058e6b08c2702c633525f0c0dd1ced235646788d48283057c0a04bdf99de166c389870d080d2f760f2868a97b7398453c8bd980260f325ebc357038a0d425eac9b912d2081c520484f8a823f5406847b98f72139c42748478f6a139c4234b8f81ce1aea5c4cd8321a52af601b8ecd1b452ade2f185b0952f356c0af8d088907120c8a94a37887e3f92487c08b01123c52139c90f04e62fa41388bec84e709cc13a8c388b6b030c060808d011616d2426c08b01122132487cbeb186e09dc6244859842a17da424d1851ff91e76219842f0772100c7f942cf8b760b241678471081610ba3a5c40d08550ac615885ae8e5718345058e1915a11ca62cb8201043e094a38ec40d0b591c6e22b85068aab183440487a5023e1fa2275c0e101be2efa267c1e503da0bd2114c1e50451132630b8e7320190f5e2f982f487471bfc394425f833644da03ac4a109aa183403a89cd13b6274c4ec83a313a901d626480750c6a097c48a891d122e467c8aa83d71195097e12f816702d213a45c18ac50992097c2a380750c6a09441248b33040e3a3c46a44c984be151c03a8635056613240b384e9158a2b445658571099e23541668a69070a1d94375845f0e82161c0518e32899f081c7bf87410eba15542f644c980ea097c48a891d1236245c159919f227a232c3bd877f059a194c37888fd0bda15641c2425f80ea097c4898abd156a059c55b84c9056644f43ba877f0e821bc41c28a5f059a319c46744c984be01d455e8913156e2ad489e919f0eea32dc3a08ab50c6a028c7f6828d04023f441328ab887af0804747425f80ea135412f890f122a247448d8917074715c438e8e8684bf059c12f8aa100ea2a9c54f919f0b0644f43bf86f107460acc166838504fd0e8e54f8aa722aa080403a919f0b0618d4747425f82ba18c412f83a30c223a1c3b986e107ae2afc511919f05ae0c5c7b9897f06b2298c166839487af3a1c3b98de509aa18c41eb8ac3146e441a1ebce870236045c26a85710e3a216442e879c8747046c08b8863158a2b442758acb1452217c39483a30c8a08141108aea874715c430c85c70992161c39f871b22a60e8c2ca425f8236045c0b385f90bfe097c4318ac515a213ac565885f0b8e1cac39686190ae20f5c32484c91936161c19e873f0e8e29a46f2871b0de238441c091070b2a321c2cb44c98ae218641cd839f21061d2c3a0876905e63dfa1ebcac505b20f5a12fc4d50bf218c42fe8e870ee6379412f8abf1586441c28b84c907ca159212fc4d51c62046c08b85fb0c6a467c267881512fe21243ce8573158e4674100825f0b5e0a1c2d9845709a11e7674387750e821dcc30885871bde0bcc102864b073e383a267ce870ef61d2430885fb0c6a15c438e89830f3a0f1c2ca85bd22022b342d7825f84be133a3cece870ee637942fd85f90bfa132428b84ff22d216f457b8acc8e3b1dcc6f2877b0e9217e42fe9083220e0f1c28b84c88deb0a4c11341898cd242420a4c43908c502661248b3a80eb01f426a8157022a060c0c483411c56423c11f8249049a01d404c81490f3a10021ebc2052089052626a86310ada0f7c7018e4f170e2e6c5ed86f5036a2a5a04cc4d50c6215b408a81831c56019c31a860d0772128c2008e030dea) (ReplayFast.packedGroup 6 0x1a3426a84f509de1f0c3d5861520fa11f43bf86f1074a145c25b89af015e16162c28cf2815f01c433086a30f2a01ac033876d015e11140ed8d0d13fe0e024d7c0dd01be44623b6c0710cc2197c3518fbd0eda0e0225bc06b00ce019460584b5189d0e9626a907d0efe1bc43b987250c2a1e542a3806900ca12dc25c89af07020dfc0d880e303b61a8434e865f0d1201c43b18c3f225a459c1d28fc0935f1e542a3806900ce019402d8359037a27fc1958c3f0b0a1e942ae835b1a92366c06e84390d651a362a3806900ce06143e1868d0f560c6c28b878706b20d7c4d749ff80d2019c1ac8311135f0cac3d2468d80ce019430a84d920fa344c62a877f0de21a340d880dd1df51a36034806700ca44641c082b306b21a3241cc2f10b9e009400c8839135e27fc54b87ab0266136465d4a9780ce47924ffc5cf1072019c03289fe935f173c41c806700ca26bc4ffc1870f8526be18d851700ce0bc4032818700d601a40128019026632e465a87b70b2613fa41cc2f1004a0064289851103d213d4099902d0f5920d627a87ae8b9f173c2ebc15700ce01940128019026626ba2e7c799018e0314034806700ca058c157902509aa175c2e7883910120de441a483980d2019c19583591072212a2e7c06500ce173c2eb816309aa1e6444f806900ce0d64195851106be2034388c2e12295173e033806502c61e64388815709ee145c5ed89ff0a2215ac83d8a971a22151c62b835f0f2e173c40c4bdb82ae019c03281630e2211cc27b49ff8a2e4094033806900ca0abc064832b13fe3bd47b185111e1e164c43e471180ce01940b184ef0f5d175e43087af195237f417f88610f3e019c03281630c1a031c062854709de21cc288888708e6344446185cf1866157c31b8a450b6e175a2e7d0250872019c0348065055e016c25a85291816335406e84630e261c44386870b1ab2173c14c8d0f1e1e3cfc67f489d86223e8241cc5931c7120d61af8a96905b08046fe48259a0e36c42578db2867f15c419f482188e607a23ccc89d106a1e6441284ef17b51e6641088351072184431687731bca34b46938821106a20e43cc882d0a4e14a406480c700d2019c03285c7221e178c63184b519fa305c1f983f9053a346c6998d2298c701ac03480651b4e318c14e83f307f2374c6ea8d33807a380a693c821106a0324063806b00ce34cc41685c70bc6376425a8d269a67208441a88390c2218b43b98de51a5b441c4164821907220d426a8bdb104a13644104bdb8636145c41c911110592bc61dc84a694f3182466b89e784d60d5a4bdc265105e0d5430382e7039a1e2457b418580ca019c0c245498a92262426c897a93bb277479989e6937b18c42b249138c620e5a223d0b315e1003e5ed800f14f10f4622383d085d326f417444df89be244a66bc497092a00ca0ddc5bb154d04d609a81b1037606fc6994cc78362354a2cfc62b0eea1d443ff82710b3d1aee30985bf227a330c8aa87ff0ef61aec32980e70bcd330e3098df895b72b6c58b8aed09ae2b4212cc1eb05320962660ccc1035e06dc6684cc1a0be330a5ffcdc1183206c45ff42638b72160413185ae837306e40db81b1037a34b20dcccc1035e06e466b4cc1998e330272ac2651ca9239e26c88e69e83022c8624f3981aa36aa799c52113bd133624784cc946b105478d44db9e66136c47d84d911dd136e26d84e714693cce4768a1b09c228a2792d1cb1edd3c6e297850a9e2f00e406e816500e13bfe04182911cdd122e6e78d8b1b9236fc2458d9c9d8f356476388689c4b0ce47124777870a446437585f18be240aa10bc211042e00ca376c3810dd61bb471387771e99139658b84e515a10a6e14e829b1b1d36b60d78dac9c9f186477f49c99d462722441c1af1105383e14e8e4e9b4711147074141836205026acc43f20a9216621c8f0c854f03cc15344ad868e2162175c0df1ab1057601b8da2805b0574256401b805a006a088c2eb0221008e046922a8037006c0114ea58c82401a6dcc5051d4907d602981f49b5b035c0ed413f836e04fa49dc4410aa60aa449d876a986f15b4319842a8eab1a243588c371e65122e3aa848b19211d560f290111cb6196c0208bed18aa2b9c1278dac8917079480886b70e12164c7338db90916107c6e2448b83ca404435b85931e2e1ac436886e7053e111c1d087551b5a039c56b8467091607446b04f1783ca404435b87090b2601fc0428c911b8a10746e48e67083e36e23aac59320261adc3848755049e31526fdc1c51f2d2b761c58636941314146fd4771853e1dc24ffc601215927de1fe83f720ad27b615b85cb0bd1275e159845f0bd92726522801e930f04ec56e45318a6248744fb45318a622822400c47308551ffe7d2862a8a6327fc28b878706b2275c28889ed0a623c5c4e482e7217d14c64ff85310a5e1ffc4008f150596261a78bc511229627b278ac641072932362e38de693ff11cc646802b13fd323682b89d70a2227b479b819f13f63e0a391c723191908262708208846b08d46ee83508ec30aec2e38761220d3c4e252900496533c4c59385d116513c4e2e085c716492a5e54b8c4c9e1f359468b815f18b13c0603f805d01aa41723b8c4470b261dc277fc5770ba2165a773c5c11dce3ff22d9c5b30b5a0ab615685e29dcb3f842f34cb38b8e32ca74ccda301aa)) (q (ReplayFast.packedGroup 6 0x74c0e7863917d60a4c6038c09023206aa000c0c9018e01ac03380650002303c2c985e3182d0006081879905d6075c0e781d3015e09f40c1806b00ce00940b2800108d600ec14c8c9d0f0633aa14cc4d5053111ae081827d09aa01cc32e86650d521b9c2358299030602bc0358067004a006464e8783026633ac1788fba88d7040c0f4827d09aa1e64309862d0ef6194c035806708e60a6468e843d1f1211aa14cc4451121000608180af04fa13543cc86130c5a1dfc378877b0ca6060c0358067004a0064000829900e6197433286690d521b9c2c585430b2206ac63881330b260bc486c83f91f1211a4639459180fe025444d829d06fd150e13e810309aa1e64309862d0ef6194c035806719d631ac2c980910a863e24234458b815e060c012878303550a660c180af00ce009401d803703561e0c6354001820609f426a87990c2618b43bf86f10eea1c843a082990b221a3c000803b007a162c2e7810309aa016c33b884308fa129a347c1030532164c13e84d50f3201cc32d8e5b0d1e226c006848904491a3e081827d09aa1e64309862d0efe1bc42e7c29d05260dfa2a1c3f919d90a660c180af018e02dc0358067004a32743c181a119d6332401d808111360a4c14c8d0302323402175c06b00ce336c081827d09aa184c316877d0d2205c40b6803905d5146e042808119950bae081818300ce0fe41f98cdf19b210e41cd8ebd095213dc2a38eec84fb060c05788b70f8609f44308115023e08b4402427d84fa040c0c180af0f3201ac034806700ca009400c87c303ae07a4277887305d6057c09d881b067204cc5888bef17ee20a42c982fd97fa09342a1832906fa2fd2175c79904fa060c3e181d703d211cc43081030f3209f40c187c303ae07a4277887308fa187c26a80af0192031c033802500320bac38f8de50e4a12e446185e30a42171c7dc888719460d6409982fd22950bae08184ef10e611f426a80af0192031c0338511094e221c1dc90571c1a178c12691c71652341a13ec103107e07a443084ef10e611f43cf81830f8602bc012801905d6206c19c813304f90bae30f810309aa060c057806b00d2019c032805b004a04ec6688c0119b632540b68221079216443c1868f199e1da412683f900760b741758bf28637060c27b810284fb02bc1268249194e16148e3422d84923dd2114c20122aa1eca081c799015e040c45a818304921edc45b822d08be09f443686151bc6138444b877b0efa0adc15f86530e76179c114831b0a3508a6035806700ca08a462f84b5182508a6035806900ce173c6d28d1f1b1a04ec11445cf80d2019c6d584b519f1146e035806900ca31946d48dab1bad0c6e22f81830f6e1e6428b882103ae156a13ec31b0a2e01a4033827c845b040c116806900ce21b418d851704fb1e1c1ac903b2052204a116c22d015e1854315877f0de2093408181830f6e09f4057824d020609243ee909d116108b630a810300d6019420083b922ea2282081c103030602bc3cc806b00ce01943e188ab049a15c4461851b0fca471c116451b815e09241e9c24d0b0908b613e8c4b0eca1bac22f87411ec21002081c10303061ecc3098103114e02bc315877f0de2093413e822d0fb109f63cc806700ca0aec6259094845b173c05741038a3608b43cc80af227a040c19c88190ee6379488b410384fa040a0eac47303a908b63cc80af227a146c3ca877d0e7601ac032827d0802092422f847303d213a40eb855b188a351c6bb8d73045a0f4a3cac1830f81146e89e877b0ca61dd43a0857100d601942c383b90802117c8d941038206075628d81d4820701ac0328102830702bc1a08182896f184c2df87fe874b16f47c443479f6622820c1c18310c2060c1d28347096e185c3f7876d8c5619563ba8e270a4f38dc70e4347815e0d1c0c187cf074a185c31587750fde0f5c4214183874a1e6429382b30caa185c3b684b70c561dd43b98e271bca060c3ca87a7114e45242c287e28f4f1e6415982bb0f4e16143ec47a78c2e18ac3ba8e271c3a161478987dc8f2b0acc40182bb0b0a1f1a0c1c06700ca13540c181151c3a200c84087fc8edb092405746558a4e0acc05790750fca173e1248585814616ec146452982fe3e0a293c0af068e14a41d287af00ce019427a8183022a149c45b84d920fa1dd47138e1d0ff9149e27a806500ce060c08a80af08fa01ac2398401049a0ee429384d90ca9149e29388c28a5314a443983a50f3201ac0338cbf216914a641a83a50a5221c443683a50c2e21ac0358065200a21d444b45298c2e1e640358067216a145c658862a896f0d1c05743a59036055c25b8517074a1e9a293c0c9018e01ac03385c70bc6209225bc8191036444440943a5a03a13d403280670306202409787e9022a031430a84d91c5a144416a880d03363dba057c5cf015e1ea41c1c76d074a019c0328181025e07520c2d0050ff902be2e780af070620143e187af09ea04bc0c24383815e173c3cc851310721e8c1c1835905c2452c835438383d226bc3d584d920fa1dfc37887731bca1a343ca806900ce016c5fc8e2f1c7212dc294852707061acc14f8584935f13bc85d831a9073144c0f4876d89ea2a5a346c4d91ebd0e96033806509e6061a169c12f030102be2e78799107202bc3d7411985060b4a057c1190242045403480670a8e) (ReplayFast.packedGroup 6 0x11f400687a3015e1da41798f7f0f6502be0c180010f6e15c43d9400d8152045400640a9830600043d48001030600443d5827d020613543cc87b70c2618b43bd86530eea1c8423e851109ee129c3d683b908e6415c70687a10f7a1f0400ac5bf1f1100460c18001020613bc810400d830600043db827d05c208a41844001820602bc06380c5002213bc000883d0a22219c006833905c20de48a5400d8306009400c813320590006000801502be0564081800d04fa13540c180af00d601940128019027602a44258809067204cc5fb8b11112102a605780010276046c081801109de135400a815908fa09f405487750e42129c1dc851106720464406847320ae3834059411b84fa185423e80af020613543cc801109de02a43b9800d0eea1c84000801502b207bc253815f030601ac0338065004a00640998bf716220e6c3b782fd17f5046619c8810802b02bc08184d504fa004427780a90efa1a443ba8e270002005409d811910120ce43f7811d023605cc01d82fa823b00343cc80af0206135413e801109de02a43bf86f10232000400a813b10120ce43f783810eea389c2678e0f1cb6196c35783850f36212c09b806b00ca016c28e82428233000400a8137027609f430a80af020613543cc801109de02a43bf86f10efa1a443ba87210ee60034035806500b611f40df815b023a07b408c820b03de383c357820f048719241e48c2c841f0ce43cb420b82060044277879909aa09f474880a883db1e6408184d504fa004427780a90efe1bc41c087990206135413e800d002213bc05487730eea1c843be86910efe1bc400a8001027606fc08f835903da14443fa41ed830602bc838834a837f18540df8172802b040c26a827d0f32004427780a90eea389c41e80150fe6047c28882f70dda219c16a8359229506fe346847d053a07bc2538225070a00f40b6ce5b0cb6147208cc86d0672409a054c62d20fa184c436401182060fe4008831a802b0034000827d02061354057879906722274405401180221e640f481d70206019400a83f31855005625480110f3207a40eb800100d6056c05480150d4e1aa437f865d02ba04646ba8d71190621a420f8d7a823312a40c180af00d600945f68007007602dc65687831a8502de21c83cc815300040ad810309521e640f481d70306003413e84d500d6019402d802500320bc409986ed0eee144c6568caf037a0a746fb879b087219da00ac00102b612a4008879903d2075c0c1800d015e009405480b7002a00140f28ebd195e1e0c6a240b783d2060c3cc81d70022040c000815b015e009405b81190f060fcc655411982060fcc6a040b783d2004413e803b041e401481c40a9820601ac1f98d6e80231e640f481d703060034000827d02061354057806b00ca0094317877f0de200446168d7502b63424656865b1cb61e0c6a181e51c1e0e02008c10309aa1e6413e80650c5e1df434887751c4e07a40eb8183001a00041cd8011185e05cc07c80471862216438085131c9a016c3cd8127099e1922008c183020613dc01e839b020613543cc827d00ca18bc3bf86f10efa1cec0f481d7001a000402d84a91d7a156c0df84450a263c341c083850f361c2414e8df70cf9003608181830f3201ac0348065001a07a40eb8d4f184a00446a880a91a9a00f41cd8c311d7902a61f9810280230fe4081400d82060fe40818001001a13bc2a3827d09aa1e64035806900ca02a40ac81cf02be310405b84b510da20f43918010816f0004054815f00d201943cc827d02061354057824d187a0df444f40a9820600040068547030602bc03480250152056c6a88ca50f06303469f40a980d2019461240118a2214ac39a8e6d1e1a0f3424084a6801b01ac0348065001a004421c8c4102be353a008c06900ca310c0af8d50801b01ac034855d001a057c6a784451aa90036035806900ca311c2228c408003040c3cc806b00d2019c0008cf50152075c0f4800d088a10e467d855d19ed0036034806700ca000460280af0f3202a40e98183004a040c0eb81e902ca325c3c18ce7007601cc33286e70cba1aa400c813305e2073c13e84d50022184c316877b0ca611cc67b846913da093444d8cf1001a0aec10540a980d2019c0008cd0802301a4033800119a201a40338065000230143cc827d020613540c180af004a00640eb816503d2325c277813310da0ce483e88130ee61b841af831280031e6413e810309aa000408c801103ae07a4277886d109641f430a847d0ee61c9485284450971004608c80a9016202dc000827d020613540c180af04861dd43be8e270d2205b401c80730cb6197472d8e4d0456089c186801103ca07b41a5900d1f9e0b8409383592296144443e424384fa040c26a818300ce009400c907d1bc221b440987d7109604cc3fe811f1929046605b800104fa040c26a80af00d6019c08c829903d2336c60a8cd30486333c0f282eb20fa37c473542eb9d361e6214cc001016e04643cc827d02061354277886d109641f430a87730e4a429460a911882331e6413e810309aa075c0e981cf03d22f94277829d052621b4328907c816f00043cc827d02061354035806700ca303c08c81d703d213bc436884b20fa185423e877f0ee61a4c392816f0972045422280b68233019c0328c00816f019c032806b181e00043cc80c7016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b640aa47778c261dda3cbc8f309ce287a3cad15113a91a3e52184e314450c165f1868e85330a6410c821306090c2e04f8de885330c0c185813105310c1600c829906091dde30a861714611d961af88b88e8b145c22f85668e7f37843bf86f10912112489286c7036a38f239ece1d10a2056489240238a2a008c543473b8a2228e239ac10518711cce91c925080a3014402981aa8e4724f455d84e9123518b63168ac88e3f006471246ef94b629ac26c8a5e8ddb315465d81651ac11bae54f851115a5173e2e78923153d1b26530851114ed1a9e3538aa109c2245a353c4e709b22492349c50f15591a3e49b84e312291a361328fec8cfb27d428989d48cf32a042898a628cef02e4908415582aa2ad21bbc37506ee0342328c65111b613844e6465189b2139c46e4331866227ca327c51313b118b62888b028c1f067c90a45ed94ce144c54245d7878610aa2e7c4e109b224522c8c35920e10cc628989d282230444198458b85a60baa2c4c3490189156e3208ea28aab08040ad454382b236da295c19b05c21c4401281cd1edd133629684cc892314443994481859a3c5209cc5c1027111ee20e81aa88e30aec363446b80764222214c9d720ad07160e281a48793473c179c2d105e500060008a78872f00047a042e980020ba20fac00103e9085e0008216871b00047924383800237ea1bcc0011d750d1e0008e7486370004731431380023172167c001059d0bf6000884e85e7000476842eb8002478a172c00109210b8e000891085a7000423d429980020b8a011c00100450a2e000911e84fb00048e5424380024742114c0011f2d086e0008ebe841f0004788420b80023b4a0f7c0010cf1034600080d083db00042384033800200ca0f4c06915ed07865228ea3005507761008fd083ab09540dfc2b31fd906161668584830708042fb41738d921d146ed858904aa15bc2d7415b8b76028c14541398ca62c3c2f441378a2e2ac208dc265230e3a22063c88d0a2902be304851480d701ac1a68f6a814b117476f406b8b6e104c19485b080d30004774402584360092033d0950dde3e22032c349071d009e0cb89e4804b00048638f6304c2335a00cc00102620b92006c105029d00060068247003200040638025004e04cc02dc3431bf9009e02d8027015e000400681ab08520e3202dc05b015e0ee4000800d059a031c654813680b7000400683430235009e306800d00020b340638027070e32a43e187a10f66467c3d14027801a000416680af0356107c30683b9018e01a40338065224e016c013806b014a04de3e187a10f66228c3d1406b96b22e141888554804f0064306800d00020b34013821d06f601a4032806a815f003412680ae80d72df459a8b950076358a02dc06b00d2019c032805b16e22d8c5ab8b6f165e2db4042843f01ba00e40b281b31cba0a745b340af815e00341238dfc815f003400082cd018e04dc26a85d70f421ecc3d18207018e1f0c3d1912d015d04de00c80c7004a04cc0068001059a0acc035806700ca10045f3845f0f821e843d987a30f6e17b4103873d1efd0476320856c815f1e94000806900ce449c1ac80c7015d046e123830a82330a7c79c410387361fe2064c4e1130d031e006824d0705003606383f9001a0754063400d80020d0c06281e9107e07a40328001068601a412982010206003431487750e82144c064400d83d200041a184e909c600343d440c990863dfc42540c7818e032400083430189040e30790230205031e03280c9018e000403487af0686094c421884b04024552081c6170c26204a064c0c700020324081833d0fd2185c31587730e4a046c1a487a30fde04643d7411b80d6019420083b9030a1fea08cc0010c82185c26a84ef0fde1fcc23e813b148e12e2081c06900ca094c10087fb22aa1ff2064c0c701920004034806700ca040c19e912704a60d64100919d114e32344504103820601a4032811904a60804408915510250466000837b0492204440c8813213a1aec40b41038002040c1a4833d004a006409988090a2240b4406410380d2019400c8027043a094a064c0c70192185c31587751c4e0b5c08c81030c9e1612081c2d7000201a40328019004e08741298349020644ec3e784e70f410466032806b08020ee430b862b0eea389c3a082d7000201a400c8027023208741298349020644ec82887dc8207040c421411980d601a42c2863b1fda08041248f3f068e36fc6ce85931b9d032606386170c561dd4713874107e60324421884b22763dfc3e782010b09032630b862b0eea389c16b800100d2019400c802720ae087412983490192040e91f87b2819300041bd913b0fc61f7428887d30d7638343ef40c7820622ac06382010b0a414a063c1030002031c19e881b116e456440240c78192031c034806700ca094c10088c3115622dc7bf873f1bca046c40d85e30232438a08dc00100d2019c08d4103800201a403380650686094c10088c3115622dc081881b0237449c1ac8c8e820722dc461806500d200041a182530402032406380670206178c08cc5c7143a2baa081c001068601a403282530402323a062c641072d02be3e187c1221e1eda054c13903823f3a052c15f02b22cb2008c1e1014a0772006c06700ca0b4a000c1830206135413e80010f6e184c31687750e8200443d580a90f52) (q (ReplayFast.packedGroup 6 0x49044a14153802a14c40a98a2511ee047c2254153802a045e31787751c4e2042087c9b31442467c4b140a982a23e2c6908e32802b043c05481170eee18a43bd8653016629344b580151491045e08b87770c521dd43a880a9042a056c0938255149a474c52441178152043c31787750e421d4408b88ef136a286c519811f0a2217c4716912b145617cc2fa82d50402129c8a583b906b21f944b2917c822f1854054811711ae23d431787750ea2049c8cf88c8822f045c23e8615021e02a40a9802b149a26b44b541538c5e1dd43a887210146144c09389bb1482047c57881ba824f37b42b987ef1091045e30a80a91366288431787750ea237b42b98849233e08041dc87e512c502a608780a91bc21dec32980c915c22b7c0ea8812819337843ba87510c2e07c2054c10f1bc21dec32981170152032423e8de10eea1d4430b812703e22502093cde10ef6194c84c82d5024e251400a8cc3096e234412a82b3042a0a149018356824f15dc6f087750ea2185c0e98dec8193245c48d8015198612dc46582550566054a054c127022e043c6f087730e4a04ec852847d0eea185c0648815041202a416e82db02de0454116892082df11f409d8de10efa1a443ba87210c2e129c0b7803d101102a630b813b1bc21dcc39284b9088a1b843bd86530eea386c3b4831901520d6c2bd857d0ede18e415f85e884131d4458d81f19bda15cc0e9c849039f1fbc05940c98c2e043c6f0877b0e921dd43a8822301921ebc3db8617027637843b9872508fa12e485284450efa1a4442483bd094a074a093c10f022e049c6f087750c2e073c40a8abf05c237b42b9884904021da4024830905ba0b6c08a8808839f185c09d8de10ee61c9425c84bb088a1df4348877b0e92088c064909910ba2b0c16a8ded109208040248309022a074a093c2f11bc21dcc37086170bea121c02f8127102a2afc6f682271091049e0648ac30c2e04ec6f087730dc217d418c82210ef61d241e58e1b06b6017c24284870efa1a443ba87511bda21247a7804903a6005c3418126822f043c08b847d039e07c46f0877b0ca6095c750845f0411095e4728e8b128108266f0877b0ca61dd43a88577002a3fbc8b384030c76231a0f8c94b23b223a20e7c1170696043c6f087751c4e49040e783f307f207c406483c713f907c61e387a8839f08244108d21049e17ba0b8c0e50a85045e0878de10ef61d243ba87511c4e185c08b89171236236c2bb82230b7e3fbc25b82d7201a38748b385970b2a0afc0f28045090e12cc402835d1f9d045e6f087730dc2185c0f880c9102a045c4ea40c9827637843be86910ef6194c3a486170aee088c1e58015198616fc25b8ea10b2e0afc03082210d7e095c0e786bd019205c432f803917d907c609d885113b1043e0878a0f141a11f48e486290ef6194c3a48a150aee0f2c84c8a19198616fc25b8ea1052207c42cb80e7044a1adc373851308c5043e8e486290ef6194c3a487750ea2043c2a3830714de29cc2bb85bf1fde12dc7508595086e21a40738df4860f043c8e483070bda2a22183c6290ee61c943ba8751060e04ec33c8cc31fde095435d8a6108fa12e428b90c709fa29da33cca8d0bdb21241dc8473078f415c0594153842a3b82087c4f702a619e4412857709ee4724314877b0ca61d243ba8741060e043c12885ed0b7e3a842ca845f078e206c200430792161aec482410f841220840a88d25021e092c183415382a629bc412ca6d0d7629ca0a9c34b104a0824410815307fa090412583ed019603342ef848a904b23f446c847d05ae4194483482184123494376481b87723ff457947f98ff218a22e9c5731035074e09d80c902de073c0e9889a879715dc2e983cb0b29088e2bb85d504452026314877d0d221dcc392813b019212ec0b781d30736202240dc7ef1ff920661dc87e4902f171c7c448139316005457041d59986075425b41178eea389c3b9900d022e3872408c5270a6100967f38024901b039470c480b886e2f7a404c05d17e5025601b8094900b018c51b467f81ba35e20b4c1690cfd200e0718c9a8ffb06d474246a78d4e253214fc29f1b550bae8e782ea8ff718bc3fcc7750ea21d043fac5731ffa1fce7e887ef877208043f247e99496467c4b646af8d5e251208bc0450dc20b5c02f81168fcb056c29c8ab2889714c431787751c4e1d04225906d05ee08045258a550be602cc2c383b9223a16123f1c9bb140212244e343d3842a0f4c6fe47df97ae45ea09cce8702721dea02cc3c5013e01623eecdfd048e0312113c049044d07760ee85f68fa71f4c4b147d983da15aa3ebc4d50ada137a3e9d1fd14191f3e8fa91808f8f17047c447c380ee10dc78247a98f522802084c19b205a4854017810923151f0652085131441045e08b82268d5f250c8d589048c930d2474742278dc204ec70d831903ca0a7411386af0c9215ec242864a8913170424447bd89c626923dbcb1f16361ece2e884888f5f22fc7a788a88f5b19042ab47ab91ce2a9427389288f53293456189451a322b823cbc79709c613a4476419d8f52067450f47a989c6137450d47a79372138c4d947a589c613644ef47a3859a16223d0cac309b22b823cfc9f909c627623cdc8f506be24123ccc2931a29067626c8a2c832b06740ca850b0c12263a0a2c14521b51cee39d8a2082ab) (ReplayFast.packedGroup 6 0x8e011805f002a043c05484f1024e1cec2968f310ace04bc23d4127802a043c08bc4ad005502a600a805f021e04bc054902d0e7502a6054810f8046017c06481f10192017c4dd8a2f0c2a18ac3ba87510e7640b40cd81150db217cc16a8f6f06ae14e40ca40c98056184415f40a9802a1ddc2b981831bdd008e011805f01521f044af8573002a17dc8f991348153005402f80230f8215cc0c186588047017c01180a90f821e9c0878209233902a6011805f0441008e02f801502de1f3c011819c80bf0774054805f0a620b5c30b86d9022a40b401592468153017c30b8015095a07547c1405f802a482c02f80a9024e144400a81570192007c2a38023005626544f4811715f9049e00a815700be02a400f8547005625f44e98117158502a602f8015095a185c31587751c4e149c15f87731bca46ac500405f83ba032400a80a900be007a054c4f10c2e18ac09388b30c2e18ac11680a8824f08b4533405f8192005402f84f10146185c3158127045a2a32093d175077206ea02fc0150c2e055c31587750ea2017c8a288cd024d017e4e082d70c2e18ac3b986e100be1dd471389c114c2297c36c900d05ba04ea142c5730fe645d2011c48f004508b63b98de50ef6194c2e092010e8a179a0e7cdef040245d41dc862b039e1dd2064c0c903bb482c00a41c5a2e2486487a415585ca071401941178c2e18ac3b986e105ae017c3bf86f10ef6194c3ba86c51eee42547c482bb1bbe03942e285c3045a45f2064c117002a03240aa81dd13c213644e941dd8c2e45d424f86170c561dcc6f291ab13b1074e3d289cd09ba27420aac6170c561dd47138157050a38740e981548193077406487e283bb00540ee86170c561dd47138e1d03a704540e941dd81920cc430b862b0eea389c293801e839f1d443f24117802a045c0e781d3022a04bc30b862b0eea389c0ee8e1d0612271c26c80b283bb185c71387511c3a271c4e184d9024d073e00a8117039e074e27a85a321b5073e30b8115025e41cc4e04117822e185c37786290eea1d443a08a7f0ae63ff40e78fd0822f185c377801503a6045c51d41d395e604ee30b86290eea1d4471381270a2604ea08bc6290eea1d040ee4015802a045c0e98e8311ed074e08b81d3002a24642718617121218ac3bf86f10ee637943dd87bf06be445c86984490d8e28fc0718297036a1aca0e9c01509d2139c08b84d514ca2ae41af87870a2e074a0eac531022a41ca08bc015022e0754476879709b6135428888f10a5a074a0eac01509ce045c74387750ea21d043088a210ae645d47e882011032075208bc015022e0c3c00f83190c2e18ac3ba874106b6127c2888ffd116624ba1adc117061e00ac48a4319802a173c08b802a861f005430b811709ce0c3c315877f0de20c64015847115850c66015897c861f005427381170c2e18ac3b98de50eea1d44713813b05c246f45314309938625c49108a6c860f23f42718902850b185c31587751c4e387426487730dc20b5c02f82dc822f045c30b862b0ee6379414286ae822f185c08b801509ce18ac3b98de5050a1d9456142858c2e0afa08bc1170c2e3a1c3ba8751050a2412171c8b911d10b76022862b0eea1d442b98f4f22ea08143b480fd073e3bcc77b42db91b6138c47042bf8c561dd43a882858ae645d43f78dee84af185c3b64117802a139c13786171046207c533862b0b821dec8da84ff1bce194c08b422d86ba1aca0e2c197038a0e32012d05705c618ea00ac025002a285c5288a550c5e1dec32987750e82292c7bf905104020ee4113881712d9089e214858484470ee408a886e83ab1f4c5134015804a00540ea8223044e18bc3bd8653116608b43e985110f8e259a116c9bf144d089e506851111662842111c1d5003d088631787750e821f040878fd10413144c5ea41d583aa005401287fb03e322cc39d41d5804a05be31787750ea21d043fa87c0822f327c2f3402582de009430b86290ee6379400a8117003e07540f888b30a2242045804117822e08540b786170c521dfc378858505661b1a0f8c8b3131907565669081158d045e012811682df009454a88331062185c31487731bca1dec329801509522a44532816f0a8e44148719107236646d41b2836701ce10ec248416f8a262a0a054c51114f50096054802503e205ba012c0b303aa00940f8c4890f6d0756054802502df05bc54486170c521dcc6f2877b0e9217447278fb906b20c3c388912f213105be30b86290eea389c4829241138d02a6054816f03aa02a4059416f81662982054c0a902de00940eac7b3157d05be10a861714c215cc31487750e821d440acc8191ff902a630b86290eea1dcc3bf8e270dc21bc4054813b0166274c48a81539c3a21440ac8fea827729844b7913b138102a630b86290eea389c012852713a5009630b87f8802b054c012801514a21ddc52580b3042a16141598a550b8e1ffa012c015004a02a43bb86290ee637940598b1921022c7a054c0b31515009600a81530eee18a401287731bca02a4572908115d102a600a81530eee18a401287731bca02a44a49081129d02a60a9813b02de02a20e9c4730acd02a610a858501520934689416f89ee16ec05183f3154d00963b987250eee299431f8a7108fa12e428b80251f55054e00a853102a61fa429886170c521dd471380b31582))) (q (q (ReplayFast.packedGroup 6 0x64c032922d0486134484f4027805239241a4811d004e01f402982190b7a18443158fb10ef6194c018919f1bce0d641c782b30bd21ef44c140318c561dec3a480310f3d014e04d82d108ea03d2018c2190b7a1ffc3ca82ff056615c4394402780520d2401380bb1c2e0b441c7834d03b9009e0148027023a18bc3bd86531c920d2405282190b7a014c2de82b30bd207c2013c11d0c5e1dec3298e49069202942db919f0c2200c404d8e1705a201e40d58027071e03d4096834d08be0a6452b813a8063467c05282190b7a00c4029c931071d00c62de82b30ffe0a62014c11d006200a41b7819305dd00c646a919f05b6139c27489d0805300a42db80310176026c70b81ab032e27ec13f40318052047410c80530b7a18bc3b980a5074a16dc1bd836509fe379c1ac82670062046c0a683b51e3105361778197005216dc208840d1e7e05341a8858b0c12180c65e809f08660f8c269411b9dba046a10cc5b71f2a16b4480821880a7047402943a58b6e150473e871c80a700a42db805306b20b4c6f3840d0749014e2db82ef04ce065c0298f190b5a0ed62d9826b08a23fd421583c3068d014e01485b7082210340a682f301a224042c5809f2492014c21983f912ad02962098eb519c6066c0ca80a486cb25744ad89610f921f141b28954859f041490a411d870e0472155c0a3034e071c2dd8e49059e14147f68f150556008a1c3c0a30b761e8c50390ec823b0e1c26a847302390e1e05986411d4617fc1da8e4915623a9423782d31ece3c541a98193070d0ed628b90f71ece093478a43659d0e1dcc6f286110a3e44442e391fb221e07043ff846106ca38fa000c19b1ec648b400042eb85d60b920a6c9fb083e06aa018c91f00620532177c35305de48521c6ce9f1cf60692175c26b05d5046e4d0896913120e344c9406b88263a2408d860500d50eb675185fd0bf63ad47b285bd0d950e962de85ac871b15c4241428b8692190403e84f505150c462c185cf233e1942187c311061d0e1e1c383c88673039465b4331873a202a035c06b19c50c3e14e8754860f06bc34d43058b7209940a542ff8b1e3dfc3ca8e870eea467c75684a312fd08c61188ee28257189409541f985ce0dac7c281f902550b7e12a8cc2858f0fbc1f985648533234c4ec428b868615a213fc28b0865086620680d0842707b42b6405b8c0a16b2011c1ed085d006600c85c904260ce449f82e1109a008c02d860d05320e340158ed9057d05be3af89a680470f4c0114131905e0684759412b82de0d4a011c01900b60b1c095920b02620b7c1818023060a211c18340238c1a016c00c82df0256086490582c702620c0c1098201004609fc8aa862c84ff016c00c812b24160b7c1638303040204c4312827f0f720c1c49c427f991e3264575402392660ed479d8f310a2e1c8c01188cf0ec224e2098c82d02610866095801905be0b1c02d860d109a37f410082130432482c09882ff0afe0a62098c5cf04fe214c3d5830f0d4d04ae00c82df058e0c0c10982011c4a04c4095805b0c1a213438f83a501663b64711877b0ca6488c36486e306623e221d2c069068a184431487750ef6194c1d692230d921b8c1d2909e875b1d042c783b91d4610442db8643085611bc2d943ab8c2247da1cfc45d0b650b7630986170d1d0b1e19c8018842b1a4c22341d5a3ce2bd20aacf3d082616ca00cc05b02aa07541638261042a3dd442680150a5600641ae9172858f0854170805b0fbe0b1c770422f971e17a20eac02b05b90556306805b02aa0b84426805b03aa18341808131025601a41178019071b0d6c3218ea286f30854132909d058e1f7a117cee304d608bc3ef430980aa013c184435d81460f0c0dd42dd802a0b741ae8b231352293c5479031222d05564268f7504260864751815506b6190a1b3c7ab10c90d76547835f149d0b7616e8b2283ef16040fb43438f2642a20fbc06903ee022c09d41d58686183442682e11bfa248414c8f7906ba189c1d983ad06ce38240d081d486cf213414c835b06850d766fe8343109a0c1e14c83d509de0c1a1adc3c30b6e104440043458336125420b850c819f033c894434380b6183432189c886633aac2888abf0b8e2b0a18cc0bb017a178a0fbc5db00d2169c2d280c103ed0c1e2398306861f0aec650430988e616dc219430787860c1a16ec5c11641016e1a2805a846f2ca46e842218afe0b7202dc3430fba016a0eac4730859016e1a1892103aa016c1a1812b06d608841c782370f990c1e125840085ff16d417441f78afe04ec0fb85e285bb104478c41d580b63924109801904420bfc1a182dd03aa18341c7836d0c4e0eb41d98895051610aa16ec05b042a3924109801904320de400f82dd082e145216ec05b042a39241098019003e04ac110814d07aa0b742658e7d213d0b7600f857f07aa0fcc20883b6857f2bfc2888ac484eb216c284422d89ca254a110c19306de42aa104c50f160907c64ba898283bb16dc0a541d5848e016a0c1d13706d605be496832a829739dc2d7413b8b5e16c40468068825f360464482751b1d049e2e08ee4822f079457386f4821f1894278814b099902a68ad862a80bf18442e0859e80af16147f690570c7607cc045805707560b92011c30709d2139c52f40158046017c00a8a4b022e008c02f85310fd2028c0d3819b1d19) (ReplayFast.packedGroup 6 0x178c672411386f601dc33086a303b2196c34a818d1a5501be037807981ba03846af406f80ee198432f86a303b2356c14e909319ba09fc66d40658692055c1bd808d08aa0bcc0d681cd038e072c7b381a7034a48b420f841d025201bc0368187048e08f427983e90a763e04207803303c601e403d81132126361c0328d5a8227037416d80e10d1634c203dc07b01ba03846a8407b80ba01dc330865f0d4607646a58d511a5201ec6ab407981fe01dc33086a300f2076466840ff81ba038466f40799a2e33a468681031a1501be127806e804f29640138a4c80df0dec1a4808d08aa0bcc0d681cd038e072c7b381a7083a08f40ab807901fe302c0378c19183e3074721830f0d4101be0378e4318522f7461240ff9886316c6088bdd184101e61a4808d08aa0bcc0e5837b039a071c0d3841d047a055c6298247187630d46018c1b00f2308a037c69f0d2e1a8434480ff027e0644254803189f214ea017c01f00530cf41b5838f067a0b9c1b58029065e046a014c5b702560b9c4d180191f0a09a4135836b005e00c401482e50b5a01bc089412b867a0dac1c7913703260b9c4d184990c823e1479f85ab05a2086208dc23d06d60b9c095811a85f3073411442db81c203746b5427f80c6021421f8e6e84830a4c842421d9e5227ea0a8c4c302a107ce0f8801483bb07cc00c821c832b07741c34183814a050e2db84131eda338c0ca85fd0c0a14fc13f40d981b23bfa088c4370ed5042e34286ff096a11145ec86aa820f04140b1407b810238c2037c4510bc500be19e8183005e0cf411e80c4805f0cf4186806f09be13dc0178d3d021604140838d131a720904195837304ea14ec6e683ed0e86050a017c06f049e0cf427b84df19762f3c03782db02220e3c26f833d09ee0dcc017807b06e203441bd824b07fa0fb43c2848b15521c6a017c53b005e373216dc24100df0cf41bd830d05f2137c27b8c5500de0c141b9800d05b50c1619582ef925a0b3a037c4df09ee31541bd8cbb0072358437682ef00dd0be611e82f88223180408842f986d60be216dcd1305b6358211bc5db0a7617ac11b42f9867a0e3a017c58d13ba047c17c401d805e007410e42ff9b2e11146cf42ef836206bc689892d1a710b7620a850685b73a540018d6284cf3b9c74e859c82e705cc7c44251897a0c9210bc2e71eaa20bc1ba830500d315fc0cb8069042e027475941f9a28218940fc42358a222c12118c373072504463028609022108461738f54828f051c0c34119985231f46a58d67023235b20efc50d0a7905ce2de817283770b9c11840a181420f140dd419d8b7608441898703042d046e1b590bc822716dc20885d6819f093c626405981463e0c08d81a680a707c400a805301460672029c05908e607c400a805903be033c26a856706b6044c00c8059019e0c4429a853303e200547ee8052828b035c784411380b211cc02c80cf09aa00c472485670a2e07c400a84ff0f0e16f41ac8266819f07c400c81450696033c02c80151fba11cc1ad85470ace044c299853500a6077e184924880a709f402981971edd044e6e48d6101ca28f47938d131b7e06c421c84630e2e1a8c0ed81df1a0a092c120824f09160ca42f740cf80b213bc313823503e200547ee835b028a00642db82510c620b6c04f82eb04fa033c305811300a50b6e55381ab078a3332128c05909de11cc0f8801506b60d2c2a385b70ad618dc73f8f2704a109fe2db842f0b5a3c6404d839684a32f345c18bc916d6039421c81b108c61c5c35181db02be0ffc59d423580b207c400a8fdd08e60d6c2db856f0c0e160431787750e82161c1dc8aa70856027c2d580330333065c1ab414580b207c400a84731e6e3f7401881450b6e104c29785b30c0a01a40cc8f6a828b016431787750e8200c40f880151fba11cc79b807d09ea0d6c11a8533028a014e03480531dea0baa0a2c129028908d62db8f2708020ee42c3856f023a103420f854d0a8904761cf85ac80b3006402c40f5882200ca02cc1f105de028c00a805908262a8c1f7863a80b3016417782dd023901660f882ef00b20d2c07a820104fd03d6051826f01ea27dc6c58c9118aa010474c41d3832e04ea02cc25100b207c400a82dd023a190c1d6419d9caa091c759411d8c561f3c32a91dc80b3094403e81f10c2208d474387751c4e067400a84130e7206647ea8fb105fe0474100805900d106760e9819d22761522128c15703e2190c177826f01462914128852916a61d3c16d8b3a84a32f3c5aa82510e9e2d1a177c23503e20054052cf6d0c0a029202cc12d00b10b6e0be8f8284ff45548ce867c84cf427c17542358e66467c8ee41f18032009a0eec6411539055620883c30afe48320a6c1970252069208ec5b702a9046e08389fa80f303947494027804e028c0d38079069a0b347f64079804e028c2dd8078804300844fd841881eb0fcc1fc905680f30b34876838f0692281a032c03b00dd009e08e8027003d014e84f8f9504d600ca018c12d2491009e2db80270c0e17ec7098581046a00a41c48add0062014c028821c80a701f412940318b6e17ec0148add1c260e2430389a30b02014c12983f700f600c420682d280a7433450340298c0e268c2c0857f068e0b9423c802880630ff421540298b0215fc30385b706a20d1c2d58430804f00a401380cd06de)) (q (ReplayFast.packedGroup 6 0x367c0c68d97027232246a4807f00c603646cd843b01a606b409380d91b3610ec0c38c3f01de364414a82911b26363c0c087130e1a19a404b8d9907423b041a68d34812f034c05d85a91db636047a9826f012d061e06c8d9b0876034c739803700da03646cd80b9016a2e94736865f0d7238440ab82af02ca046c6ce8cb5020a00342548625097a216405b8d95073207d410e41279b42061c6c880ef187e352403180d91b3606e40de86b50e2a176409341bd830e36446a480ef187e03646cd843b01a6172c7398127817239b432f83d11b461ae42548cf302ae059409341b99a9201fc06c8d9b0876034c0d6c7fd1d85061e03f806301b2366c14b85e50672352209cc18d1b2e018c6cf80d91b3603ac6c88d490272366404283191b420a5c2f283388273061c33286e701b2366c21d8138830f03a461f80d91b36107c0c3418d9b3e03646cd843b03021c54389865f0cd203646cd818d1912249c6ca815d07c230fa0c6c0e9187e03646cd83df030f34246ca418181b2366c09cc0d308c503ce0bc8cf281e316a42f040ed9db6092c6c040d981da03c46448c3f027203c461f805d01da322401b807f1a9203cc6c880b9016a2e940ab816b055e059408d8d9d196a003408284a9098613046cb82ff1b3e06d4262865b0cbe1bfc40180d91e1a0f346c98d8f1b2a0e6412881fd00aa00ca09fc157055e05942608735196904e635c865d0cd203c461f80ed191200dc095c0d30125049e0068cb48237352461f82af02ca3adc65a41198ae6028c3ce845f04cd03fe310835f0b8e46ea056c0ad01fe09bc05240ff842a00648ee9173015a455c0e240798336099403c40ad815a046408d805301fd046e05680ff015a04642dd82e70032046c13290f103aa04e48d1411b82b60d5c100819b233a477208cd0f10389044e00c89d281ff43c48b940ad8e660296052801e80f325ec863406980d203fa037c26104d600aa034c06f1f6a0d640348a9320e20d7c529406f80d22a4c593806f13560aec1bf86e91bca2b2c2888b05028622cc59283bb117101be8788fb480d301a4037807905923c54589825d06aa066c104407980de01e40c98f2c80f301e4034806f11762c4c2878b052296066c304852504ea3d8c29b80d080f301a4240806e80d32c741b6806f117601e42dc82650296181c034835680f32c9c0568a530c3a0d641bd8b25165222e43c7865321ce3814117812680df03fc03c806e80230b2c00887d881ff2c4c2898aca815b0cf4014836b015a189489b8f67033608da056c0ad019f0dac19e82cd071d02b60148f4880f32b2c0a1823480df00ac58e40658c3617048d7402f8c260cfc89e401186920b2c00881ef089e01f410d81cb23b50046008802f0692093c6134011805e0d24008824f189e3924032401180de00bc1a4815706f63e0403c8bf100221c1438386a31c8e03fc72181b3019d01e61278c590b2608f461f4011839a0d240378f81074200bc0ab837b17e21c1438386a31c8e004405680ff1c8615640d8824f181601e462a40ff98a6372c11d82451b36404c6c440ad82ae0c340568e4318a6372c11d87711b3502b618680ad036208ac1278c0b064e30fa03dc599080d0196032834908b20bcc0e681cb0726061c31983dd085501e6260807a80df00bc032834918a100be032834902ae0b44165837b00da044c037807900ee198435180ff03b200440d981af005e34dc6e18db501121564790820f1b8a11646e384c11b760a7c03d83271b3100be0ab8349022601e403b86610d460dec07f80110a8e07640d7865d0cd2196c37986ff00de0b340178869095214ec27c8d58805f151c0368349023200bc03d41198982131c6de806d1e46156464988571a7503fe0ab8349022601e403b865d0cd23c8c07f811908ba0bcc0438c7a82330d246b240ff82ae0d24089807900ee19743348f2301fe357463d8459010e0bca07fc349053e08f46a4407b9e161922037c11300da01941a4818100de037406a80e101fe35ec641808703420bcc698845908ba35d46be83a100f61c0434b818c80f70f3c11e8d5080df0d2403681810226055c16880770cba19a4037807b023202240d082f3041e046c22c8f2318fe0a7c11e8c78823301ec0ab80770cba19a432d812b035a04fc08c41ad9e4631da09fc695031904ae03d806f02ae01dc33286e70cb61a540898065010e0bcc21a8459025635ec6978cdd08c606dc777412b859a0d241c5815700ee196c3798d5d0742101c2cc8557003d01ee0ab80770cc21a8c1a4837b03b22f840d78cc502ae01dc33086a306f62f84037865d0cd20d24036818102260b4404481a105e6083c22c8f2318ea31c414f823d18d901be0ab80770cc21a8c32e8669069201b40c0811305a20b2c1bd8f6705fa116422e806f0372068403d8be103663c8c637407b80f606f408ccf2318d101ee036823d023101be1a482cb02260b447b382fd08ba116421a815700ee1984351865d0cd2196c37986ff00da060402e806506f6076403781a1023601ec6b48d671e860e845f885d5080d046e7918c8480f701741508f011e863202037c15706f60d24165811305a23d9c17e845d08b20194037823d00f5044e032834902ae0dec06681ad039a071c0e5807900ee198435181d91ab60dec03b86610d46076432f805d0596044c28d8cdf1c62) (ReplayFast.packedGroup 6 0x297461f83ff0015012e20f81231911002e0958c89083e36546a48043196a36740058d3501f6013c77b868101dd002e09c8d9b1b3a04ac644841f1b2a010c65a84a3008e002c6798d490ab205c2005c00b1b3e071c22a812b191202340218003021a012c797885705ce0ddc199404b825632240058d9f1a92043422a841f1b2a071c001808d01a204e46cd8d9d009610840698a0904d20bac107813a81a7010c65a84a3008e0e641d883bf1b2e00b637c87151019002e09c8d9b025632246ce8043196a013c2a78d49036a03940ed86a10d1200b467981c30016107c6ca400b81ca153c02781b503b61a8439686810d3a02342018043196a000c76280090016036c06987fc827304ac20e8c888257010c74041238836004a078c24f1b21036e2a78d99008632d402784531b2e12ac72240d981b230fa009cd9b01b6010c65a803f009e004c7818c3e80270fdc6cd8d95124e19ac3408e6d009e435461f8043196a00fc0958d9d00261274078812302720fac6cb4139924e19ac37c8e6d0cce01fc031839b10b2399c1e086450c3e081416c8e4a81e3010c65a80f901f633cc69a8179202a24b40788d968027249c335868101b600fc3388013024904ae493866b0d02036c2518ef7002619c208dc043196a00fc0278cf301f206c4079811b0d0204947e184d7024f0fec6ce411b808632d4335909081e7010c65a8a7503121a1a070c41b083a03cc6ca8c890cd619b4334807f01ae1a24351811b1a6a0f9c070411b808632d402780fb1b5a143c18340e1808632d407081c70a0a394425484c114ea33ca070cd9700c6010c65a804f0006367c17f81b501c219d447f828f19e6070c18d411180863c5c65a40f3808632d420e9091191103be0218cb50d323b5a076c0e31d61038625484b501c224b467940eb8006022c1078d9f008632d402784511a920e0c07181b51a6a14040ed86fd1081038625584b501e6367206ac04f039603ac67940cd94ba3abc0884097807a3842026c04f07c230fc07080cc8087013c0268d950102366c0218c891a92068469a81af015a151c07281db0d42197c52e8c3f0d4a1b9c34f86970d3a025c6ce8567186e20342318d97087a36845548f3f1b26363c12d8599031e13e47034097809e01346ca80811b36010c6448d49034234d40d780ad0a8e03940ed86a10cbe297461f86a50dce0fac0a48d96810311cc056404d808632242128043191235240d08d35035e02b42a3804f1b3603940ed86a10cbe0fdc04b4007883e001c2314043809a30fc6a480430102366a021cd49009a30fc0218d95015a2e9406a8d9d0846158a06ac03701aa2e9421180930a7e19b46cf86a3101d013602183f71b29010e02180d71a91010e0768cf30086013461f40438086013c06c40ed80863e640568547009e1a8c075cec91a91036635c80d50ef1034e14780d0819b107c3e18d98810303940278f1e809b04140268175010102f661f804f1cd102e6824865c81370e741df404f809e352202ac7230459013e02a8cf3009e30fc0b0806c80ab013c61f8055196a059c036c3ff1b3901560278c3f02ae041400c8d3c809f055c036816502d60abc65a8d9d020a049c6cf804f0986053c49680cd1a6a0ea41ec8d951b320f8c280893b1b35013e0368165196a0abc0ab804f00320b3a027c06d02d6367409382ff009e367c0da8165196a0abc06e81570342322449684a91b2e00dc02a8e531b31015649684bd123e18940448105174a0ecc0fa830300fe24b425481c3020a017400189fb1b2a3c343808e6d0cd239bc493828f0636366a027c2e7009e3224036816b1b3a049c0b28cb5055e04140ab8d2502a212a46cb82ff00a9020600c813280ab02046ca805505c204ca040c39b157a0f32027c06d02d636740938d9f036a059465a82af020a037402e8157013607240e18d35017234940a882ff1b2e12a40408d930196013c04380bd03f600cc1cc83cd1cda39bc14a8d910506055413640bd9b2e363c72c8c87002639b41e640b9809e04142ee409b809e0abc08281570bba046a001c0030136322204bcea7187d000e0018d48800f10dc6cc4003800e30fc01b80031b3a384432e86690255001e00383ed1b2d001e06c8d9b087235240748c890006367405c880d0e2a1c4c7368669212232d404b8007079a12a42578cf302ea003204bc0e902563222001c09707d2365c05e8c8901d604e46ca80d91b3603bc6c880031b4222f4389866901d9000e03180d91b3610e409f8d9301a6000c853888f0a8e12a42318df310b104fe6a480ef1b2201fc401866701d9000e06c8d9b0872018c27c813f1a6a14146cc8ec70952000a09fc0431a9203bc6c886ad052a0ca46c9413987ea03aa001cd4901b2366c21c80d30cee223c2a384f908c61c4c34b870d0cd204ac6ac90910006366465a850502fa1cd469a8cc1032103ae05e8c89187e034c075815c81e312a442c40eb806e1de205ec09707d203a409380bd07e6365205ecd4901d636440748c3f01b2366c6cb843900c6034c05e80bb007a01c432d86650cbe1bcc37380f10bca368419485df1b2616640d98c871b06363c2d48d9881e303646cd86ff10b212a46a480eb1b2210e403180d319de11a46cc85471b7234d404081af1ce23bfc6d080f11b1d049e6a4813f187d025e04b8d9f01b2366c2a98d48812f)))) (q (q (ReplayFast.packedGroup 6 0x23ac47188e900a600b44708013001e00c401480138a62004c32085c1067a0e42009c01311d5003e475800f11b207c401f833d03f100fe475800f00e22362007c8eb001e00fa018c8eb11b200c474387731bca239487188e8801f231c46f8611008e003c8fb4071805207c2036c4f50685018e0cd85c109da080c12a8403015e0d5a027c5c10b760462026c89920e1011e4ec8a01008e278c26c861520fa1dd43a08751009a14c414280b2809b193c4fc81430531011e500864f13f22764029804709ce23a408788d2808f193c4fc8a0505323cc4449840321c214c2021c4771c6900fe1bd801280630d641af821111ad00b62a380ac802714c4009857311c5004e00a82e71d0e1dd43a8853100260d641a882551b5e23a2009ce870ee6379430882e30a61003e1ac8413018d002e30980a90b2d002606f8f8f00763902003c09d0511000e6a480090006366c2a980e5001636642208043196a013c0038d97001e3654023839d019a118c61f871507d61be43238d9c801f001c6cb8003002632240048d9b0aa60132003c003002632240048d9b0aa603940058d99074200b46ca800f1b3a12ac05b8e6d000d00b60058d99074200240018d9b0aa60394220804f019a118c61f8715005a39b405b400f8006004c64480091b36154c07283f5017a001e38a8006800700240da800b1b32010c65a804f001e3654023800300620fec1f18c3f1b2e0374038865f04fd00c66ce800b1b3202140078d95001211040da8003012230fc0218cb509460e7402783e70746365a016c009095601b2001c00300120f946cb84ab07f23672001c0a7000630fc0218cb5001e3654023800b1b320024220804f00e2196c33086ff0e5e3c346cb83e31b3a15447c94003805a33cc0788003052a0a4414b8d931b1e36840458e78805b02ac147800b1b32003c6ca839d008632d40238009088206d4042804f01f229d477e86870e1a00b461f80f3191200fc0188d90807f078c0058d99048a36040f38d8f050601ec13640318012002c6cc829505220a5c6c98d8f1b4203ac2a88126805b37fc3308110801f00b469a8089001e070c070800b1b32002422081b5008632d4027800300ba00e406e80710cb6198437f86f31cc21a8c14781db01a211442268da11b2e0e844348bf10a321754204400f8012010c65a804f19e600c461f803901ba01c432d810b001d00b6004800b1b32010c65a850111060382007c3db1b2d00260058d99001210fc21b8d971b36003c1ed8d94801f003c0058d991b3a010c65a802d187e00e4708865d0dee128c04d402d80163664004843f1b2e10dc1f38d9a801300fc6d0802d1b2606cc0078d9d1b3e002c6cc8085008632d40018009187e00e406e8e1101b61974330829b0cd21a8c1cb808701aa071c64485591a6a366c0b484251b2900260168d9301a6002404b829501e100260078d9d008632d400480631b2e0f846ca84a301b1025e0168d93001e36740d9800b1b320214385869d1cde1be40278d531b360fc405c8d94810f06cc0218cb5009e004c54d80ed03b209bc6c8837b054d00fe0168d930366003c6ce800b1b3202140218cb50542025c6ca8087191200fc06b801301b603861f88c3e81b7017406d4087805a364c15081b3001e36740058d99010a010c65a8087187e017401c80dd01b738ec7084087812e36540168d930542003c6ce83e11b2e018c04384251b35021e0058d99010a03942ac80871b09025e0078d9d008632d42518097001203660058d99073a010c65a8047009e0efc37d86830249025e0058d99010a003c6ce802d1b2606cc1508091187e025c069c0e301e102e60058d99073a010c65a84a3008e0efa04bc00b1b3202140d982a1073a010c65a84a3008e39bc37c83be8123017406e8e3b012d00b60078d9d001636640218cb50122365402384a3073a00b461f80b9012d00b60218cb5001e36740488d950946367c0278003005a3684554820f1912022478380fb1a6900b602180911b3e0734001802d089e08a406981a30415034e0058d991b1e166c6ca8d91049636047c786c10e1e110a048cd9f005a024461f81cd0006113c1148d8f0496093c6c08d9101a60ca46d040d383ce002c6cc8043196a166c33784251911024606e8043196a00e46cf81cd000600b422782291b1e003c6ce8e110cba19a42128c8901223bc409782471b2100b60078d9d001636640218cb5009e366c00980e50ab232240168c3f007203347088d950cca021e3738006805b004c644800f1b3a366c0728d9f008632d40438d9707ee36540168e14810f000c043820f1b4207340058d9908b2034411482a51b1e36442f2833107c23652007c00f1b3d012e3b388030d9900c6212811b1911003e1f48d97001636640218cb507e600c400784a9098221a406d8cf280630fcc6ca800b1b32013c2a3855d1b3603341ff8c3e801f0fe46ca800b1b32013c6cd83ff187e297432d86f300620aa2005c00f191235240218cb50026012c6ca80470016013c07080d8801f003c6cb83e90015003e02181a501a603bc20e8d9b087235240728421001602340278003174a071c068828f0c6e157c6dc84a9098233cc0d8800e81a710746cd8d4901ca013c06940ef883a366c6a480e5009e1154069cd9f01a606d42a981da81b7380453a40d3809e012c6ca86a10cbe) (q (ReplayFast.packedGroup 6 0x2b2036c00d01022efc59c8009174613ac0368081010b18c476a80ac80db00bc031800d16be00e401686610d461974726865b0d0a197c0368b6901f2049404280b114ea2e02058c00d178212a427b85471d922e02042c4d900e901b60068bb716be0694496806d095201d45e0402f805a1974334800d005e2d7c0b28b8080db00342fd8e7b010a3b2c5dc8439019a2f0a017c00d005e3c8c5a8402f82ae18340069213020a2e040af8b68805b0034795815d00e601dc5cb8b510072055c5af8bb70053028c053400b965e06c459840098102002411f8bcc801308fc11c800d0102040c275800b1bba2edc5cc8bb5024e00245e985990bb5002e10f800d04662edc5cc8f2b0cca1b9c014800b04e22ed4056854708ce2f4c156843508c5002e79586650dce1974354865b0dfe00ec0068bb7016200ec0068bb70bf618d42f28bd31cee0ab479f845b17962f2475c800b005e15e4106402997323cac33286e70cb61bcc37f803b001a2edc11985fb0c6218d40888599029600a405885e517a60ab479f845b08ba046c5e58bc917a2360c4348bc709520b1c2f540298c1a09bc014806d057600b2036c60d00da2a3a058cd1501621192095c6350c1a33848668432824f00ec30685e500f60a5c68a851d040e199456186e70a26119a087cf510419042e20f8bf11685040e11f8b3a81f72cfc5a08b3302062cd2036c207139501260368b3f00922cca06ec29318ce147203ec1b101b501b601e803b17350036715810f001a01f4126810b015a18c427a856900da051c109400d8216093411e824f048e2e0c0018b3b173203740f2803b1e56196c72d812700c603ec006412796762e0c08582b30c6218d4308812f00ca049c095412f9706042c1598115034a24b4095cb6b1ac6383c8be41278c1a0bba07dcb3b170618c431a860d01f605940e182cf00c900365c186310c6a2cec07d8165001a0192091c0e10cb5046e2fe82dc81f703ec5b541198c6218d40b2815f00ca3adc5b541118bb62ca45e9410f8bfe0a94151410b8c621c9c05640fb9676057c5c140f5966a2d042c98b4a8167003c05940f3a10202f2008c0110b1103c617689e681c725dc4e6919f153d03565618abf23a62b0205ed11721a611241af82d70de21b7c32b837f0702403470580e3036a0352052ca6314ce171c53480a5061a299c40f8e871bce1dec1ac865305ce02f44b78f5506a20b7c53240bda222070476791b3052a0af421d80bd06d103be2e38571061a3a1c00591111d9e45546f3877b04821d2432986b1210646cc21c80e701990296534805314c101360528143009903960d980e501d502f637280bc80ff0e141bf828103660512025c07f009503b603f873e81d701fc35940e180fe1ff206fc07f0671036e03f8e5681b301fc44d40d580fe4062069c07f1f81033603f8fbc819701fc339401780fe005a064c07f0ce9031e03f8e6e817b01fc33d40b9840e3f62057c9ef0157266c8cf8afc815318c41ca8eea814f1e0c1808ef8810b04340e1817b063a24b42618bbc8107032c1b781931321018e031890d010a020c0c2802b128d020e05380190105029e4a3802b010b24740568511028624d2031d1d7128e254c05688b31256186c031818312a1018e031874d0f1e46ac45c859111f5020e0518a0680ff029c43f8085015601fc041826501463fb41268c8a810b1b1403f8083015e02a405786c5010a029c03f8083017243047ae8019008d02e628887d5030602aa057c6c5010a01fc04187db1eba22a2054c7d1218202a2055c0ab014e02bc45f80a7010a020c743877500fe1b147ae87e121e20322055c8a5018e22a2042c0bd01561dd43a88085014e22a403887ae810b02ac05c87750ea2021404185a1014e07c445280a703e203340c18878819b144442240b98eea1d4405580b91e9e00a412f80c99102144442a40b98052031c45240ab815602e43e580a7233e20aa063c0a7010a020c86e8e86817302e441b8085010602f43ba87730ea237942d0883304220d648718814817b3a1c05340b99056014c05340af8ea63d3a054c0190fe1029e05480a70d861cdc0568085010623142d081431181029e05787e7014e20ec03f80831eba2312057d0f1015102ae00c87ea814f02ac05680a711820c7c2fe88630a2222241558f64814f029c1ac808501060dac40e861d21d22312055c7e70156230400c8807115a01fc041875681571f9c03f8083115a00640148807162a2072053c0a7015a3c5416687e7015a3d9c78a82b300fe020c19e881d05ae09e410388ac815322242888862814f0064403409d85c20de2045c08b011a03040618ab68137023407a406596c218da007c00f0b9e03241d7800f815a003c23987ad1e6e005428b85910f0d003e00780650dd613645554065801e173c05684731e6e145c74392450ee637948df87a0801f02b40f9800f075e0cec298919f00ca14444c085bb014611cc2138f3680cb2b5426c8aae801f257c2b9800f00ca18540e74065809e2a92007c00f0032026a007c1f309c2185431587750ee61d046f2809d001e467c19d89cf00ca01ea04ec98300ca25e204dc9cd233e25da04bcfd10a61003e7e88019040e003a048c019069502262c081ba810f06dc6bf407b808e282a01fc03b02da0902018c22704463e0a016c9b11645004e8768642801f) (ReplayFast.packedGroup 6 0x34795803f012a196c3308663061a1a8c369809101520dec1c682c104e200745f08b93169a2dfc79f832917162e447df8b59034204d200ecb6316ee03841948b74801f00345d68b8d173a00ec01f830d012202a41bd838d1ac62dca001c02f0cc61b4c32d8081001200b40058005001a094c0428bcd0bca2f4c001829309d601742fc85ff0c1a003c5c182c101c209bc5e8801d06521e045e2832d1e5e422c5b5402f8102002c0068085179a13ac31886350c1a01cc03b8d09006a00e45e3806507e6041c099400f856e0aec33186d30cb62f345c185e501c239945e98bd106522f12002c00d0102002c275805d005a0024306807b000a094c1008bcd00062e0c14980df005e055c03b80490cb61e6472d800e805f18340068913179a01741498b8301be2f4403d802f00aa0df45e281cd0232018c26488f8805f1834036807a800b183403d800d0102002c275802d001218c401b8293005e0dec19e8349072a0b1401383590da20b5c32f86b11e5601cc0028039007a1bd489086210dae1b8418b8ea916f62d645c38059014d00be01680810012002c01b860d00f600bc775830d007e012c030805500db2a64052890b1d0e047c87e406184922dea02ac30d0526017406f875906fa1e1c3188ad100c605ac0eb8b170ada13bc576847d0f21012e1248b9c805f00b40408009001600dc00684eb02ae01dc33186d300962e343b380610f0e00ba025c02d01020024005803700960154030c5171e6e02b202ac341001a13ac149815700ee198c36982c300aa0034275829302ae01dc33186d317120b12017c00d09d60a4c0ab80770cc61b4c161826f0c1a00ba025c00d0102002c275802d001200dc149815700ee198c369805d01be1d9c02540558c1a01ec52c919f1499012e0068081001613ac0168009006e0a4c0ab80770cc61b4c161826f0c1a1e1c01740498c1a01ec14980770cc61b4c16280050076387c6244037801a13ac5d68b7d0092012c01c803d006e00a45ae8ba9169e055c0bf841f00ee2ebc5d586650ab210dc78e404b80e6196c33186650d0a1b4c37387670d6a2e9c5d8804b068243445d98297087a119c56b81d101b1012e306807b1dd60c341908b670362057c3b1814100c6246c09e84d90c2a0404716404996fa0034318837b06920e5401480730cc6199436986e715ae1ad45d98329176100a601c803700762d745a78029172900be59189b10c1a01ec591802f0092147406e865b0172396c2ba86f4809300e401e9076805f2c8c306807b0ae23dfc05c874714b21b7c1a0872b05f5003e137800f164601a4095857103c602e4624400f899208947438e29099d002e59d800f00162cb4040863102fe02c2007c081168a003c5a5843d0091003e0408b4500122cd4030802d052600bc0078b49167617e42ff804b07d22d1c1b38055098e1b7419483351dd5012e0408b4500122cd4030802d052600bc0078b49168210e41948b3d00962cc2024cb3b00162cb4017802d00122cd41498081168a039c36a846504de1c5438c80a70d621b4c59982c504820dec1868eea801f037c598400b805e00b40048b35052601840408b4501ce003c26a80490e5601d421d800b1c720704065400b9676003c005800900d901d601780490e562cec00784d500160024202806d87d2092407d400f8102003c4de80ac801f00bc0058b3f010217ec31a8b470802128c03a8ad10952003c1ec811c809304540178081168a002459a8061005a0a4c59880df169218c40248b4107d22d1c86d856d098e2b6a024c02f01022d140048b3500c200b414980df1692039c21c8ecd00961c5459e8be906522d2a017c00b010218d4215802d01022d142f28b4b001a18c431a8f3f166e0264599828704e201b40248b4107d200bc5a3404980162cfc1cd8081168a10e40368635086600b42f28b4b1e7e2cdc04c85fb001217fc0ff800d0092094c59a81eb05260184073860d00fa2cb490981a101ee04145ff80da80fb115c00685f90bfe18d408a830b034a3bd42ed809b021a0cd4054406d80160264024800d0012094c59a802d01022d142f28b4b1e7e2cdc0f58b3f05260184073806d07d205fc0bd8b41165a2cc45978439073603e403e406d801a002404c8253068200b40408b450bca2d2c79f8b37166609c431a82870c622d1c3af856d02de014c4cf400b813202040168009166a0a4c0308b4501ce0fcc1ef8b47168210e4005806d016e107c5a18b470c1a01d44348b2d1cda27ec0d080c7020a2ffa05bc63109521f5a036cb47001a2ccc01680810c6218d41468b2b04ee00be2b688d48017002400683df005e03d459a8b410b2602045a2843907e62d1c1298b33077200b414980e70c6a002c201841f1e7e09cc1468b2b166e010403686cf0e2619343af846280db079472f86a9021e0962005c34101022d1421c8b47005a002459a829300c2039c5a183a100da01d405b8b2d1cda05dc00580c680db2d1c31885fd095212bc2558b2f16923e2c0e5845d0ada077a017c00907be2d0459a8b3303ca00b437a81170d6e2cac384810a805b02040068bbf167213ac01686610d461974334865b00122e8c318802f00da2edc0668103172e00ec058800d0c1a0fcc1f48bbb177a249c1cd8b5101a603dc9094103801a09245db40cd801a05fc0bb8bc116d2331c5c040b18ada))) (q (q (ReplayFast.packedGroup 6 0x74056802b00ca01840298e870eea1d0400c80030b6e243c0218029001d000e00b82e7121e0ee42c78587040215bc0448051000627ec04f8deb20d23fd40074065803602cc02981830032003474387731bca02cc28880e3236e16f484f80b305ce3a1c3b98de50a2201b4717835906a209a42db80e30eea1cc4032818b0326140c20182eb013e008a036c52101c50196173835306b23a1c3b98de51c5e148428880e280c3014c03080ad0a8e02940ab8e8706761dec3bf86530de201944c180ef12fd0196308919f00f61fb47c4909523ee377c15085cd01c90186022802a805f00bc0cd834501e2017a008c6110db1000615f8001116602b2000cae300222a3c30d926b00020d641af9071149d000645780610a2e00048648403218e095459090e916450186457819b0032280c31e878b1c4e1d440d281151c3a0bdc52785f305aa41c41ab825500c20ddc51a8f1b066e2c82030c19b1c2d015e0cd860e802349ac32080570021017e9168032802300643208083115e00440ca8109057d01761ab8e1705f10166838800c8007000c174405780063a8a02ac0032001014600184928097000c2b04049800618da004c009149901160c1802e807f005403c802e807b388c3b986e10eea389c00a803f04de011401e8a210e7a0292022ce230efe1bc43b986e11bca23d43d8879b120a434c07983150d8e0a4c076403f9c461dfc37887731bca00fc47a87b10f362454468890521a60dfc71c8fa1036a0ae415a84490a2603aa01fce230efe1bc43b986e10eea389c00a803d014a054c510403d9c461dd4713924103061cea01dd06d006f0454288902d001900c600181f10c8218dc2db8ac318c22b02013c611023e050c0f8906d0db244ac4b58027149617cc02f402f8a22003200bc00303c100360188017001a00bc74387750ea21d0400c85310076174c4f44031802e00340178e870eea1d443a0861100622c1c1428afc8063003400b802f1d0e1dec32987751c4e1d0401b8afb233a08040184037801a3a1c00b86110ee637943bd8653006b48148fc88b90566117c1ac8056802f00bc01a8037007a003400b919f14ee47f457d403d801a005c00a8e870ee637943ba875113320b9c8de8996806f00dc01a403b812e27a201ac035003227ba01ac0ab001900be0068019005e02bc0178885042e00bc57e8053001900be006802f00a6005c006802f0076467c01a8973104e085a01ac00d005e00ec8cf8e870ee637943bf80f3006a259c0778996806b00bc006803b1d0e1dec32987751c4e1d0401a80308077003474387731bca006400b89c5007626dc84089ea807700dc00c87f7042d00de00b8019138a0034743877b0ca6256440b89ea805f21ec0068e870ee61dfc6f28037042e00ba01bc00d1d0e1dec329801714ee265440b8af8806b08042db8035001a006474387750ef61dfc3628e270de200dc01d82fb233a2aac4ca811f02420aec90c807e8077194c4f4817312b100de00c8037007316dc0458216806f00340298a39099227a201ac00d0032005c53b919d138900be51c801714ee027484080bd13d100b633480c8803b07c419e8e49015a19040628f6704620bcc1ac846f026e1e1a00bc00d002e007406781f0803b003400e8017059a3aac6f383591e2a02b200ec017059a1a3200bc00d002e01c457c8e870ef6194c0168aef15fa44442a591b2802f00640068611003a3a1c16a82e70eea1dec3b981f11c4e1d443a48de510ee28e44f48af91d562bec2bb91f1227245a484c8e1d099216540f3849b01fa0e9c02284b1091a005a016c0030ab50076006801f1d0e19043ba877309321d446f281f115f246f457d400d9616003457f400f85ce0ddc1a8835304d2064c068400d803a00343a0800f133a028c75982011efe01a2007c00f001900a6236874a803b0014584400f80320f5c4f8400d8eba222c0068633001e00a400e808f013e028c20f899d005600b41108f1904fa06640fb402d87720954827801913e10076014802d001a18cc445879d085e2c240178ff5003a09a488a80d0803b00343198029005a1e745848ff5085e00bc759899d0822222c00e8f8914fa0f142c5402f801a18cc05d802f00de16040a5402f9c2e065c80581aa805b0ee422f8cb300d100a6113899d0056007400686331116179c7c4845f14fa423471a842b013e104420682d305d500762e38068801f01443c5875d1116003c01581dd04420bac1ac90e300d1003e00686331116028c0278b0904ca395411082b304fa17a441785bd03a5003600181e115fd002e0018a44801325ac50982bb001200644dd800b06b20d5412a835305aa184431586d90eea045436291ad0351002e50983ab12d500260cd873a800b013c0154003815a11cc001863107fe15b2001c081010a000c0028081001600b4004800f007209240068bad171a2e740b2803f061a0244056837b0a8e19fa006c00d0c62179400e8b7d16f62e4c01f830d01520ca42b580ac803b17940b280631e6a379a007c0030492000c002800d0102002c275802d001218340078b7d00522e545ae80730cb6197434a86691db62d3c90981a1020a2de45b380870a1e11aa007c293001e179400684eb0bf217fc31a860d003a2e845ad802f01520cd4082830b026500be5bd805d071a0ca45b28b9f02463aa200ec29300ba) (ReplayFast.packedGroup 5 0xdc11482428003000c3048357231601bc0004009806a010a003c0490006007c0048007007a0034022845d00b50026480835706aa181c15840078006007c00280f1034e069491682e504fa00cc1ab8009005604140a682f90cee0734022802901d216ac02584bf0646058a002c02f00760112001c0ad032a3cb40c98197000a0d340058003007216e400d8f9d0f12001a005cf2d015a0654002834d0326002c7ce8fec80170084002837500023cb40568195069a064c00d85bb0146002c0ad800f00460804219840307723fc2002c0251eaa3cb40188511000600040028016804b3cb401880ad032a0b9c1a7802508fe029400e84fb037e40ca012c0ad05c20094796834f05ce0b5401881950002011c3c6804d00062c342de8511014a445c00e404d8ae6056c10082f50dae1444325861d0039011e17080251e5a0d3c16a86db0aaa0bd2021c0430019001e00381e8801b00c400640218042144400b400d8a160032022c50d0019010e205800c807f104c006403d882a003201dc417001900de207800c806b14bc006403183360032017c495001900ae24b800c804b01ec012806b0006013c0004025801a144401240038026000c010d0f10019000e28880208003000c00040298006018a013c00300d1009600189da8043000c567401d800628a200cc0031309005e0018ad0802b000c42f4013800600ac00040118a120032004c19f0019000e00980170006004448a8009007e004c00180110c221ed40048e87042e1dec3b989430ca6379401a894480230044288800d09ce005c0098009003201ac0cd8015202e0d6444f851700ad005e05681950011004e00480ad01423a5c00940118006002400b801104ae2882008c003158600741738010803b000c6468abe80233a1c3ba8751000600241ac8f5506a2095406a400980220024743800314c225f43bd86531586205c55f4011815a002431180308013005c00c8003015a00740048f870516173c01d88f50a22009c0064009803a00547248009029a00ba004c0170006007400482d7007a1284008401d806e3a1c3ba8e27002e0bdc16a8511009a003200bc0ad0006044c0228019008e14c42e092051bce0acc1ac8f15002a144402c401388e60d74009819d20ad004e00e815a801f0b9c7c28e2117ae07b4321400380063e0c001800f1d0e1dd405180170b760454094812d20c208040ad800b0026007605181a70b7611cc79b835d085e009450485a904c5005e00782f100a63a1c3ba80030b76028c1738f83022a418410081311e5a065c0cd8020801f006474387750e82003c04b82010ea214c4001857302b1003e02980390007)) (q (ReplayFast.packedGroup 2 0xd8c1b082e706a209542f480670eba1d6c3628de504f63d74883804101ae024c291802c800300c4000808d016a02fc06080c30036003402a82fc800300040788005000e00ac02f4007807e0112000c0070012000400680450c1201741a94001800e0024001800100224704916800b06ae00dc13e400b9c2e) (ReplayFast.packedGroup 1 0x6000428880048007000c2db8012800b009c0018019002e005400086190b8e02b402a80a5057603fc8dd801d06b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25565 : (runProg 6 (evenMask 217) (s25565,get4 s25565 0) p25565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4300,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5405 u114 114) u120 120),Z864,Z864⟩,⟨(R u100 Z1866 100),(R Z6749 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5633 u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),(R Z6940 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3415⟩,⟨⟨(R u1 Z401 1),Z4830,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1328,(R Z5828 u115 115),Z1328,Z1328⟩,⟨Z2310,Z7231,Z2310,Z2310⟩,Z3644⟩,⟨⟨(R Z593 u80 80),(R Z5273 u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6306 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7491 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4430 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5467 u106 106) u114 114),Z932,Z932⟩,⟨(R u102 Z1960 102),Z6774,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u102 Z292 102),(R (R Z4674 u114 114) u115 115),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1149 7),(R (R Z5756 u106 106) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2149 46),Z7050,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3471⟩,⟨⟨Z460,Z4869,Z460,Z460⟩,⟨Z1373,(R (R Z5858 u114 114) u124 124),Z1373,Z1373⟩,⟨(R u63 Z2413 63),Z7275,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3708⟩,⟨⟨(R u78 Z683 78),(R Z5293 u115 115),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1672 1),Z6398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7596 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4562 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5488 u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),(R Z4715 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R (R Z5775 u106 106) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2222,(R Z7173 u80 80),Z2222,Z2222⟩,Z3525⟩,⟨⟨Z518,(R (R Z4889 u114 114) u115 115),Z518,Z518⟩,⟨(R u84 Z1428 84),Z6002,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2451 u127 127),(R Z7403 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5342 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6518,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2827 63),(R Z7751 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4582 u106 106) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5611 u106 106) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2050,Z6866,Z2050,Z2050⟩,Z3355⟩,⟨⟨(R u7 Z341 7),Z4792,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5804 u114 114) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2252,(R Z7198 u80 80),Z2252,Z2252⟩,Z3572⟩,⟨⟨Z553,(R Z5205 u120 120),Z553,Z553⟩,⟨(R u63 Z1562 63),(R Z6130 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2488,(R (R Z7449 u28 28) u80 80),Z2488,Z2488⟩,Z3829⟩,⟨⟨(R Z784 u14 14),(R Z5384 u114 114),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u100 Z1848 100),Z6634,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2875 u120 120) u127 127),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4330 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R Z5413 u124 124),Z883,Z883⟩,⟨Z1897,Z6753,Z1897,Z1897⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4643 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5638 u114 114) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),(R Z6961 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3425⟩,⟨⟨(R u65 Z421 65),Z4834,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R Z5833 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R Z598 u80 80),Z5278,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1639,(R Z6322 u80 80),Z1639,Z1639⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7526 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R Z5471 u106 106) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1969 102),(R Z6784 u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4683 u114 114) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5761 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R (R Z7072 u28 28) u80 80),Z2189,Z2189⟩,Z3489⟩,⟨⟨(R u78 Z467 78),(R Z4873 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1386,(R (R Z5869 u120 120) u124 124),Z1386,Z1386⟩,⟨(R u63 Z2420 63),(R Z7294 u80 80),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3725⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5301 u114 114) u124 124),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,Z7627,Z2761,Z2761⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4569 u106 106) u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5494 u114 114) u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),Z6818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),Z4769,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R (R (R Z5780 u106 106) u115 115) u120 120),Z1210,Z1210⟩,⟨Z2236,Z7181,Z2236,Z2236⟩,Z3531⟩,⟨⟨Z526,(R Z4894 u115 115),Z526,Z526⟩,⟨(R u84 Z1437 84),Z6018,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2455 46),(R (R Z7413 u28 28) u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3784⟩,⟨⟨(R u71 Z748 71),Z5348,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z6542 u28 28),Z1779,Z1779⟩,⟨Z2831,(R Z7759 u28 28),Z2831,Z2831⟩,Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5615 u106 106) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2055 u36 36),(R Z6902 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3373⟩,⟨⟨(R u71 Z361 71),(R Z4796 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5811 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z7205 u28 28),Z2261,Z2261⟩,Z3614⟩,⟨⟨Z561,Z5215,Z561,Z561⟩,⟨(R Z1574 u29 29),Z6190,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7455 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3835⟩,⟨⟨(R u1 Z819 1),(R Z5391 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6717,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4346 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z5435,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1903 102),Z6759,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z268 u14 14),(R Z4654 u115 115),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R Z5643 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z6997 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3437⟩,⟨⟨(R u65 Z428 65),(R Z4860 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5841 u114 114) u124 124),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3689⟩,⟨⟨(R Z625 u29 29),(R Z5283 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1654 u94 94),(R Z6338 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2629,(R Z7578 u28 28),Z2629,Z2629⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4453,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R Z5476 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6789 u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z316 7),(R Z4694 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R Z5765 u106 106) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R Z7078 u80 80),Z2200,Z2200⟩,Z3501⟩,⟨⟨(R u78 Z483 78),Z4879,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1391,(R Z5970 u80 80),Z1391,Z1391⟩,⟨Z2431,(R Z7302 u80 80),Z2431,Z2431⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R (R Z5310 u120 120) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2769 u125 125),Z7717,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4573 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5499 u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2013 71),(R Z6842 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3333⟩,⟨⟨(R u71 Z333 71),(R Z4778 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2240,(R Z7189 u80 80),Z2240,Z2240⟩,Z3547⟩,⟨⟨Z543,(R Z4899 u124 124),Z543,Z543⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6058,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2461,(R Z7418 u80 80),Z2461,Z2461⟩,Z3803⟩,⟨⟨Z768,(R Z5375 u106 106),Z768,Z768⟩,⟨(R Z1790 u36 36),(R Z6558 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u63 Z2836 63),(R Z7767 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4610 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,Z5621,Z1077,Z1077⟩,⟨(R u100 Z2061 100),Z6910,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3380⟩,⟨⟨(R u71 Z367 71),Z4805,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R Z5818 u115 115),Z1288,Z1288⟩,⟨Z2275,Z7216,Z2275,Z2275⟩,Z3619⟩,⟨⟨(R Z571 u28 28),Z5238,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1584,Z6210,Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z7463 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨(R u1 Z828 1),(R Z5395 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1857 100),Z6737,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2941 57),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4358 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z5440 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1923,(R Z6764 u80 80),Z1923,Z1923⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u78 Z287 78),Z4659,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1141 7),(R (R Z5650 u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2141 46),Z7042,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3445⟩,⟨⟨Z450,(R Z4864 u106 106),Z450,Z450⟩,⟨(R Z1365 u28 28),(R (R Z5853 u114 114) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z7262,Z2402,Z2402⟩,Z3694⟩,⟨⟨(R u78 Z632 78),Z5288,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1659,(R Z6362 u28 28),Z1659,Z1659⟩,⟨Z2719,(R Z7591 u28 28),Z2719,Z2719⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4462 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5482 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1984 7),Z6795,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4703 u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R Z5770 u106 106),Z1196,Z1196⟩,⟨Z2212,(R Z7130 u28 28),Z2212,Z2212⟩,Z3517⟩,⟨⟨Z499,(R Z4884 u115 115),Z499,Z499⟩,⟨(R u84 Z1422 84),Z5986,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2440,(R Z7358 u28 28),Z2440,Z2440⟩,Z3756⟩,⟨⟨(R u7 Z719 7),Z5320,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6498,Z1712,Z1712⟩,⟨(R u126 Z2807 126),(R Z7744 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4032 u115 115)⟩⟩,⟨⟨⟨Z87,(R (R Z4577 u106 106) u120 120),Z87,Z87⟩,⟨Z1046,(R (R Z5506 u120 120) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z6847 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341⟩,⟨⟨(R u7 Z337 7),Z4786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R Z5796 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,(R Z7194 u80 80),Z2245,Z2245⟩,Z3564⟩,⟨⟨Z547,Z5200,Z547,Z547⟩,⟨Z1553,(R Z6110 u80 80),Z1553,Z1553⟩,⟨Z2472,(R Z7439 u80 80),Z2472,Z2472⟩,Z3823⟩,⟨⟨(R Z779 u14 14),(R (R Z5379 u106 106) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1817 u115 115),Z6606,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2843 63),Z7829,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4627 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1097 u30 30),Z5628,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u100 Z2074 100),(R Z6933 u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z4810 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5823 u114 114) u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z7223,Z2295,Z2295⟩,Z3635⟩,⟨⟨Z581,(R Z5269 u106 106),Z581,Z581⟩,⟨(R Z1604 u127 127),Z6242,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2522 57),(R Z7471 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R Z5400 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6744,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2949 121),Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4302 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z871,(R (R Z5406 u114 114) u124 124),Z871,Z871⟩,⟨Z1871,Z6750,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4638 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5634,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z6941 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3417⟩,⟨⟨(R u1 Z404 1),Z4831,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1336 u94 94),(R (R Z5829 u115 115) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2321 u61 61),Z7241,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3645⟩,⟨⟨(R Z594 u80 80),(R (R Z5274 u106 106) u120 120),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z6310 u28 28) u80 80),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7508,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4431 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R Z5468 u106 106) u115 115),Z935,Z935⟩,⟨(R u102 Z1962 102),(R Z6779 u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4675 u114 114) u115 115),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1158 71),(R Z5757 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z7052,Z2151,Z2151⟩,Z3472⟩,⟨⟨(R Z461 u14 14),(R Z4870 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1374,Z1374⟩,⟨(R u63 Z2415 63),Z7286,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3713⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5294,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u1 Z1674 1),Z6406,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7602,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4566 u106 106) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z5489 u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z4722 u120 120) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5776 u106 106) u114 114) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2224,Z7175,Z2224,Z2224⟩,Z3527⟩,⟨⟨Z519,(R Z4890 u114 114),Z519,Z519⟩,⟨(R u84 Z1431 84),Z6006,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2452 u127 127),(R Z7404 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3778⟩,⟨⟨(R u71 Z742 71),Z5343,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 (R u100 Z1739 100) 102),Z6522,(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨Z2828,(R Z7754 u28 28),Z2828,Z2828⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4583 u106 106) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5612 u106 106) u115 115),Z1056,Z1056⟩,⟨(R (R Z2052 u36 36) u38 38),Z6868,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),(R Z4793 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R (R Z5805 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z7199 u80 80),Z2254,Z2254⟩,Z3579⟩,⟨⟨Z555,(R Z5212 u106 106),Z555,Z555⟩,⟨(R u63 Z1563 63),(R Z6174 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2497,(R (R Z7450 u28 28) u80 80),Z2497,Z2497⟩,Z3830⟩,⟨⟨Z811,(R Z5387 u120 120),Z811,Z811⟩,⟨(R u100 Z1849 100),Z6654,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4334,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R Z5415 u120 120) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1899 102),(R Z6754 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5639 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6972 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R Z4835 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R (R Z5835 u120 120) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7249 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3661⟩,⟨⟨Z599,(R Z5279 u114 114),Z599,Z599⟩,⟨Z1641,(R Z6326 u80 80),Z1641,Z1641⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7527 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4447 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),Z5473,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6785 u80 80),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z312 7),(R (R Z4686 u114 114) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R (R Z5762 u106 106) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z7074 u80 80),Z2194,Z2194⟩,Z3491⟩,⟨⟨(R u78 Z472 78),(R Z4874 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨Z2423,(R (R Z7297 u28 28) u80 80),Z2423,Z2423⟩,Z3726⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R Z5305 u115 115) u124 124),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2764,Z7639,Z2764,Z2764⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4570 u106 106) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5495 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),Z6835,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323⟩,⟨⟨(R u71 Z330 71),(R Z4774 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2237,Z7182,Z2237,Z2237⟩,Z3534⟩,⟨⟨Z529,(R (R Z4895 u115 115) u120 120),Z529,Z529⟩,⟨(R Z1443 u124 124),Z6026,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u46 Z2456 46),(R Z7414 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3786⟩,⟨⟨(R u71 Z749 71),(R Z5350 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z6546 u28 28),Z1782,Z1782⟩,⟨Z2832,(R Z7762 u28 28),Z2832,Z2832⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4598 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),Z5618,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6903,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3375⟩,⟨⟨(R u71 Z363 71),(R Z4797 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5812 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2263 u36 36),Z7208,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3615⟩,⟨⟨Z564,(R Z5216 u114 114),Z564,Z564⟩,⟨(R u93 Z1580 93),(R Z6194 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7456 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3837⟩,⟨⟨(R u1 Z823 1),(R Z5392 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),Z6719,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2902 u54 54) u64 64),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4350 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z5437 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1905 102),Z6760,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4655 u115 115),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z5645 u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z7018,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3439⟩,⟨⟨(R u65 Z431 65),(R Z4861 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5845 u115 115) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7253 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3690⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5285,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6346 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2632,(R Z7588 u28 28),Z2632,Z2632⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R Z5478 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6790 u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z317 7),(R Z4695 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5766 u106 106) u124 124),Z1182,Z1182⟩,⟨Z2204,(R Z7079 u80 80),Z2204,Z2204⟩,Z3503⟩,⟨⟨(R Z490 u106 106),(R Z4880 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1392,Z5974,Z1392,Z1392⟩,⟨Z2432,(R Z7304 u80 80),Z2432,Z2432⟩,Z3746⟩,⟨⟨(R u7 Z713 7),(R Z5317 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),Z7729,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4574 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R (R Z5501 u115 115) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),(R Z6843 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3335⟩,⟨⟨Z334,Z4780,Z334,Z334⟩,⟨(R Z1232 u120 120),(R Z5790 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2241,(R Z7191 u80 80),Z2241,Z2241⟩,Z3550⟩,⟨⟨Z544,(R (R Z4901 u120 120) u124 124),Z544,Z544⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6062 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2463,(R Z7419 u80 80),Z2463,Z2463⟩,Z3805⟩,⟨⟨Z775,(R (R Z5376 u106 106) u114 114),Z775,Z775⟩,⟨Z1791,(R Z6566 u28 28),Z1791,Z1791⟩,⟨Z2837,Z7802,Z2837,Z2837⟩,Z4222⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4614 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,(R Z5622 u120 120),Z1079,Z1079⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6912,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),Z4806,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,Z5819,Z1296,Z1296⟩,⟨(R u100 Z2277 100),(R Z7217 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3620⟩,⟨⟨(R Z572 u28 28),Z5239,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1585,Z6214,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z7464 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R Z5397 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6738 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u57 Z2946 57),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4362 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5464 u106 106),Z907,Z907⟩,⟨(R u102 Z1951 102),Z6765,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4662 u120 120),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1143 7),(R Z5753 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2143 46),(R Z7043 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3446⟩,⟨⟨Z454,(R (R Z4865 u106 106) u120 120),Z454,Z454⟩,⟨(R Z1366 u28 28),(R (R (R Z5854 u114 114) u115 115) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 Z2404 63),Z7271,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3696⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5289 u120 120),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7592 u28 28),Z2735,Z2735⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4463 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5484,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),Z6797,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4704 u115 115) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R (R Z5771 u106 106) u120 120),Z1197,Z1197⟩,⟨Z2213,(R Z7133 u28 28),Z2213,Z2213⟩,Z3519⟩,⟨⟨Z503,Z4885,Z503,Z503⟩,⟨Z1423,(R Z5990 u28 28),Z1423,Z1423⟩,⟨(R Z2448 u127 127),Z7379,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3762⟩,⟨⟨(R u7 Z720 7),(R Z5321 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z6502,Z1720,Z1720⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7748 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4033⟩⟩,⟨⟨⟨Z88,(R (R Z4578 u106 106) u120 120),Z88,Z88⟩,⟨(R Z1049 u29 29),(R Z5608 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),Z6851,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z4789 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z5799 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2246,(R Z7195 u80 80),Z2246,Z2246⟩,Z3566⟩,⟨⟨Z548,Z5201,Z548,Z548⟩,⟨Z1558,Z6114,Z1558,Z1558⟩,⟨(R Z2479 u64 64),(R (R Z7444 u28 28) u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3826⟩,⟨⟨(R Z780 u14 14),(R (R Z5380 u106 106) u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1845 100),Z6618,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4628 u114 114),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5629 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R (R Z6936 u28 28) u80 80),Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z4811 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5824 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2296 46),Z7224,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3637⟩,⟨⟨Z582,(R Z5270 u106 106),Z582,Z582⟩,⟨Z1606,(R Z6294 u80 80),Z1606,Z1606⟩,⟨(R u57 Z2524 57),(R Z7474 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5401 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),Z6745,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2951 121),(R Z4290 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4306 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R Z5409 u115 115) u120 120),Z873,Z873⟩,⟨(R Z1893 u38 38),Z6751,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4640 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5635 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2097 57),(R Z6945 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R Z4832 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R (R Z5830 u115 115) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z7244,Z2336,Z2336⟩,Z3647⟩,⟨⟨Z596,(R (R Z5275 u106 106) u124 124),Z596,Z596⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6314 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z7518,Z2570,Z2570⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5469 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1963 102),(R Z6780 u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z304 7),(R Z4679 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5758 u106 106) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2154 46),(R Z7069 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3475⟩,⟨⟨(R Z462 u14 14),(R Z4871 u115 115),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1379,(R (R Z5864 u115 115) u124 124),Z1379,Z1379⟩,⟨(R u63 Z2417 63),Z7287,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3716⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5295 u120 120),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R Z6410 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2746,Z7614,Z2746,Z2746⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4567 u106 106) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z5491 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z6814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨(R u71 Z327 71),(R (R Z4723 u120 120) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5777 u106 106) u114 114) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2225,(R Z7178 u28 28),Z2225,Z2225⟩,Z3528⟩,⟨⟨Z523,(R (R Z4891 u114 114) u120 120),Z523,Z523⟩,⟨Z1432,Z6010,Z1432,Z1432⟩,⟨(R Z2453 u127 127),(R Z7406 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3780⟩,⟨⟨(R u71 Z745 71),Z5344,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6534 u28 28),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2829,(R Z7755 u28 28),Z2829,Z2829⟩,Z4189⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4584 u106 106) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5613 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6878,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),(R Z4794 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R Z5807 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,(R Z7201 u80 80),Z2255,Z2255⟩,Z3611⟩,⟨⟨Z557,Z5213,Z557,Z557⟩,⟨(R u63 Z1571 63),Z6178,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2501 u110 110),(R (R Z7452 u28 28) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3832⟩,⟨⟨(R u1 Z814 1),(R Z5388 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6678,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2888,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4338,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R Z5433 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1900 102),Z6756,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5640 u114 114) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2105,Z6978,Z2105,Z2105⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R Z4836 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5838 u114 114) u115 115),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5281,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1650,(R Z6330 u80 80),Z1650,Z1650⟩,⟨(R (R Z2585 u54 54) u58 58),Z7548,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4450 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5474,Z943,Z943⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6786 u80 80),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z4687 u114 114) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5763 u106 106) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z7075 u80 80),Z2196,Z2196⟩,Z3498⟩,⟨⟨(R u78 Z477 78),Z4876,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨Z2428,(R Z7298 u80 80),Z2428,Z2428⟩,Z3727⟩,⟨⟨Z705,(R Z5307 u120 120),Z705,Z705⟩,⟨(R u65 Z1694 65),Z6430,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2766 u125 125),(R Z7693 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4571 u106 106) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5496 u114 114) u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2010 71),(R Z6839 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326⟩,⟨⟨(R u71 Z331 71),Z4775,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),(R (R Z5783 u106 106) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2238,Z7183,Z2238,Z2238⟩,Z3545⟩,⟨⟨Z540,(R (R Z4896 u115 115) u124 124),Z540,Z540⟩,⟨(R u93 Z1487 93),(R Z6042 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 Z2458 46),(R Z7415 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3789⟩,⟨⟨(R u71 Z751 71),(R Z5373 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),(R Z6550 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2833 63),(R Z7763 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4213 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4602 u115 115),Z141,Z141⟩,⟨Z1072,(R Z5619 u114 114),Z1072,Z1072⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6904,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3376⟩,⟨⟨(R u71 Z364 71),(R Z4803 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5814 u120 120) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2264 u36 36),Z7210,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3616⟩,⟨⟨(R Z569 u28 28),Z5218,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7460 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3840⟩,⟨⟨(R u1 Z825 1),Z5393,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6720,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4351 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5438 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1911,Z6761,Z1911,Z1911⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z270 u38 38),Z4657,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5647 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z7038 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨Z440,(R (R Z4862 u106 106) u114 114),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5848 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z7254 u28 28),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3691⟩,⟨⟨(R u78 Z629 78),(R Z5286 u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6350,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2634 u52 52),(R Z7589 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3895⟩⟩,⟨⟨⟨Z35,(R Z4458 u120 120),Z35,Z35⟩,⟨(R Z969 u115 115),(R Z5479 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1977,Z6793,Z1977,Z1977⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4698 u115 115) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R (R Z5768 u106 106) u114 114),Z1184,Z1184⟩,⟨Z2207,(R Z7097 u28 28),Z2207,Z2207⟩,Z3505⟩,⟨⟨Z493,(R Z4881 u124 124),Z493,Z493⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨Z2434,(R Z7322 u28 28),Z2434,Z2434⟩,Z3753⟩,⟨⟨(R u7 Z714 7),Z5318,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z6454 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),(R Z7735 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4575 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5503 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6844 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3337⟩,⟨⟨(R u7 Z335 7),(R Z4782 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5792,Z1235,Z1235⟩,⟨Z2242,(R (R Z7192 u28 28) u80 80),Z2242,Z2242⟩,Z3551⟩,⟨⟨Z545,Z5193,Z545,Z545⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6086,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u46 Z2465 46),(R Z7420 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3806⟩,⟨⟨Z776,(R (R Z5377 u106 106) u115 115),Z776,Z776⟩,⟨(R u100 Z1793 100),Z6570,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2838,Z7826,Z2838,Z2838⟩,Z4223⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4622,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R Z5623 u124 124),Z1082,Z1082⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6916,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3384⟩,⟨⟨(R Z386 u80 80),(R Z4807 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5820 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2286 100),Z7220,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3632⟩,⟨⟨Z574,Z5243,Z574,Z574⟩,⟨(R u93 Z1590 93),Z6222,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2516 57),(R Z7469 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R Z5398 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),Z6739,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2947 57),Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4363 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R Z5465 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u102 Z1954 102),Z6766,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u78 Z290 78),(R Z4666 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1146 7),(R Z5754 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z7046,Z2145,Z2145⟩,Z3469⟩,⟨⟨Z455,(R (R Z4866 u106 106) u124 124),Z455,Z455⟩,⟨Z1370,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1370,Z1370⟩,⟨(R u63 Z2407 63),Z7273,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3703⟩,⟨⟨(R u93 Z641 93),(R Z5290 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7593 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4554 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5485 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1987 7),Z6807,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4709 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,(R (R Z5772 u106 106) u124 124),Z1198,Z1198⟩,⟨Z2219,Z7155,Z2219,Z2219⟩,Z3521⟩,⟨⟨Z514,(R Z4886 u120 120),Z514,Z514⟩,⟨(R u84 Z1425 84),Z5994,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2449,Z7388,Z2449,Z2449⟩,Z3763⟩,⟨⟨(R u7 Z722 7),Z5323,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z6506,Z1732,Z1732⟩,⟨Z2825,(R Z7749 u28 28),Z2825,Z2825⟩,Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4579 u106 106) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5609 u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),Z6853,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨(R u7 Z339 7),Z4790,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R Z5800 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,(R Z7196 u80 80),Z2248,Z2248⟩,Z3568⟩,⟨⟨Z550,(R Z5203 u115 115),Z550,Z550⟩,⟨Z1559,Z6118,Z1559,Z1559⟩,⟨Z2485,(R (R Z7446 u28 28) u80 80),Z2485,Z2485⟩,Z3827⟩,⟨⟨(R Z781 u14 14),Z5382,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u100 Z1846 100),Z6626,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4630 u115 115),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5630 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6937 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨(R u1 Z396 1),(R Z4828 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,(R (R Z5825 u114 114) u120 120),Z1317,Z1317⟩,⟨(R u46 Z2297 46),Z7226,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3641⟩,⟨⟨Z587,(R (R Z5271 u106 106) u114 114),Z587,Z587⟩,⟨Z1614,(R Z6298 u80 80),Z1614,Z1614⟩,⟨(R u57 Z2525 57),(R Z7482 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R (R Z5403 u114 114) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6747,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2952 121),(R Z4294 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4307 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5412 u120 120),Z882,Z882⟩,⟨(R Z1894 u38 38),Z6752,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5636 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2099 57),Z6955,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z4833 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R Z5832 u120 120),Z1338,Z1338⟩,⟨(R (R Z2342 u110 110) u125 125),Z7247,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R Z597 u80 80),Z5277,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1637,(R Z6318 u80 80),Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7522 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4440,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5470 u106 106) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1966 102),(R (R Z6783 u28 28) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨(R u7 Z305 7),(R (R Z4682 u114 114) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5759 u106 106) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),(R Z7071 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3488⟩,⟨⟨(R Z465 u14 14),Z4872,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1384,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1384,Z1384⟩,⟨(R u63 Z2418 63),Z7289,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3722⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z5296 u124 124),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1677 1),Z6414,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2758,Z7617,Z2758,Z2758⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4568 u106 106) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5492 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),Z6815,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u71 Z328 71),Z4768,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R (R Z5779 u106 106) u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2233,Z7179,Z2233,Z2233⟩,Z3530⟩,⟨⟨Z525,(R (R Z4892 u114 114) u124 124),Z525,Z525⟩,⟨(R u84 Z1434 84),Z6014,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,(R Z7407 u80 80),Z2454,Z2454⟩,Z3783⟩,⟨⟨(R u71 Z746 71),(R Z5346 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z6538 u28 28),Z1765,Z1765⟩,⟨(R u63 Z2830 63),(R Z7758 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4190⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4590,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5614 u106 106) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2054 u38 38),Z6882,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3372⟩,⟨⟨(R u7 Z344 7),Z4795,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5809 u115 115) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2258,Z7202,Z2258,Z2258⟩,Z3613⟩,⟨⟨Z559,Z5214,Z559,Z559⟩,⟨(R u63 Z1572 63),Z6182,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7454 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3833⟩,⟨⟨(R u1 Z817 1),Z5390,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),Z6690,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),Z5434,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1902 102),Z6757,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3018⟩,⟨⟨Z247,(R Z4652 u114 114),Z247,Z247⟩,⟨Z1129,(R (R Z5641 u114 114) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6988,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3433⟩,⟨⟨(R u65 Z427 65),(R Z4859 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R Z5839 u114 114),Z1352,Z1352⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7251 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3670⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5282 u120 120),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6334 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7568 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4451 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z944 84),(R Z5475 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6788 u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R Z4688 u114 114) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5764 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z7077 u80 80),Z2198,Z2198⟩,Z3500⟩,⟨⟨(R u78 Z478 78),(R Z4877 u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1390,Z5962,Z1390,Z1390⟩,⟨Z2429,(R Z7301 u80 80),Z2429,Z2429⟩,Z3729⟩,⟨⟨(R u7 Z707 7),(R Z5308 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6434,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2767 u125 125),(R Z7694 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4572 u106 106) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5497 u114 114) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2012 71),(R Z6841 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3331⟩,⟨⟨(R u71 Z332 71),Z4777,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R Z5784 u106 106) u124 124),Z1222,Z1222⟩,⟨Z2239,(R Z7188 u80 80),Z2239,Z2239⟩,Z3546⟩,⟨⟨Z541,(R Z4898 u120 120),Z541,Z541⟩,⟨(R u93 Z1490 93),Z6050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2459,(R Z7416 u80 80),Z2459,Z2459⟩,Z3801⟩,⟨⟨Z764,(R Z5374 u106 106),Z764,Z764⟩,⟨(R Z1788 u36 36),(R Z6554 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2834 63),(R Z7765 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4603 u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R Z5620 u115 115),Z1076,Z1076⟩,⟨(R u102 Z2058 102),Z6908,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3378⟩,⟨⟨(R u71 Z366 71),Z4804,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5817 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 Z2273 100),Z7211,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3617⟩,⟨⟨(R Z570 u28 28),(R Z5237 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u93 Z1582 93),Z6206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,(R Z7461 u80 80),Z2507,Z2507⟩,Z3841⟩,⟨⟨(R u1 Z827 1),(R Z5394 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6735,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u57 Z2939 57),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4354,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5439,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,Z6763,Z1914,Z1914⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4658,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),(R Z5648 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z7040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨Z443,(R (R Z4863 u106 106) u115 115),Z443,Z443⟩,⟨(R Z1364 u28 28),(R (R Z5850 u120 120) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z7256 u28 28),Z2401,Z2401⟩,Z3692⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5287 u115 115),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6358,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),(R Z7590 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4459 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5481,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z6794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z4702 u115 115) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,(R (R Z5769 u106 106) u115 115),Z1191,Z1191⟩,⟨Z2210,Z7104,Z2210,Z2210⟩,Z3506⟩,⟨⟨Z497,(R Z4883 u114 114),Z497,Z497⟩,⟨Z1421,Z5982,Z1421,Z1421⟩,⟨Z2438,(R Z7356 u28 28),Z2438,Z2438⟩,Z3754⟩,⟨⟨(R u7 Z716 7),Z5319,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z6494 u28 28),Z1706,Z1706⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7737 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4576 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z5504 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6845 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3339⟩,⟨⟨(R u7 Z336 7),Z4784,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5794 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z7193 u80 80),Z2243,Z2243⟩,Z3563⟩,⟨⟨Z546,(R Z5198 u106 106),Z546,Z546⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6102,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u46 Z2467 46),(R Z7422 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3809⟩,⟨⟨Z777,(R Z5378 u106 106),Z777,Z777⟩,⟨(R u100 Z1796 100),Z6602,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2839 63),Z7827,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4226⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4625 u114 114),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1088,(R Z5626 u114 114),Z1088,Z1088⟩,⟨(R u102 Z2071 102),(R Z6917 u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3385⟩,⟨⟨Z387,Z4809,Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5821 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7222,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3633⟩,⟨⟨Z575,(R Z5268 u106 106),Z575,Z575⟩,⟨(R u93 Z1591 93),Z6230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2518 57),(R Z7470 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R u65 Z847 65),Z5399,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6741,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4429 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5466 u106 106),Z917,Z917⟩,⟨(R u102 Z1957 102),Z6770,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4668 u124 124),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1148 7),(R (R Z5755 u106 106) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2147 46),Z7049,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3470⟩,⟨⟨Z456,Z4868,Z456,Z456⟩,⟨Z1372,(R (R Z5857 u114 114) u120 120),Z1372,Z1372⟩,⟨(R u63 Z2409 63),Z7274,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3707⟩,⟨⟨(R u93 Z644 93),(R Z5292 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1668 1),Z6390,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4558 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5486 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4711 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1202,(R (R (R Z5774 u106 106) u114 114) u115 115),Z1202,Z1202⟩,⟨Z2221,Z7167,Z2221,Z2221⟩,Z3524⟩,⟨⟨Z515,(R Z4887 u124 124),Z515,Z515⟩,⟨Z1426,Z5998,Z1426,Z1426⟩,⟨(R Z2450 u127 127),(R Z7398 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R Z5325 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6514,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2826,(R Z7750 u28 28),Z2826,Z2826⟩,Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4581 u106 106) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R Z5610 u106 106),Z1053,Z1053⟩,⟨Z2030,Z6865,Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u7 Z340 7),Z4791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R (R Z5802 u114 114) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,(R Z7197 u80 80),Z2249,Z2249⟩,Z3570⟩,⟨⟨Z551,Z5204,Z551,Z551⟩,⟨(R u63 Z1560 63),Z6126,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2486,(R (R Z7448 u28 28) u80 80),Z2486,Z2486⟩,Z3828⟩,⟨⟨(R Z782 u14 14),Z5383,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6630,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R Z2874 u115 115) u120 120),Z4238⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4631 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5632 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6939 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨(R u1 Z398 1),Z4829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5826 u114 114) u124 124),Z1322,Z1322⟩,⟨Z2306,(R Z7228 u28 28),Z2306,Z2306⟩,Z3642⟩,⟨⟨Z588,(R (R Z5272 u106 106) u115 115),Z588,Z588⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6302 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z7483 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3864⟩,⟨⟨Z859,(R Z5404 u114 114),Z859,Z859⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6748,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2953 121),Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25565 ok25565)
