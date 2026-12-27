import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s29530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915282369413164) (lf 57349) (lf 57349)) (node (lf 12148056227) (lf 8043591149838238384156) (lf 12148056227) (lf 12148056227)) (node (lf 1053962173196812426) (lf 1026937269984591944) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153061708313116862) (lf 7010483405318030360596) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 9740205143287027277830) (lf 1026926274868150283) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 7822230229749414133804) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765570287405265141786) (lf 8634112179761805312100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 738678306798600224) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 136348770959456) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 819754094670823476) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029808365607) (lf 7305604282303086018568) (lf 61029808365607) (lf 61029808365607)) (node (lf 3318163) (lf 8191246185913173721150) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 100062001020952) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1053942375476953142) (lf 106115691389105) (lf 106115691389105)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899)) (lf 116557561364504))) (node (node (node (lf 1335429) (lf 954862082686615563) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 9371765730346996776988) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 1053967664244621384) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 95118293049477) (lf 6443040779) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701915) (lf 1103492968776024076) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 7305793446681575456800) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 98962489540660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66527500755045) (lf 8191093033839028895752) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 12819095707) (lf 119852807815192) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1116992771199860790) (lf 13356277955) (lf 13356277955)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053)) (lf 136348502523928))) (node (node (node (lf 2483101701) (lf 1053941278180196404) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 1116978477548503068) (lf 12416508041) (lf 12416508041)) (node (lf 46734814781461) (lf 1144030862041153620) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 720658410730946582) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 116557561462868) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 1053936877918814252) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1859683) (lf 6124949611188743929864) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 101166210678822) (lf 3506497) (lf 3506497))) (node (node (lf 1261025489527668744) (lf 981870486713761816) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819259547) (lf 8634058110177997701172) (lf 12819259547) (lf 12819259547)) (node (lf 130857656139978) (lf 8781415865796572561416) (lf 130857656139978) (lf 130857656139978)) (lf 3473785)) (node (node (lf 53328528744465) (lf 1053962166686400536) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 1035933474257174592) (lf 125908377182403) (lf 125908377182403)) (node (lf 2089207) (lf 792710507210866700) (lf 2089207) (lf 2089207)) (lf 954848888546885643))) (node (node (node (lf 13221798021) (lf 1026920779927552054) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1035913683048071196) (lf 129204227498147) (lf 129204227498147)) (node (lf 2023647) (lf 8634103167064992415834) (lf 2023647) (lf 2023647)) (node (lf 3522841) (lf 7010483408616565243930) (lf 3522841) (lf 3522841))) (node (node (lf 5570224147) (lf 1117012562409111563) (lf 5570224147) (lf 5570224147)) (node (lf 1482931) (lf 1053936877919010860) (lf 1482931) (lf 1482931)) (node (lf 1876069) (lf 5682272789415183171592) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 909828291610361904) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 1116987273641295896) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 9371999930721760002100) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040943847) (lf 8191246156226359771144) (lf 16040943847) (lf 16040943847)) (lf 85771235328024)) (node (node (lf 15235063971) (lf 6641602571436743295004) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1026926274868412480) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181868252) (lf 7305586274501646270484) (lf 17181868252) (lf 17181868252)) (lf 1116978477548142603)))) (node (node (node (node (lf 548869) (lf 1053936877918584843) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 8633886960198017777692) (lf 12148121765) (lf 12148121765)) (node (lf 13624713357) (lf 1144030862041055304) (lf 13624713357) (lf 13624713357)) (node (lf 17249067201) (lf 8191075026037589147668) (lf 17249067201) (lf 17249067201))) (node (node (lf 221195) (lf 1035933476740448320) (lf 221195) (lf 221195)) (node (lf 96768634470540) (lf 8486313016404165951532) (lf 96768634470540) (lf 96768634470540)) (node (lf 999920078253867210) (lf 9371999957110039068772) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 7305676353091263610912) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670547) (lf 1035953267949748324) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 9371765743541136310324) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 108203214782563847118798886) (lf 828750301493461000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 7453376426261984362564) (lf 3440993) (lf 3440993))) (node (node (lf 6375612447) (lf 1116992771199516696) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 8412670160794827784246) (lf 106115288670369) (lf 106115288670369)) (node (lf 1666396739890462770) (lf 7305586270103599759372) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060483096))) (node (node (node (lf 1335431) (lf 981883684142137396) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 864776896805077020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933443) (lf 1144040757645852744) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 774704907278172292) (lf 125353654517832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 8043645201829859950636) (lf 12819243183) (lf 12819243183)) (node (lf 12913153249393756454942) (lf 134702523662358) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 999887085186564128) (lf 3522869) (lf 3522869))) (node (node (lf 10256524826167014998022) (lf 1117021359777448042) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651826838) (lf 1116991671688036404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1621361843598311524) (lf 7231871349203642138632) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309935)) (node (node (lf 14966841503) (lf 128649974579224) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 2023543) (lf 720652913172807692) (lf 2023543) (lf 2023543)) (lf 139646432641035))) (node (node (node (lf 2483200005) (lf 1144013270459334708) (lf 2483200005) (lf 2483200005)) (node (lf 12416589961) (lf 8412670146501176623132) (lf 12416589961) (lf 12416589961)) (node (lf 186922681532436) (lf 9371972926716181774420) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490065) (lf 7453250300183650320406) (lf 3490065) (lf 3490065))) (node (node (lf 1140957193) (lf 1035944469373550603) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 954857685445673004) (lf 11879702701) (lf 11879702701)) (node (lf 6778806307) (lf 7453115184498247565320) (lf 6778806307) (lf 6778806307)) (node (lf 3162439) (lf 855775195645329446) (lf 3162439) (lf 3162439))) (node (node (lf 10404368998033136959498) (lf 1053928081825431576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142490) (lf 1035926877187604532) (lf 12752142490) (lf 12752142490)) (node (lf 876645) (lf 792708308187611144) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 105563922088092) (lf 126450683084824) (lf 105563922088092) (lf 105563922088092)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023607) (lf 999900281742016524) (lf 2023607) (lf 2023607)) (lf 85768349646859))) (node (node (node (lf 319495) (lf 1116992772206690358) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 8486529180390187106332) (lf 15771984035) (lf 15771984035)) (node (lf 2023575) (lf 9371981937213971415130) (lf 2023575) (lf 2023575)) (node (lf 3277083) (lf 8191075029336124031002) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 1144034161448697946) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8634103141776224976940) (lf 12282388643) (lf 12282388643)) (node (lf 57731139018789) (lf 6493929528659879837704) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 909823888732012592) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635340) (lf 98960878764056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114325175) (lf 8043645207327418089526) (lf 17114325175) (lf 17114325175)) (node (lf 16040911023) (lf 1071931485487693832) (lf 16040911023) (lf 16040911023)) (lf 98965106622488)) (node (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 12101532526851584983048) (lf 1144019866924875840) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1720444884563640382) (lf 5903651739295679725588) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 810742500255236140)))) (node (node (node (node (lf 548875) (lf 1144008871808172043) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 819740898920677404) (lf 15369412773) (lf 15369412773)) (node (lf 1810573) (lf 1117012562409111624) (lf 1810573) (lf 1810573)) (node (lf 3162371) (lf 747678908983590932) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 1116998268757737483) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 999919527894007962) (lf 9372063008604333998182) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 882806692772347936) (lf 3260715) (lf 3260715))) (node (node (lf 117110136348821) (lf 1117018061242564708) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 864790090944610356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805726941383) (lf 7453205256490795139080) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 999906876395864132) (lf 3391845) (lf 3391845))) (node (node (lf 4228112407) (lf 981890277923356696) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 9371900852629469298742) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2007219) (lf 828747003226963980) (lf 2007219) (lf 2007219)) (lf 125353386082328))) (node (node (node (lf 1597579) (lf 98965375418420) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 9150449837458353291292) (lf 15503581351) (lf 15503581351)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 999880488116797460) (lf 3293449) (lf 3293449))) (node (node (lf 647185) (lf 128649974579207) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 8633941012189639344172) (lf 16040452267) (lf 16040452267)) (node (lf 140202699612319) (lf 1103490773510832196) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473719) (lf 7453250307880231714852) (lf 3473719) (lf 3473719))) (node (node (lf 12282159251) (lf 1144050653250650123) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 8412670159695316156468) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181262891) (lf 747672311913824264) (lf 7181262891) (lf 7181262891)) (lf 3391859)) (node (node (lf 35736342749209) (lf 116554675683352) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 8523800679) (lf 738667311682322444) (lf 8523800679) (lf 8523800679)) (lf 810733698323546123))) (node (node (node (lf 10000343173) (lf 864791193341919286) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 9371900838335818137628) (lf 101166211170440) (lf 101166211170440)) (node (lf 14832804037) (lf 9150639019429028773972) (lf 14832804037) (lf 14832804037)) (node (lf 3211543) (lf 7305793441184017317910) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 9150539918246993887276) (lf 1450157) (lf 1450157)) (node (lf 15369789635) (lf 6124985639985762959368) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 891803992664358950) (lf 3293511) (lf 3293511))) (node (node (lf 14698127515) (lf 819749693805658136) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 8486529193584326639668) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 101164197412872) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 12886220956) (lf 1035953265466703896) (lf 12886220956) (lf 12886220956)) (node (lf 12027628456416746422278) (lf 8634031095177303195712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 25233924214) (lf 7453376395475658784780) (lf 25233924214) (lf 25233924214)) (lf 1026906486276390940))) (node (node (node (lf 1368199) (lf 105562176553024) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8634112140179386712092) (lf 26941055131661) (lf 26941055131661)) (node (lf 2031828) (lf 1035953265466703968) (lf 2031828) (lf 2031828)) (node (lf 3391773) (lf 909828290133966874) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 125353654517856) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9371981911925203976236) (lf 1482805) (lf 1482805)) (node (lf 134155788370116) (lf 7453160220494521352200) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 891820490707484740) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397517) (lf 1026919677798285336) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833759) (lf 8633941017687197483062) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144045712696983726) (lf 6051198665889813790732) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 100064886702104)) (node (node (lf 29140078338083) (lf 8486276978811053899804) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829174300739) (lf 9371972915721065496640) (lf 58829174300739) (lf 58829174300739)) (node (lf 141304358887615) (lf 7305604288900155785236) (lf 141304358887615) (lf 141304358887615)) (lf 864785695783780396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790093830291508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8412535038512355262492) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 128649974775880) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 909828289731313684) (lf 3260675) (lf 3260675))) (node (node (lf 24740957921293) (lf 116557561364552) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 819749696624312364) (lf 3154468903) (lf 3154468903)) (node (lf 1810645) (lf 134702523547656) (lf 1810645) (lf 1810645)) (node (lf 3211569) (lf 101165808025632) (lf 3211569) (lf 3211569))) (node (node (lf 954862087519248530) (lf 1053968763756265483) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 9150449850652492824628) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108016365720846502) (lf 6272631650169745866760) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424615) (lf 8781650087062056714310) (lf 3424615) (lf 3424615))) (node (node (lf 10805829783) (lf 1053947873035026456) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795)) (lf 126450682494987))) (node (node (node (lf 7158066364012550996100) (lf 1035926879402246196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 85768350007324) (lf 11879637157) (lf 11879637157)) (node (lf 1728659) (lf 1026937269984690260) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 6051252714582900473878) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 139647037456456) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 981879282807144492) (lf 1450033) (lf 1450033)) (node (lf 193520556818464) (lf 5534653800828964536328) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 7305766427282834440228) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 819740897712504856) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 9371900851529957670964) (lf 16711622837) (lf 16711622837)) (node (lf 131407411962059) (lf 7231889363602151653384) (lf 131407411962059) (lf 131407411962059)) (lf 3375481)) (node (node (lf 35736342732817) (lf 1117009263874179096) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021381) (lf 954868679756546112) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791)) (lf 864776894657298443))) (node (node (node (lf 11074117765) (lf 981884780365135883) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8634058096983858167836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827027) (lf 1035947767908532314) (lf 1827027) (lf 1827027)) (node (lf 3326231) (lf 999881587628425238) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 1026940568519524363) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8634058105779951190060) (lf 3691421747) (lf 3691421747)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 891813892698193962) (lf 3162443) (lf 3162443))) (node (node (lf 8043492070650799079562) (lf 981879282806915096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 8634112153373526245428) (lf 12953575607) (lf 12953575607)) (node (lf 69826438291503) (lf 7453367386077380771848) (lf 69826438291503) (lf 69826438291503)) (lf 9059893259)) (node (node (lf 6644129827) (lf 1117019159478976536) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 8412697187890150195264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153058410315284664) (lf 5682272796012252938260) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1053928083772227612))) (node (node (node (lf 9739988966106397196292) (lf 954868683447631936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 9372062967922403770396) (lf 3288703013) (lf 3288703013)) (node (lf 1558297154224275530) (lf 1117019159478976608) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178789) (lf 6493992592248802672672) (lf 3178789) (lf 3178789))) (node (node (lf 46732801122323) (lf 128649974775819) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 7084369478396991160372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1892455) (lf 6051225685288554807304) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 999910180299456586) (lf 3473755) (lf 3473755))) (node (node (lf 990879889489084564) (lf 1144013269854748696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 175926223028272) (lf 981884780365283382) (lf 175926223028272) (lf 175926223028272)) (node (lf 2105521) (lf 828743704692031500) (lf 2105521) (lf 2105521)) (lf 9060286488)) (node (node (lf 55528894275589) (lf 6715425576528734748700) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698504387) (lf 9150639008433912496192) (lf 14698504387) (lf 14698504387)) (node (lf 140203773386943) (lf 6125039689778361270292) (lf 140203773386943) (lf 140203773386943)) (lf 981879282806915083))))) (node (node (node (node (node (lf 90117) (lf 1035922479140667403) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 810733701276532764) (lf 15369281699) (lf 15369281699)) (node (lf 1663173) (lf 1035944469373550664) (lf 1663173) (lf 1663173)) (node (lf 1148553160883421374) (lf 7231844334202947633172) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 9195012228) (lf 1026926277485690944) (lf 9195012228) (lf 9195012228)) (node (lf 95119232770189) (lf 8043591158634331406380) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 828753601639006240) (lf 3227943) (lf 3227943))) (node (node (lf 83417800140907063963435012) (lf 139646433230859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 8412535051706494795828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 56631493189671) (lf 7453178234893030866952) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342687) (lf 891817186803892286) (lf 3342687) (lf 3342687))) (node (node (lf 2214846491) (lf 1026920777309929496) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1116992771199664182) (lf 106115691389089) (lf 106115691389089)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091)) (lf 119855827861528))) (node (node (node (lf 1597573) (lf 954862086377865268) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 864776895194464284) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339946054) (lf 1117018059967332424) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))) (node (node (lf 10537246853) (lf 125351037042695) (lf 10537246853) (lf 10537246853)) (node (lf 7449600047) (lf 9371765739143089799212) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701903) (lf 1103489670777962516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 882793494874718240) (lf 3424565) (lf 3424565))) (node (node (lf 30238247673875) (lf 1144040758250029158) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 1026919677798449204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273498697) (lf 6272640657369000624136) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)) (node (node (lf 14966579355) (lf 6443040792) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1144014369366736950) (lf 13624713411) (lf 13624713411)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269)) (lf 136347495104523))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 1144000075715379228) (lf 12416589989) (lf 12416589989)) (node (lf 186922681647172) (lf 8486529211176512684116) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 1026937272333533268) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1116987273641525292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 85768349646872) (lf 1269787) (lf 1269787)) (node (lf 12819194011) (lf 9150566944242804670516) (lf 12819194011) (lf 12819194011)) (node (lf 130857656139946) (lf 7231916385199915925512) (lf 130857656139946) (lf 130857656139946)) (lf 3506553)) (node (node (lf 53330676293657) (lf 1117012562409111576) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369674949) (lf 1053947873035092032) (lf 15369674949) (lf 15369674949)) (node (lf 17114783927) (lf 855785093665898508) (lf 17114783927) (lf 17114783927)) (lf 954848892238331932))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 1053928081825988636) (lf 15772000427) (lf 15772000427)) (node (lf 1826967) (lf 9150612001129799385178) (lf 1826967) (lf 1826967)) (node (lf 3162395) (lf 7231844337501482516506) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 1117012563684425818) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1116987273641721900) (lf 12148170915) (lf 12148170915)) (node (lf 6778806309) (lf 5903633718300100444168) (lf 6778806309) (lf 6778806309)) (node (lf 3342667) (lf 999900284157935664) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 1144008871808172056) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 9372062981116543303732) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114718443) (lf 891787499989942280) (lf 17114718443) (lf 17114718443)) (lf 94567060045848)) (node (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1035933474257371200) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089087) (lf 7453160227091591118868) (lf 2089087) (lf 2089087)) (lf 1116978478823964700)))) (node (node (node (node (lf 286727) (lf 1053936880133685292) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 9150395794262824747036) (lf 11611185285) (lf 11611185285)) (node (lf 14832722061) (lf 1026940568519524424) (lf 14832722061) (lf 14832722061)) (node (lf 2105593) (lf 720657311219318804) (lf 2105593) (lf 2105593))) (node (node (lf 352267) (lf 1053947874981527616) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 8633886968994110799916) (lf 95119165653132) (lf 95119165653132)) (node (lf 999920078253867162) (lf 9372063007504822370404) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 7305703374689027883040) (lf 3162411) (lf 3162411))) (node (node (lf 117110136283283) (lf 1053967666190827620) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 864790089333997620) (lf 1499191) (lf 1499191)) (node (lf 108203214755541699262988326) (lf 7010483398720960593928) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490145) (lf 8191246189211708604484) (lf 3490145) (lf 3490145))) (node (node (lf 2080595991) (lf 1144014369366392856) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 8486457137089800208438) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023669) (lf 675616916899020812) (lf 2023669) (lf 2023669)) (lf 6442647563))) (node (node (node (lf 1597575) (lf 98962489376775) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 8412580074508629049372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107586627) (lf 1117021358502264904) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 891794097059708948) (lf 3211529) (lf 3211529))) (node (node (lf 139271) (lf 126452897726536) (lf 139271) (lf 139271)) (node (lf 16040468655) (lf 864785692898099244) (lf 16040468655) (lf 16040468655)) (node (lf 12913288357382577569822) (lf 1103489670912180246) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 8781650066171335786528) (lf 3359031) (lf 3359031))) (node (node (lf 10256632915856673923078) (lf 1144042957273284714) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653868811560468630) (lf 1144013269854912564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925227) (lf 7305658325498614562824) (lf 1925227) (lf 1925227)) (lf 3342703)) (node (node (lf 8191210140627843104918) (lf 136347495497752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 8523817079) (lf 6272631652368769122316) (lf 8523817079) (lf 8523817079)) (lf 774704900767711243))) (node (node (node (lf 4630683653) (lf 1144013269854748683) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 8486457122796149047324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916741) (lf 8634112170965712289876) (lf 14295916741) (lf 14295916741)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 1053958870097805396) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 8412670155297269645356) (lf 1450159) (lf 1450159)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 7305793449980110340134) (lf 3211591) (lf 3211591))) (node (node (lf 10671595675) (lf 1116978477548142616) (lf 10671595675) (lf 10671595675)) (node (lf 12752076954) (lf 1053941275965521972) (lf 12752076954) (lf 12752076954)) (node (lf 876589) (lf 882806691161735176) (lf 876589) (lf 876589)) (lf 3416479)) (node (node (lf 10805821596) (lf 128649974775832) (lf 10805821596) (lf 10805821596)) (node (lf 1026937276495052932) (lf 954868680561950784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2039929) (lf 101164465848332) (lf 2039929) (lf 2039929)) (lf 85771235885084))) (node (node (node (lf 581639) (lf 1116992771199516683) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 8634103132980131954716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907031) (lf 9150639022727563657306) (lf 14966907031) (lf 14966907031)) (node (lf 3293467) (lf 7453223280784909303834) (lf 3293467) (lf 3293467))) (node (node (lf 10403111059) (lf 125351037239303) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 6778560549) (lf 828744803935240200) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597))) (node (node (lf 1279038238836817932) (lf 954862082686615576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325167) (lf 864791190456238134) (lf 17114325167) (lf 17114325167)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383)) (lf 98965375057944)) (node (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 1477237857281687560) (lf 8486529200181396406336) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1720444884563509310) (lf 6125012668180596998164) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 819749693805658123)))) (node (node (node (node (lf 286739) (lf 819754097288069172) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 7822239228152575868956) (lf 15369281669) (lf 15369281669)) (node (lf 14832672909) (lf 1144034160575987784) (lf 14832672909) (lf 14832672909)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 819749695013699628) (lf 3288719399) (lf 3288719399)) (node (lf 14832853205) (lf 9372063010803357253738) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867))) (node (node (lf 117110136283269) (lf 1144039658738401380) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 8412580087702768582708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407143297191) (lf 8191075019440519381000) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 1071964470836527172) (lf 3457381) (lf 3457381))) (node (node (lf 6375596055) (lf 105559559241752) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 981884780768084022) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2023651) (lf 7010456379322219577356) (lf 2023651) (lf 2023651)) (lf 125351036649483))) (node (node (node (lf 1335443) (lf 1026919680147488820) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 9371810766343270563868) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 8634058127770183745620) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 1071938082557460500) (lf 3326217) (lf 3326217))) (node (node (lf 385035) (lf 128651921014856) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 17114587295) (lf 134703328591940) (lf 17114587295) (lf 17114587295)) (node (lf 3522871) (lf 765702103586127908) (lf 3522871) (lf 3522871))) (node (node (lf 12282224791) (lf 1144050654123114616) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 8486457135990288580660) (lf 16711622839) (lf 16711622839)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 53330676293663) (lf 1026937269984591896) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 9150639002936354357302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523800631) (lf 8781388846397831544844) (lf 8523800631) (lf 8523800631)) (lf 810733704162213916))) (node (node (node (lf 11074084997) (lf 100064618414134) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 981870487116922908) (lf 101166882275464) (lf 101166882275464)) (node (lf 14832803989) (lf 9371999948313946046548) (lf 14832803989) (lf 14832803989)) (node (lf 3227927) (lf 882787997316579350) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 1144030862041055243) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9371900847131911159852) (lf 12953460909) (lf 12953460909)) (node (lf 15369789603) (lf 828743704423596040) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 999890383721447462) (lf 3342663) (lf 3342663))) (node (node (lf 10671579283) (lf 864785690750451736) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211759) (lf 8634103146174271488052) (lf 35738356211759) (lf 35738356211759)) (node (lf 69826438324327) (lf 1071957875511640072) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 2617548835) (lf 1053967664244621336) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 25233924200) (lf 891789699013197836) (lf 25233924200) (lf 25233924200)) (lf 1035913685262712860))) (node (node (node (lf 1630343) (lf 105562444988480) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9150620974244193681436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 1053967664244621408) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 999900282681540634) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 126452897726560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9150638997438796218412) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155788370084) (lf 8191029983444245594120) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359067) (lf 107764488405060) (lf 3359067) (lf 3359067))) (node (node (lf 86322065875085) (lf 1035926877187244056) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 9150449851752004452406) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2105583) (lf 6124985642184786214924) (lf 2105583) (lf 2105583)) (lf 105562176487448)) (node (node (lf 55528894275619) (lf 8633850931400998748188) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 8634112159970596012096) (lf 58829979639883) (lf 58829979639883)) (node (lf 141304358756543) (lf 7453178241490100633620) (lf 141304358756543) (lf 141304358756543)) (lf 94562832187399)))) (node (node (node (node (lf 1106053) (lf 98965106786356) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 8486322014807327686684) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 136347495694408) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 101165002719252) (lf 3318163) (lf 3318163))) (node (node (lf 80999653353768227677749252) (lf 119855827861576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 14832803997) (lf 1103490769484300296) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7305766425083811184672) (lf 3244337) (lf 3244337))) (node (node (lf 954862087049461892) (lf 1053968765970890854) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 9371810779537410097204) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071983720075411622) (lf 6493992579054663139336) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457383) (lf 1071965570348154950) (lf 3457383) (lf 3457383))) (node (node (lf 12819112095) (lf 1116998268757737496) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 9371927874227233570870) (lf 5570601027) (lf 5570601027)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763)) (lf 126453166161944))) (node (node (node (lf 1089541) (lf 1035926877187244043) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 1026906483658915868) (lf 12416508069) (lf 12416508069)) (node (lf 14698569923) (lf 1035944469373648980) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 828750302432985110) (lf 3293453) (lf 3293453))) (node (node (lf 81605370723245044590002182) (lf 981901273039798283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 94564443029548) (lf 35737416622125) (lf 35737416622125)) (node (lf 193520556818464) (lf 5682227753418909384712) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 891802893152731172) (lf 3375425) (lf 3375425))) (node (node (lf 18143619768329) (lf 864776894657298456) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 981883681256456244) (lf 16711688377) (lf 16711688377)) (node (lf 131407411962027) (lf 7305676339897124077576) (lf 131407411962027) (lf 131407411962027)) (lf 3408249)) (node (node (lf 53328528777233) (lf 1144030862041055256) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940565910645915652) (lf 981890277923422272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040055) (lf 8191120057635816423436) (lf 2040055) (lf 2040055)) (lf 85770967253020))) (node (node (node (lf 13221601413) (lf 100064618610742) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 9150566931048665137180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728711) (lf 1053962166686449754) (lf 1728711) (lf 1728711)) (node (lf 3408153) (lf 1071939182069088278) (lf 3408153) (lf 3408153))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 9150566939844758159404) (lf 3557187619) (lf 3557187619)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 999900283755282474) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 94564442800152) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9150620987438333214772) (lf 12953575599) (lf 12953575599)) (node (lf 13503516619794991923246) (lf 882780300735184904) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 126452897726475)) (node (node (lf 11208532131) (lf 1117021358502264856) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8634058116775067467840) (lf 15503777987) (lf 15503777987)) (node (lf 2105589) (lf 5903633724897170210836) (lf 2105589) (lf 2105589)) (lf 1053928081825431563))) (node (node (node (lf 79791760533807327459983364) (lf 981890277923356683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702989) (lf 6715425585324827770924) (lf 3288702989) (lf 3288702989)) (node (lf 1558297154224275482) (lf 1117021358502264928) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 7010501426313609642016) (lf 3195173) (lf 3195173))) (node (node (lf 29139004497941) (lf 128652189450336) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347742228) (lf 819754093060210740) (lf 169328347742228) (lf 169328347742228)) (node (lf 61029942616135) (lf 6125012661583527231496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 111063023288394) (lf 3490139) (lf 3490139))) (node (node (lf 990879889489084556) (lf 864791188308672536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 175926223028256) (lf 100062001168438) (lf 175926223028256) (lf 175926223028256)) (node (lf 17181819056) (lf 7010429357724455305228) (lf 17181819056) (lf 17181819056)) (lf 9328721944)) (node (node (lf 10773348923200854310916) (lf 7084360458003596869660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246211) (lf 9371999937318829768768) (lf 15772246211) (lf 15772246211)) (node (lf 1153061708850118878) (lf 6272613642368306118676) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 94564442800135))))) (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 1810635) (lf 1053958868151468104) (lf 1810635) (lf 1810635)) (node (lf 17249067257) (lf 7305631310497920057364) (lf 17249067257) (lf 17249067257))) (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 96768634470564) (lf 810742497369554988) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610245001371) (lf 9371981942711529554020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7305658338692754096160) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 1035953267681312868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319124) (lf 8633895980591412068404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 909831585313407038) (lf 3375457) (lf 3375457))) (node (node (lf 2214846487) (lf 1035927976698888216) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 8043735279319965663286) (lf 141300197744825) (lf 141300197744825)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059)) (lf 119852807421963))) (node (node (node (lf 1138823) (lf 981883683873701940) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 7822284264148849655836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 1144039658134208584) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567))) (node (node (lf 11610988677) (lf 125353386082376) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 864785691287486508) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451407) (lf 1103490770289606676) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 891800694129475616) (lf 3473717) (lf 3473717))) (node (node (lf 30238650343447) (lf 1144040757645852683) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1035926877187407924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66527500755017) (lf 6494001586253917896712) (lf 66527500755017) (lf 66527500755017)) (lf 3342701)) (node (node (lf 12819095703) (lf 125351037042712) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253)) (lf 136348770959384))) (node (node (node (lf 1409392645) (lf 1116991671687872523) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8043735265026314502172) (lf 11879620745) (lf 11879620745)) (node (lf 186922681647124) (lf 8634103163766457532500) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 1026937269984591883) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 1144008871808401452) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305766428382346068006) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 1026906483658555416) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12013887643) (lf 9371927873127721943092) (lf 12013887643) (lf 12013887643)) (node (lf 130857655943338) (lf 7305703361494888349704) (lf 130857655943338) (lf 130857655943338)) (lf 3539321)) (node (node (lf 53330676293649) (lf 1144034160575987736) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295801989) (lf 1116998268757803072) (lf 14295801989) (lf 14295801989)) (node (lf 2023655) (lf 891813890684928012) (lf 2023655) (lf 2023655)) (lf 981870486713761799))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 1116978477548699676) (lf 11745452195) (lf 11745452195)) (node (lf 2023623) (lf 9371972930014716657754) (lf 2023623) (lf 2023623)) (node (lf 3195163) (lf 7305631313796454940698) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 1144034161180262490) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1144008871808598060) (lf 12148170899) (lf 12148170899)) (node (lf 7047258181) (lf 6124994647185017716744) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 882802290967740464) (lf 3359055) (lf 3359055))) (node (node (lf 10477894764999764770828) (lf 819754091852234776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819292335) (lf 864791188845625398) (lf 12819292335) (lf 12819292335)) (node (lf 16040943791) (lf 8781541966586139164680) (lf 16040943791) (lf 16040943791)) (lf 94560952975371)) (node (node (lf 12013854883) (lf 7084324429206577840156) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 1053947873035288640) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438225983) (lf 8191029990041315360788) (lf 69826438225983) (lf 69826438225983)) (lf 1144000075715018763)))) (node (node (node (node (lf 155659) (lf 1116987273641295883) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 9371756723147742019612) (lf 15369347237) (lf 15369347237)) (node (lf 1810629) (lf 1035947767908483144) (lf 1810629) (lf 1810629)) (node (lf 17249018049) (lf 7305658332095684329492) (lf 17249018049) (lf 17249018049))) (node (node (lf 614411) (lf 1053947873035026443) (lf 614411) (lf 614411)) (node (lf 96768634421388) (lf 9150395803058917769260) (lf 96768634421388) (lf 96768634421388)) (node (lf 999920078253801626) (lf 9150639029324633423974) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 792721502327144480) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626117) (lf 1117018060974129252) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 7822284277342989189172) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143526599) (lf 7231844327605877866504) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 891820485338775620) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 105557948629016) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 8634031089679745056822) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267)) (lf 9328918552))) (node (node (node (lf 1204363) (lf 98965106982964) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745107) (lf 1144042956669141064) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 8781541973183208931348) (lf 3227913) (lf 3227913))) (node (node (lf 253969) (lf 126450682888203) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 17114587355) (lf 1103490770423824406) (lf 17114587355) (lf 17114587355)) (node (lf 3408183) (lf 1071944679627227168) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856606773254) (lf 1144042956669141003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 8043735278220454035508) (lf 12416639157) (lf 12416639157)) (node (lf 7449960523) (lf 7453232278088559411208) (lf 7449960523) (lf 7449960523)) (lf 3482023)) (node (node (lf 1318945) (lf 139646433034264) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8634112154473037873206) (lf 15235342531) (lf 15235342531)) (node (lf 8121147495) (lf 7010501415318493364236) (lf 8121147495) (lf 8121147495)) (lf 774704907143184412))) (node (node (node (lf 4630814725) (lf 864791193073483830) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275492) (lf 8634031075386093895708) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916693) (lf 9150621005030519259220) (lf 14295916693) (lf 14295916693)) (node (lf 3227925) (lf 101165136936982) (lf 3227925) (lf 3227925))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8486457131592242069548) (lf 12953460911) (lf 12953460911)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 882796793409601574) (lf 3227975) (lf 3227975))) (node (node (lf 10537361555) (lf 1144000075715018776) (lf 10537361555) (lf 10537361555)) (node (lf 11946770586) (lf 1116991671688233012) (lf 11946770586) (lf 11946770586)) (node (lf 827437) (lf 891813890416492552) (lf 827437) (lf 827437)) (lf 3359103)) (node (node (lf 105563922088092) (lf 136347495694360) (lf 105563922088092) (lf 105563922088092)) (node (lf 1630279) (lf 8412670166292385923136) (lf 1630279) (lf 1630279)) (node (lf 206716307161192) (lf 1071957875780075532) (lf 206716307161192) (lf 206716307161192)) (lf 1026906486007955484))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 1108007568218308758) (lf 9371999951612480929882) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326235) (lf 7453250302382673575962) (lf 3326235) (lf 3326235))) (node (node (lf 12013723795) (lf 125353386082400) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 9371972904725949218860) (lf 1466531) (lf 1466531)) (node (lf 13134550210374361710628) (lf 7231799291609604079624) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 909831590682116158) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305586188) (lf 981883680853491736) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325151) (lf 8412580088802280210486) (lf 17114325151) (lf 17114325151)) (node (lf 140203773485287) (lf 5682263784414951669772) (lf 140203773485287) (lf 140203773485287)) (lf 100064618266648)) (node (node (lf 8338730055520019054755) (lf 774704904257503260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857281671176) (lf 8634103152771341254720) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1720444884026638398) (lf 6272586620770541846548) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 819749699509993516)))) (node (node (node (node (lf 548883) (lf 864790093561856052) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 8043600157037493141532) (lf 99517413499013) (lf 99517413499013)) (node (lf 120959836651660) (lf 125351037239368) (lf 120959836651660) (lf 120959836651660)) (node (lf 3195139) (lf 765693307493105684) (lf 3195139) (lf 3195139))) (node (node (lf 1663115) (lf 1144019866924613643) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 1810651) (lf 1103463281693196296) (lf 1810651) (lf 1810651)) (node (lf 3457325) (lf 909828290536620064) (lf 3457325) (lf 3457325))) (node (node (lf 810733704834072708) (lf 1144039658134208523) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512780695877238806) (lf 8486367063997741006900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135805189808295) (lf 720650714149552136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 909835983359918150) (lf 3506533) (lf 3506533))) (node (node (lf 6375858207) (lf 1026926274868150296) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635)) (lf 125353654517784))) (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 954848888547246108) (lf 127005875298467) (lf 127005875298467)) (node (lf 1794259) (lf 9150566961834990714964) (lf 1794259) (lf 1794259)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 385031) (lf 136348502523976) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 9371810775139363586092) (lf 16040452263) (lf 16040452263)) (node (lf 139652943790238) (lf 134703462809670) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244351) (lf 792723701350400036) (lf 3244351) (lf 3244351))) (node (node (lf 819742003734659206) (lf 774704900767711256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 8634031088580233429044) (lf 12953526453) (lf 12953526453)) (node (lf 58830516477995) (lf 6494019600652427411464) (lf 58830516477995) (lf 58830516477995)) (lf 3506547)) (node (node (lf 35736342732825) (lf 1035944469373550616) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9371999931821271629878) (lf 1613893) (lf 1613893)) (node (lf 7986798647) (lf 7305658327697637818380) (lf 7986798647) (lf 7986798647)) (lf 819740897712504843))) (node (node (node (lf 13221568645) (lf 100064886849590) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 8412697168098940895260) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295802005) (lf 9372062998708729348180) (lf 14295802005) (lf 14295802005)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 10035244966473436856328) (lf 119853210615819) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1581233) (lf 981879283209945132) (lf 1581233) (lf 1581233)) (node (lf 15772475619) (lf 7010429355525432049672) (lf 15772475619) (lf 15772475619)) (node (lf 3424585) (lf 8781650069469870669862) (lf 3424585) (lf 3424585))) (node (node (lf 14698143899) (lf 94562832187416) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956087) (lf 9150611980239078457396) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438324271) (lf 7305766411889671651336) (lf 69826438324271) (lf 69826438324271)) (lf 3506559)) (node (node (lf 2885984291) (lf 1117018059967332376) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 9371900858127027437632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712130745) (lf 8781541968785162420236) (lf 16712130745) (lf 16712130745)) (lf 1035913683047514123))) (node (node (node (lf 1122313) (lf 954868683179196480) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 9150638988642703196188) (lf 3020251149) (lf 3020251149)) (node (lf 52232909840411) (lf 1117018059967332448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 126450683084811) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 9371999926323713490988) (lf 169328347856932) (lf 169328347856932)) (node (lf 1099004218327990436) (lf 675614717875765256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 108864000032838) (lf 3391835) (lf 3391835))) (node (node (lf 121506840682645) (lf 1053941275965161496) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 17248936113) (lf 6272559594774731063308) (lf 17248936113) (lf 17248936113)) (lf 105557411430411)) (node (node (lf 29140078338053) (lf 9150359765465805717532) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175256455500754599946) (lf 9150620994035402981440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140204310388959) (lf 693635713455046676) (lf 140204310388959) (lf 140204310388959)) (lf 94567328710700)))) (node (node (node (node (lf 1138821) (lf 98965375221812) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8633895967397272535068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 139646433230920) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 7305766418486741418004) (lf 3326211) (lf 3326211))) (node (node (lf 9887580933094851559428) (lf 6443040775) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 8486322023603420708908) (lf 7449468971) (lf 7449468971)) (node (lf 1810589) (lf 1103463281961631756) (lf 1810589) (lf 1810589)) (node (lf 3309873) (lf 8191210140623480274976) (lf 3309873) (lf 3309873))) (node (node (lf 7822230220957683957892) (lf 1117019160485757030) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 954862082686779444) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108012517094375590) (lf 7305649318299359805448) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3228009) (lf 1071978764487688286) (lf 3228009) (lf 3228009))) (node (node (lf 14966595743) (lf 1144019866924613656) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1026920777310273590) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691)) (lf 128651921014808))) (node (node (node (lf 872488965) (lf 1035926879670681652) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 1035913683047874588) (lf 11208532105) (lf 11208532105)) (node (lf 14698569875) (lf 1053958868151566420) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 7305631311597431685142) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 116557293027412) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 1026915279751938092) (lf 35737416605713) (lf 35737416605713)) (node (lf 193520556818464) (lf 5903588682303826657288) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))) (node (node (lf 18143619751945) (lf 85766739034136) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780468) (lf 8412697181293080428596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 131407411765419) (lf 7453250292487068925960) (lf 131407411765419) (lf 131407411765419)) (lf 3424633)) (node (node (lf 53330676293661) (lf 119853210615832) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 105559559307328) (lf 14295802051) (lf 14295802051)) (node (lf 16712130743) (lf 765688909446594572) (lf 16712130743) (lf 16712130743)) (lf 85771235688476))) (node (node (node (lf 11074183301) (lf 100062001020939) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 9371927859933582409756) (lf 11745468587) (lf 11745468587)) (node (lf 1728663) (lf 1117012562409160794) (lf 1728663) (lf 1728663)) (node (lf 3424537) (lf 6051252716781923729434) (lf 3424537) (lf 3424537))) (node (node (lf 5570207763) (lf 1053962166686400523) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 9371927868729675431980) (lf 3557187603) (lf 3557187603)) (node (lf 15772442787) (lf 8191020976244990836744) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 101166479114282) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 1026915279751708696) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 9371981916323250487348) (lf 12953575583) (lf 12953575583)) (node (lf 13503584176538449985582) (lf 8781532959386884407304) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 85770966892568)) (node (node (lf 11476967587) (lf 1144042956669141016) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 9150566950839874437184) (lf 126457193447558) (lf 126457193447558)) (node (lf 2105565) (lf 6272568606372032331796) (lf 2105565) (lf 2105565)) (lf 1053928084040663068))) (node (node (node (lf 9740205138888510980100) (lf 105559559241739) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 7084360466799689891884) (lf 3020201997) (lf 3020201997)) (node (lf 1558297154224209946) (lf 1144042956669141088) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 7305649331493499338784) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 136348502524000) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 7822239241346715402292) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029942616103) (lf 6272586614173472079880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 130854232637544) (lf 3539291) (lf 3539291))) (node (node (lf 990878240020267148) (lf 100060390408216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047604256) (lf 1026920777310076982) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947)) (lf 116557292929048)) (node (node (lf 10773348927598900822020) (lf 810733699665920028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772377291) (lf 9372062987713613070400) (lf 15772377291) (lf 15772377291)) (node (lf 1153061708850118846) (lf 6493974571253223391252) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 94564442800139))))) (node (node (node (node (node (lf 286725) (lf 1053936877918584839) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8486313007608072929308) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663117) (lf 1117009263874179144) (lf 1663117) (lf 1663117)) (node (lf 2105599) (lf 7453205263087864905748) (lf 2105599) (lf 2105599))) (node (node (lf 106507) (lf 1035933474257109003) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8412526040109193527340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410684874907) (lf 9150639028225121796196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 747685506053357600) (lf 3309863) (lf 3309863))) (node (node (lf 99516339626131) (lf 1035953265466703883) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 9150404814656219037748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 108203214782563847118798918) (lf 6493974564656153624584) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 8781650082664010203198) (lf 3408225) (lf 3408225))) (node (node (lf 4228128799) (lf 1053942375476805656) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 954863183003811894) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987)) (lf 119856096296984))) (node (node (node (lf 1204359) (lf 981883680853491723) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8043645193033766928412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 1053968763756265544) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7453376399873705295892) (lf 3383707) (lf 3383707))) (node (node (lf 11611119757) (lf 125351037042699) (lf 11611119757) (lf 11611119757)) (node (lf 11879702695) (lf 7822284272944942678060) (lf 11879702695) (lf 11879702695)) (node (lf 69825364451359) (lf 1103492969312894996) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 909815092638990368) (lf 3506485) (lf 3506485))) (node (node (lf 84022336846697872777953286) (lf 1117021358502264843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1053941275965325364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66527500738633) (lf 828753600028393480) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 14966579351) (lf 126450682888216) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8634103147273783115830) (lf 15235326147) (lf 15235326147)) (node (lf 2007221) (lf 8191075021639542636556) (lf 2007221) (lf 2007221)) (lf 139647037456408))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 954848889352650780) (lf 12416491657) (lf 12416491657)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 747680008495218710) (lf 3293455) (lf 3293455))) (node (node (lf 95668115947654) (lf 1035944471588290644) (lf 95668115947654) (lf 95668115947654)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 6778806339) (lf 7305541231908302716936) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 8191210143922015158310) (lf 3195205) (lf 3195205))) (node (node (lf 85232590831888008332066826) (lf 1035913683047514136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752142506) (lf 1026919677798645812) (lf 12752142506) (lf 12752142506)) (node (lf 129207784521898) (lf 7453277314084833198088) (lf 129207784521898) (lf 129207784521898)) (lf 3187075)) (node (node (lf 106113677910173) (lf 125351037239320) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 1144019866924679232) (lf 15369543813) (lf 15369543813)) (node (lf 16577781943) (lf 909828289194442764) (lf 16577781943) (lf 16577781943)) (lf 981870486713761803))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 1144000075715575836) (lf 15772016811) (lf 15772016811)) (node (lf 1630359) (lf 9150621008329054142554) (lf 1630359) (lf 1630359)) (node (lf 3244315) (lf 7453205266386399789082) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 1144034160575987723) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 8486529189186280128556) (lf 1499315) (lf 1499315)) (node (lf 7047258149) (lf 6272568599774962565128) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 891809490222497840) (lf 3375445) (lf 3375445))) (node (node (lf 1279039888305635348) (lf 864790088797028376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819292319) (lf 7822284278442500816950) (lf 12819292319) (lf 12819292319)) (node (lf 17114718439) (lf 8191264170624869285896) (lf 17114718439) (lf 17114718439)) (lf 94567328481304)) (node (node (lf 15235080355) (lf 774704902646890524) (lf 15235080355) (lf 15235080355)) (node (lf 1477237857281687620) (lf 1116998268757999680) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1720444884563640414) (lf 675621314945531924) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 810742494416699403)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 7084369465202851627036) (lf 12148056197) (lf 12148056197)) (node (lf 1613965) (lf 1053962166686400584) (lf 1613965) (lf 1613965)) (node (lf 2105537) (lf 8191102047635353419796) (lf 2105537) (lf 2105537))) (node (node (lf 1155211) (lf 1053947875249963072) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 990912328639266970) (lf 9371999958209550696550) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 855785095008075808) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670533) (lf 1117018059967332363) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437260579116744491030) (lf 8043645206227906461748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 127008828350631) (lf 7305631303900850290696) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 8781541999571487998020) (lf 3539297) (lf 3539297))) (node (node (lf 6375596059) (lf 954868679756480536) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119008) (lf 9150539923744552026166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007251) (lf 6272586616372495335436) (lf 2007251) (lf 2007251)) (lf 125351036649479))) (node (node (node (lf 1335435) (lf 98962489376779) (lf 1335435) (lf 1335435)) (node (lf 12282290339) (lf 8633941003393546321948) (lf 12282290339) (lf 12282290339)) (node (lf 14698586323) (lf 1144050653250650184) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 909808495569223700) (lf 3260681) (lf 3260681))) (node (node (lf 385041) (lf 126453166161992) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 8486367059599694495788) (lf 12819226795) (lf 12819226795)) (node (lf 14967070879) (lf 16443179112) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 747687705076613156) (lf 3424567) (lf 3424567))) (node (node (lf 10671546515) (lf 1144050653854679160) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 954862083492184116) (lf 12953526455) (lf 12953526455)) (node (lf 7181459531) (lf 8191102041038283653128) (lf 7181459531) (lf 7181459531)) (lf 3359091)) (node (node (lf 35736342749213) (lf 981901273039798296) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 8121147447) (lf 7453223273088327909388) (lf 8121147447) (lf 8121147447)) (lf 810733703893778460))) (node (node (node (lf 9463472261) (lf 864791188308672523) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 9150539909450900865052) (lf 96768164659336) (lf 96768164659336)) (node (lf 117112149942421) (lf 9371981933915436531796) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 855766399552307222) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 8634031084182186917932) (lf 12953460909) (lf 12953460909)) (node (lf 15772459235) (lf 5903624711100845686792) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 8191246172719034187814) (lf 3260743) (lf 3260743))) (node (node (lf 120407060603027) (lf 810742494416699416) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465551409306) (lf 1144013269855109172) (lf 104465551409306) (lf 104465551409306)) (node (lf 200118230614060) (lf 909828288926007304) (lf 200118230614060) (lf 200118230614060)) (lf 3383707)) (node (node (lf 12886220958) (lf 139646433230872) (lf 12886220958) (lf 12886220958)) (node (lf 56630151028807) (lf 8486457142587358347328) (lf 56630151028807) (lf 56630151028807)) (node (lf 206716307161192) (lf 7305793435686459179020) (lf 206716307161192) (lf 206716307161192)) (lf 1026906483658555403))) (node (node (node (lf 1237127) (lf 1144014369366392843) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9371972895929856196636) (lf 26941055131685) (lf 26941055131685)) (node (lf 2040021) (lf 9372063002007264231514) (lf 2040021) (lf 2040021)) (node (lf 3375389) (lf 891813891624452122) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 125351037239307) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 9150620983040286703660) (lf 1466515) (lf 1466515)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 104465953521726) (lf 3490133) (lf 3490133))) (node (node (lf 88521223397525) (lf 98962489376792) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833775) (lf 8486367065097252634678) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407411994799) (lf 5903624713299868942348) (lf 131407411994799) (lf 131407411994799)) (lf 100059182202891)) (node (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9150611986836148224064) (lf 1663051) (lf 1663051)) (node (lf 141304358887647) (lf 7010456383720266088468) (lf 141304358887647) (lf 141304358887647)) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 864790088797028363) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 819740900531290140) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 126450683084872) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619))) (node (node (lf 1155085) (lf 116557292929096) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8043600165833586163756) (lf 7449485359) (lf 7449485359)) (node (lf 14832853149) (lf 1103464381204840456) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 999900283084193824) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 1144039659006836836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503480342) (lf 8633941016587685855284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108016365720846534) (lf 6125057697579801018376) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359079) (lf 999907975907491910) (lf 3359079) (lf 3359079))) (node (node (lf 10805829787) (lf 1035933474257109016) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8634058111277509328950) (lf 4765294659) (lf 4765294659)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603)) (lf 126452897726488))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 981870486714122268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 9371927890719907987540) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 136348770959432) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 954857684640268332) (lf 16040583343) (lf 16040583343)) (node (lf 23623114846) (lf 5460866824533992112136) (lf 23623114846) (lf 23623114846)) (node (lf 3326271) (lf 7231979450987862016036) (lf 3326271) (lf 3326271))) (node (node (lf 18143619768341) (lf 810733698323546136) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184565) (lf 9150539922645040398388) (lf 136902151184565) (lf 136902151184565)) (node (lf 13355938164155175485482) (lf 828755799051681800) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619)) (node (node (lf 53328528777241) (lf 1053958868151468056) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 9372062982216054931510) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114800375) (lf 828755799320117260) (lf 17114800375) (lf 17114800375)) (lf 819740903416971292))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 8486484144393913319452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9003002017000365523092) (lf 1026940568519573594) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 891795196571336726) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 119856096346202) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 792726999885283370) (lf 3457353) (lf 3457353))) (node (node (lf 14698111123) (lf 954857684640038936) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719070564040734) (lf 9371972909123995729972) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69826438291535) (lf 7305793433487435923464) (lf 69826438291535) (lf 69826438291535)) (lf 3539327)) (node (node (lf 2886000675) (lf 1144039658134208536) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 981890278326222912) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17249018041) (lf 909804097522712588) (lf 17249018041) (lf 17249018041)) (lf 1035913685531148316))) (node (node (node (lf 40133852274697) (lf 954868679756480523) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 9371999917527620468764) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033349713947) (lf 1144039658134208608) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 6125057710773940551712) (lf 3522845) (lf 3522845))) (node (node (lf 29139004465171) (lf 126453166162016) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856916) (lf 9372062976718496792620) (lf 169328347856916) (lf 169328347856916)) (node (lf 134155788124324) (lf 5903651732698609958920) (lf 134155788124324) (lf 134155788124324)) (node (lf 3440987) (lf 1071965575314260038) (lf 3440987) (lf 3440987))) (node (node (lf 720662262378037388) (lf 1116991671687872536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 954863182198407222) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958065) (lf 6493920523659648335884) (lf 1958065) (lf 1958065)) (lf 105562444922904)) (node (node (lf 55528894341157) (lf 9371720694350722990108) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 9371981922920320254016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140204310388927) (lf 6051252713483388846100) (lf 140204310388927) (lf 140204310388927)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 954862086109429812) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1035953265466703944) (lf 7449731143) (lf 7449731143)) (node (lf 3416479) (lf 855765300040679444) (lf 3416479) (lf 3416479))) (node (node (lf 9887652990688889487364) (lf 9060483144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 8633895976193365557292) (lf 4228243495) (lf 4228243495)) (node (lf 1826911) (lf 1103490769752735756) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 855771897110446112) (lf 3375413) (lf 3375413))) (node (node (lf 954862087519248516) (lf 1117019159478976523) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 981883680853655604) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108016365720617126) (lf 7453223270889304653832) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 10671579287) (lf 116553870278680) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 1053942375477149750) (lf 5570617411) (lf 5570617411)) (node (lf 1108019663920054450) (lf 7010483400919983849484) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 128649974185995))) (node (node (node (lf 1409359877) (lf 1053941277911760948) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 1053928081825792028) (lf 12416589991) (lf 12416589991)) (node (lf 1744981) (lf 1117009263874277460) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 8191075027137100775446) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 116554675683339) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1035922479140896812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 23623114784) (lf 6051162634893771505672) (lf 23623114784) (lf 23623114784)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961))) (node (node (lf 1261025489527685140) (lf 954848888546885656) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819259563) (lf 8486484157588052852788) (lf 12819259563) (lf 12819259563)) (node (lf 129207851638955) (lf 8191120055436793167880) (lf 129207851638955) (lf 129207851638955)) (lf 3449251)) (node (node (lf 35736342700049) (lf 1026940568519524376) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543875) (lf 1026926274868215872) (lf 15369543875) (lf 15369543875)) (node (lf 17114783975) (lf 7305703363693911605260) (lf 17114783975) (lf 17114783975)) (lf 954848891969896476))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 1026906483659112476) (lf 11611234467) (lf 11611234467)) (node (lf 1827015) (lf 1144034160576036954) (lf 1827015) (lf 1827015)) (node (lf 3490073) (lf 6272613645666841002010) (lf 3490073) (lf 3490073))) (node (node (lf 1812127763) (lf 1117012563415990362) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1026915279752134700) (lf 12282405043) (lf 12282405043)) (node (lf 8634112179769926238370) (lf 666607518621007880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260747) (lf 891813893100847152) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 1053936877918584856) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 9150639001836842729524) (lf 17114341567) (lf 17114341567)) (node (lf 13503584176538181550126) (lf 7453376393276635529224) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85763786211339)) (node (node (lf 12013838499) (lf 1144050653250650136) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 9371927879724791709760) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007261) (lf 828744804740546580) (lf 2007261) (lf 2007261)) (lf 1116978478555529244))) (node (node (node (lf 9740205143286557491204) (lf 1026926277217255488) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068262641749675245580) (lf 810742495758942252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1558295504352788506) (lf 1144050653250650208) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 7453223284083444187168) (lf 3162407) (lf 3162407))) (node (node (lf 46732801155093) (lf 136347495694347) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 8043600170231632674868) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731273252903) (lf 6493947543058389352456) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211615) (lf 882809987549134910) (lf 3211615) (lf 3211615))) (node (node (lf 990879889489035404) (lf 954863182198259736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 175926222913568) (lf 1035927976699035702) (lf 175926222913568) (lf 175926222913568)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931)) (lf 116553869885451)) (node (node (lf 11611185315) (lf 7822230220953321111580) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 116554675683400) (lf 129207314768067) (lf 129207314768067)) (node (lf 1153061708849987774) (lf 828750302298767380) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 1026915282100977708))))))
set_option maxRecDepth 524288 in
private def p29530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae42a747038d721caa380c6b90e3d1b9635c87028d8f1c0439446158e92185233dc7490d8d19263a4867a8b131cd42c4461d8e5e16222a7c7250a9d108e372842281ab192406a40198c3a006230cc6190031185630a80188c23184400c4fad80d23eb27e3c0df00ce3f1a7aac0931ea93d4e0498f529e9b16847a642ff80ba0bfa279c5a309e50c1e2d38306846f01c411b426b812609aa1eec07307b904d603781348153023c05444f78b4613da27ac5a309e9115e2d28456860b169c18243098b4e0c22181c5a7060517662d085d89e4b024479241598122056279cc5a71e713c7e0388f1ea0970adc0634fbb80de3eea824c4db00711a56352872d0d291a8606886a0a08f411c0af815d1b01411e6d281611c0d0b0e14a80d305851a66076834e8d1b1a64346500d831a01a4186900c85870ddc1615045833a072a821c5930a8d1ad632986b4a08312d481fc435091d18063038600a07b17741c646e38d721b8a331c7470cc540ee0cc80c6a07301540414645856215c2113c069044d02ee32280ba9f973f2c04f503781163f3a81ac6c90c5140ce16580c6a06319943654fcd9f9a02ea7d6c2991f5940be36586db8e921b6a816c093054a031a31fc065017618fc3a3862900fa001c7d7502b80e20a9c0635027831a02248135029861a1a1a813c0df061a3f3a812c03d013d1a3e316868e8c2f034420b861686af17941ab5023817618fc3a3862900f9408622a8470a03f019409d81288c2f0f8c0328616a03b18fc05d501b84da0b027d7cfaf044d1cc63a587310b1140660329018810301940405019808201e280bc13b019e0a4c3434fd980ca3eaa03dc06500860f9403d4fb986ee0b12343c0651fb21c0434382250026001c7dc4fd980ca18c432b8fd89f9b3f3411550158ca6199a320c0190176190430a46938e021a4a809c1dd05111b4e35c86d29f973f2c05d4fc181763f040a25011a0160dfa807c62d0c71403606f812684af022c12b463b8d261c0431d500b8e7a1afa804d00712ea2cd407e8a08a00f401c07d80ff1499401e4db810112913e9e2138fa68c47188c3774f4f9e9e12e2802c5ab0b9d400e3a886f58e961bd239ec73f0e79191e32380ba8dd31d2c3745001826e0bda7ffc2b10af53ff67cd82f49ff70b541c84ff98d521b147fbc7451e453fd616a838c9fe71aa436287450ba13fc62a68bec8e9b1d3c3a68f9c9fdf01bc0d2831b02691a2e3a3868a8d071cdc341462d8e6e18b2350c0690d413f3e03380bb1f9e04b27f6c2f51fd73e6c2e74fe98d1a1a64160405180a2020a350c03f00f1187e30f81ef0d420bd27f3c0d31fb518de3a486369fbf022c03481d71fbe096434087490d193f367e686829fcb01a47ef4fe3817602747e5c63f0e8e18d2366c0cd04ee0b0233fc08f009e02a230dc9f1140e07dc53446138cfe1a1c309861b0c521b447e546438c8602ea30bc0bb0c7e190c30986170c521b347e5cfcb00f93f8639b86cc9fbf075c1134fdd873a0f627edc0bb0c7e184c34b82c09fb301e400281269faf026c15f8fd58c6e1a663a486989fa702540634fd19f9e02ea329c7370ca53f3e3298fcd8e6e190a34ec61b0d393f2e00483d28c9f1d1c3274fbf80ce3efa7e4c0670082033c09d8fab80f202ec7d586288e4f0dd416246698e4e19a27dacfb50cfd3f1e0c581269f8b0acc1934fc38e8e19fa332c7490cc91b263a386c89f831994320c7490c813efe06f8fbd8176190c30b865302513eee07181348cab195439386849f73049c03c8fb78c9e3ed63a386288c971d243254fb385aa0e4a200c09508013ec630d86869f5f1a1c05d861b0c8d3eb60eb82249f571d1c31f4fa988aa046a7a1cf290b993cb61088f428d6716ac79646258c0e159c2fe41e78c4a1aca0f2c1e503ce167a7d3c4451f4b1bbc2e886238c461d0a7d1c5ab1f3a189e313874c9f4306dc25c4f9f8b5a14942e64f9d8b5617aa7cdc73b1f331d2c3504f978e7617427c9c5a71f25188639e86210d7e0de2313c6270e7217427cac2b906f13e4e16f83049f2303d417b4f8f8b42182c2ec4f8d8b0e0bda7c5c5ab0ba13e260ef80389f0f06f425c4f858dd611127c1cf6f0d823e06311870b09713dfe25c870b0c463df6360837a9ef7109c23d4f798b6617aa7bbc1c306f53dd635d86ab8e9e1aaa7b9c4b71ee31ba43a587069edf06f41bd46a38d460dec31086be9edb1d343a7869e9ed70b6417b4f69892a1782399c7330b113d9e33986eb8e7e1baa379c6f30e9e19ba7b2c5b70bf9197e311865e9ec71d3c3794f618de61d3c39c4f5f8c421abc1894f5d86920d2c176826a9eb719cc7acc73f0d450b3616680c69eaf00cc01a84de9eab07ac158826a9ea70ab41354f51896e3d3e39e873f0e1113c62d184f09e9b18142ec4f4b8b660d541884f4986920d3404981dd055e09aa7a3c35f06910bfe17f80e702293d1604a83a908013d0e2d3833506053d06160867f0e8e1a5a79fc0730b8a0f7279ec6cf1e771c9c32a4f3985c20c0a0efc1df03c2167a25dc4a109753cde2d3821109ed3cd603983a107b93cce0ce84b49e6301b41ee408380da020a797c49d0bc11c463a587109e5b173c795c5e91e531ce4793c74f0e993c9607881589e4716bc2e84f21886210cc01c4f078ba23c062c082f49d8f3c1c78085051d8d3c7e0f182ad046d) (ReplayFast.packedGroup 6 0x2494443860d21da16ec3cc80ff10760cdc2ec492591ea42e44928089011a128487786f50e0e12e40e18798a1cf0abc1b94ca7892e200c48f8ca18b4222b248cc3a907b9241e053828c915b182c2f04803a1722494401873b1f15200e37a90b9124a02240468803092a43c447a48039232241c2a688030dea439c0468087221a236c87e88ad1192446c2f085a7194e328441d80a702021f5288dc6710c1e23d444390a9223522b648c89070dea1534401910d11b643f4338808d010e16942f0860f11ea221c45690a90a4e1f540538dd6a21b42e44928089011a43bc47a50e385c20d32869c6e90885246648c88f4a19b10bc22b50bf814e434a48cd10d076a42fc401854b20ea246285fc08d21c61cec37a808921ce4334464909f11b619c485f911ba2321f52886c08d21c61cec37a808921ce4334464909f11b61ce479386e90ce2168c85c89250886109424a910d1232152c40185e122321f54854860f110d446624a80a702a205f2886c4950b56133c1fe8489221a150288bc5510bcd433685c89250112023486690ef11b6124c88ac3c308ad444e2e4846ca2231724192510f8c1e0b542bd510d8aa2127c2f3510b85b20d541895109878613d2873d0e711e9441e131834ca20b127c24550fd8a9243f2881c4cf0a8143f61fe8918a1ef0d441a450e7a1ee232407a90df01ea43dc46490fd21da236c25b849f21c61cec33890e6a20312541fe8488a1cf022404390e6a1ff134427850fda1da10d446d50f7a172249487b842f219a236c87dc6f5094243e638384b6a1ef03d4044808721ee1f540b586730e7a438a87bd0b9124a16ac24d85d10e861c2c25b849f0942432c46d50f589a600e2879c4a1214a11f2878c8db21df128423e50cd81120234212842f219943b6044808d21d7427c874c4271f0b3e1437b50e782d61f54872c4972195438e85c8f8b12493ece3078fb2a1c3183c2f050df8e0e1c24374873d088a15fc2e850dd838612fa85cc6072171435e86b82f6a1b7043c22b50d989a6134401c50d78b02174286ac44501ea434e0bf81ad097d43462178488a17342e447a50cf8592031a866c47f11b5432e0a8848aa19315ac06350c7a0160dea862c111060d430e39e8f22a18304040b550b9a172430424e87d4a183430c44390a90cea1b043378f63037a43041a8837aa18342e42e08089011a17fc24f90c0a18742e42e08089011a0d7c2ff849f217e19bc7b190c188fa125446d50bf8112021c0b490bd836e1e6285cd0b9120e42ee2d185e0a17315242a689191006158c13185e10b1a150a85bc563216b098c2a150b3899e13ca858c263068d42be15890ad83ba09aa855c2cf071942a60448087214f06f40b450a5a1421bda851c0fd0f31428639e85d0a13f109c23f509d80d21b447f08fb10c86003c113509b811a106c36c5099811e031a84bc495091d42561ce83e321270f4c81ad03500f942460ce80c69e7b019c3968f3d0259423e02180d107ca01f2846c4d50a8136968468d1101923692846c0cf01963322241c4831e49422e22e8488a113167c0ef803909a20872093c191061a049a843c19b039d412626e9048a10b1434288859ea107137c2cf50818b4e178283fc49b0bc1417e0c7905e87570eb41d5859e9f83022c14d8fc09f6b3ed4113500d861a403432a8224a0fb046c24d817aa0f70b7c181507980de06940635077834e04d22bac5750bc141d626784f0a0e7158c2a2503b80de40ea838c5790bc141be2398148a0db18242fe506b81be0512834c4990bc1419e1b982e7069941961ae80c6a0c70aa40d480c6a0c306a4825505f883a1cfa82ec1a500de412a82dc29309fa156a82cc4cf0a8d19363268638a0af0bd47cc86bd06f141560948f3b0c31414e31486a0870b0e142f04f41852613f47a08226a0a300cc10e504f820e080401c504d8a8e133c26e821ca04f077c10e50258b4e168419e501f8c3a1a7a80ec5c10bf5405e2fc82b706e53fa601980ed060a08727eec0df03063f7431a4fdf8c5a01e27eec66302891a3e34780789faf1b0c1bd4fcd874e0e942cf4fcb80f23edc7e34fc9856e17c41b94faf8d561a7a12cc29104de07547f482588e9f1c2c25b432982763f1a190c3210b2e0ca23a5c18f1f7d1d260438fd68e8f021c7e5473f80d23eba39bc0691f99185e04686168c2701ac3094735830a3f22399c2951f711cbe14f90268e5b10647ee472b80e6031a394c185203d1c960c290168e47021c812471f85323f7a03ec06500f901e6032807880ff019403f414581120512112c0690449027e043809e84b7022c12d4259811609620a3c089028d0526044814887ab01ac1ea43d380d60f4a04dc08701350fde04683f687a301ac1e843d980d60f621ebc06b07ad08a60348228845b01a4116422b80d208aa096c067025904a603381288257019c095412780ce049a1fac08d07e90276043809c8e3b1cfc39947198e7e1c6236ac73f0da91abe39f86ae8cbb1cfc32e46718e9619c2386c7370e3919f639b867c8c9b1cdc32646d98e8e4072308c7470c211b163a386d88d871b1436146a98d8a1aa233bc6c50ced1986362866081ab1c3406a470b8e1a1c2a37dc70d0df51bbe38686ee8ceb1c3433a471b8e5a1c8a38bc72d0e351b5e39686d68e271cb4389461d8e9e1872211c74f08451ae63a787168a9f)) (q (ReplayFast.packedGroup 6 0x3b3c27d8ed490c7218c78b84fd1e31218e27f85051e39216e47a8704909b16e47c748398e9e17aa1a9c353105a20e42dd915a90731db43c481b30f4e1dcc1aa8f790e9f1d3c3aa482d80e201bc2de82e7064d0d4e0d987a70baa0d4a3b1c3551ef2108e1bc83f18d861d5a1a9c07100da0ce48b483330ed21dcc3b682d906aa16cc2f587510eae3e6436182f507e20de20d9c0c10b6e3d3419c91690666073c1a981b30f121dcc3b681bd0eba11bc3b482d9004e006c08d877d096e1c1c7cc82f508461e0c24b815102f1108e0f786e9084e110c27583b5232506ce1a981b31e9a0ccc2db9169067201cc038806d004e006c211884d038620b4431846f0236464442d876301fe20e466e85f90a3d218e038806f00da009c00d8ce5026e4474668484d8b6e3d348b4835303660ce4038806d004e006c40a884d110a11bc08d9191232e216e039806d004e006c08d919101fe336427f8cde909b16dc8cc476380de01b4013801b0236464407f8ccb061a3352211c85b038621321a9c1b3018216dc7a69169039e0ccc039807100da341468a8d0f09fe0d4c8cc886286a716dc7a68333018245a40e781b300da344c0398d0f1a2a01c468284ff00de338c19c830d1a1617e428f846f107106ce7a683330b6e45a419c807100da0d4c0d987890ee61db4211876883673d3419c85b722d20ccc23783530ec606cc44f88532342206a3dfc2d901fe46723cecf9905ed1d8e038806d103e22f442b8875084712f416c87070e1e3e6436182f506fe0fc60f782b9049d0d4e0d985b722d207c644f8779038621c20d9c02700363d3419c846f023603042db9169039e0ccc302807100de01b4031919910721efc06791911bca1e243ac87730eda1da40d982d9096e1c1c382870f1f321b0c17b82f5007e03e40f78079049e18ac31682b905a20de43b1835106a607c47b286430c2a15442b183cf08460fc43ce4de5827604f46f383e31bc91efe013801b023601cc038806f0f7e39047528ea91d0e382c28281391d5a1db42fc8e9f861a3a7a3dfc0270036046c039806f07c60f9471e8e051d4204e43df840f081a05fa41cc8f30f2e221441c8863118e070c8d0c2d901fe467e25e919d85ee466e7ac8708a33301cc03885670a3d465e07f8cd0a32b463c3c846f38de61efa8c9c4f70f2146463be88bd038621d28c7c07300e2133428e4f4d8b6e3d328c6c2930e7d184e3098226a3170b9c1a4518983a60a84113404f809e020a0a3c0db02c2051a8c3c5c30bf91b861fb855b0d8e1b828c2c47502910d5e0ca82a306ad026e148809aa307062c06f812ca303019c0c9864682e305c4054517f886e0ec42cf517d853208b28bdc191025945e60e190c70ba545de8bb9179128a03fc524517981f604044d9517792e2281407e8b308f7f1d743be81010ed11bce37987af01fe1efa379c0fd01f6207a0b4c6f302d145d62b385bf0bf545ce2d685cca2e310b48b7c5c90b3d452e2bf8581229545b621a8489123211b28b5c19b223545a619d915aa2cf1334278516585ca042c1835163894211e28b0c0a705113d9e0b68f67088d457e1aa837a842f023c049821705153ed67da807ca08702540499042a2bb152c40746258b7e18928adc60d0bb116262c486ef0885456624d91529ce712847395157842213ca8aac0ff1fe5454e2d290e09fe73fcc17b5151841a0a1a7fcc2d901f60bda6f6cff905ed36760498ded1b3a057c0b08dfa9b3b37b404780931aea05746ce5143884e1112411c0950122124c8a147c38f86208c3b581010f01208e07e80fb10451f0e3b087b301fe1f0a8a7cdd91ad6057c6ed514d884e03fc8a5c44522930bdc8a3c6a90de141f6047802d003a024483e8176a28b023c0498288a28710bc2474e5f811e024c1454ded811e024c0488d8f1cbe058c6f6514185a20a2289fc03d212b105c84a4d9f811e024c6cf486790ce1fb23f4c7e90a96210289dc095012641ca6cfc2cf0511364e6cf8d929ebf16bc89f4d9fa27638040b08d9e9cc33d7c3a94d939b2639826f7cdef062544fe18985d11bdf079c3a24867812a024c2a5854d1bde219a89ec4a108f537be82c88609b2737bc0b18d92a27705740af8d7aa2733e6413e82fa83d307a40f5859ea26f167c0f5834ca26b1bd438384b8a267022c14886468c2301a40e98610a263106c1ce850507b144be200912d892a047a895c08d08321b62894c29f032a190a893c0cd01a632f2892c5b10bd1448e0cd80c69e0f0dec35e86bf1f321cf4783405380a6020a890c54d15dd1d363a68738a19710d4865463ba236031c048834c862f431c791430f861e160418b409b84e2026c31d8256a23f144c11b506b831641aa88ec46f0235446e049910d855e031a87ec0d901be35b2878c6150c5542f635e837a9f7b019c7de50b98316051480a8128a14709c40eb82569fa3018401c468d89ae171c2cf42bf85220afc34682569bcb379422f8de0825706147e8812a994f3d6435f492586b20b9c1a3491f893a029c0bf48f59e4e179a46dc70b0ea923263758752910f0b3c1c948038c1a17823eac5ab1f4d047e21a848a8233047c00f8118866f200c46488f5066e1f540448087110e428c0b54887866e1f5485e883b8cee1c3c25f4803900611bc48f47998ce21c1a19bcca711b6200c48f833708de232219bc803123e) (ReplayFast.packedGroup 6 0x1d1c09d81751d411d1e0398f0d19621d1c3d085d719b721d481447478a4a149c3cb91670f211b9637283e307c21b2c0378e250e8e04ec729474791fa3a8c0bac17523511b9609586cb07c20f8c66d8193083a1d64039807100c63b348178ee50aee146c3a38f12895312a4372865899b701bc72946cba3621b2c22a80270036046c180802b079604ac24f91b509e51b8666583e31bcd1b2e09586e119b60f8c66d841d194601c40378e111bce1034201840f032638bc6c2839d0d9644c47f146cb819202340388e110186018c01486cb1fc21b6c31b864307ee1c8c14c852b04da09ac70a4cdb80da107465180c100e2018c0138cd1081a100c2078cdb073a337c27f872d0d961b6c1fa847308ea33340ac91a902fd46ee0e98224a36b01cc03785990b2611b2370d1b1194604ac24f840d08061b848da844b091201cc0378de100da336424f91a91c0a11b409d85c10f061e2425087a6a37304ec70251b5881a328c2f090218bae11c2370d0210bae1b828d8cca300e201b4732c40d1cc946be37886a905f546962cb846ca34706f425f4175818205d40e5502f81a20a4c36c8fbd0c52001403c4fe583ae1cfa6a8c2991fc91d363a690048e8f14143cb43cf8526074c13b8747013e0f3c31c8683044d32ce2d78feb1ed5328e015801b0b4a168c1e548fd804e006c2d385a502351b8622a90288257328c09581b3196640bc4798d5107c223f4292878908e2114c2d2902100de1b8409d91a91d4535460958cb3205e23cc0d988fd0a4a328c038806d1a6214142388d511ad140be65181b300e601c428d84711aa3114c8d84cdd9aa20f7c6a54cb3a34a04ac0d988fd194633748178525196623ca817ccdd1946114c2d2812b0f1201cc0378e57027646a47524cdd825606cc47e807300da33746b14e278e763e647b54ca38256328c0398e2b036623f466ec525205d328e095807119ba0f841f18ca31c4a38447188403081a38bc71388f30a0a3f8e7f18e3299bb06cc0368cdca05f149c479919111d904ae036812b036640bc66eccdd00da11c424c9115085a115c2018cdb00da01c4668807319b2337c71384ff120a2472817c1b3025601cc038806d205e468c64d847108a643848d791b10a361e5c442c1c3110946be238845300e201cc0368d2b1ac646c427e8d64a05f04ac0d991a3236a46dc8d78505205d46de2a8807300e213ec28d87970386443c44251b5836601b4810847108a646c48d9cd6907be35728d8c5a51fc546be038806d1a6140be2a881b300e601c428d902ea34712f4384873d0cba05048cac7a10ba23e7c2e985a90f2e149c8ca518f899a13ca482c5250a4e2412814c0270036046c08b8f0b8b4e3cba77fd09b0c51383614f902888371d3c2f3412b883604ac659ccb300e201cc28d8551036601bc81084710b4a114c77f83e10dc23b342bb905723523b947068ea29dff06cc23885a500e201cc28d855100de3b4472b857720ae46a47738ea51c1b0344149813b030a40a43d086b30f4d32ce03981b300de0f941f191a320423c2c72884610276463c706412b883604ac65983e51dfe468a8d6c1cf2357103487051a3836601cc8108cb11d4211c422991a89dff0f940d9807300de4084728813b0f4214943cb4cb380e632d40378e57036611c422991a91d4a04ec3cb87a11ea245ca095c41b036601c4037806307c20f8c37091a319663b347888471093246a475180cf027640bc3d087590a0a0f3c0958f131dfe1acc2fc87a6a35343848d351a3883606cc810502fa3462472370d0211ca5106e038841b07c20f8c6518e111c4a100c2068e2f082e0e747f18e33054214143704e2d9f320bea713c39d082e030427c9057096a11cc652d02f07b1106e0398ca51c560f947108403081e10347138d7f007a032420d8e2d1fc715cc2f04e0d8f42149c3c8451f878611c220dc08d00e638ac0378de100e238340318551054213f420d851b221e469c4428e05037a06147f1451b8a3e164c28d51a78182073a8d2c1b308e1328e015801b0b4a168c1e58ca29d23392c09d8e90a3473d442e94ef39de60f941f08ef49de73bc41f18ef2a34300441ec4e65a0e2094a326c1630c99365e6cb8e6502c2368a6cbc16302ba365a3ecc7cd0a921f628ccc6070bc1465e30390baa32701cc0378e3d0272381288ac42d093244528c8c5c5231d456e2d585e6a23b0ff42a0412b861a0a7c09550938706073a82bc5bf233140be81783f48dc314b43704fbf83163efa78ec0c1004e3cbc0ac4f199f320bd267bc18b1fb532f678c8cbd02c233da78cc16302ba32ea00cc0190da60f6278bc0c1039e3792326c09d0c9a041276ac33310593b4e00b800721253b3e3058e589bcb01bc0368de4866316f4198915a9cb316ec2ec4e558b7645a245ec0ff08910d4e16c9056836706cc45e83529bcb344c6f28cd300de01b471fc13719d537960378d1300da3422689cd13027604f46ef4d139bfe04e471d4d0b845a195409648f59e5e1f4a45ec0c1096a11842d08f8f0bae3da21a9c46f06a521d622985e086a716ec7c783530b42009c00d85d71a1621d445e88f490eb0cec013801b1bca21d46894de580e601bc72c8e551c7e0f8c0f84d13827204ec70448f580de01b467988f51a25342e060833b039d23d609b8cdc917b3cbc08b48758672046a431c8631da6))) (q (q (ReplayFast.packedGroup 6 0x177424a8f1d01b51856036806f00e2339464b80730bc215cc67a851b09fe1f4a2efc49d02fd060e03181830095061e0c3874c830701b4037840f19da0f7c67a40db99c2036c0c181448baf01bc6518caa873318e433e81fa80c7018c34580d98b4a168423840638256018c09c875900960f8c1f0839901b203d40388c9508e206cc7518ecd0326107406785df1f7a3b9415085771e25018e1cc812b00c6012c30a813701ea38942d085d708de06cc24f91b50ee61d6a30ac39902561df423881b30c2a127c8da477d81ea325231bc49908ad1856036846f0ee61df43cb84f10f220edc2918d5a88a3109c22143999946018c025812b00e201b41cc8615027218dc3c4846f110a114468284ff123a0f0c482445188a2328c8d4488580e601c428d8573194604e43c484510bc11e26651802b00360f2c81091910eb701c403686370eb613fc3458d048eb7231c07e88f48c6f01b43458d148c2b185423780630c2a17541cc83b500e601bc3be87890366127c2368425088618ae3748707097d18561cc8789232a104e315874287330ed409580d901ea04dc0c2841308e21e848ca874102521b5c79d862f222a1e4429383ed007e0e62209c12b026e06b4651806300e601bc2ea85d70366127c23684351e3a178420986370c29189e31385e68e8f158428d46cb890a0562362c58b08d91a860c280d31f791a3e12b86932265177e06c85df0d4118de09580d90e8d18ae38584be8c2b03d40368cbd02ee1d72081c70b0d81018e09580f500c63794036804b00de18546758ca907c2040c725461580c604ac07a8f1700c604ac07a8de50182072c24e8063025601b409c8c9921c1040e06091ac80c7012c036810300c63372081c06d00c601c464c8e64813f03640944063809601cc1f1806301923bcc2078dca80c704ac01f807900960f8c095803f018601cc038806f00c600a4314862b0d8a18dc7798ec11c9a0364201840f1df6372c20b839d07ee027c30a852b04da09ac76e409d832604a2025c09d0096040c345c0c1039612748d44127848613ca081c07319461b2a04ec04b025601cc0818e93024e3a2c04e807311e63a9204ec073007e368c064868b0d1e18e404e468f80e6368c06480f523261d6a345c0731b4603240378e3d00e23a1407a9193007e365c3458e9b03223832345c07306863a243458273048639f2345c07100e63a140eb829901921a3c12b4127825601cc03781031c7a03640388e8501ea012c8c986a1052618a4345864f024e3a6c4428c9b1b46365c1a190a31d11326e095804b020601cc442815b01ea464c0388e850d4218c434e829301a2006c80d80a891e70f942078ea0910b01cc07a919300e23a14350862b0c6e034401f88851d420f94752488580e6103c04e8da28e8f033c01f864d80f2177e314864f0e510e6606780788207040c0c2804b025601bc039813d019e00fc72b83e51ca201e4207862b1b1218dc3724103809604ac09e80cf007e030403980270732040c2ef864d093a125420681591b2e1d1c1f288850c721b946e94885827a033c3adc03f1fbd1d1e039806f1b9e394473a8fdd0dc9193609e80cf007e01cc03185e120e215cc32683e500f218a431586370dca36fc6ea8dcf0526100c84d8dd08c9b04f401f8dd31dce1b9480786a08bbf03d4039806f0b46177c6518cad1962327c0bf80d902c619341db87cc820701cc20784070822040c365ccb107ca32d2081c13d019e00fc03980630bc241c42b9810305421b2c1f28f091dfe01e2365c2a1027a033c03980631e2a3b9c84d90528733012c039812b00e20e646da840f1d960f94768439980de01cc0388e4501b200fc37286390ca61ca2081cf0f07ca3c6a025c06d00e601bc677812b1a9a1b2c687818501b204dc09486570d3a3cec328806d00e6343c0818399008a012c663840f1aad0e6631b806d00e601bc67780d900e234ac03186e5198e103c6ab84070e8e357c69d83990c291d1e00d80a904da01c4039806d1a560a046a2829301a60b02372c1630dc9040e325863700da01cc0378cef1a1e04dc06c80711a5603d40618063003600a40ad891f0e8e331c20784071aae357c025839902061854046861905e234ec0e9826b1a3a41d410e46158116075c30a4747808a1b96065809c8d9701cc0368c9b0d96469c1c5c38b1e5d1b2e06081ca8383172419541758b32115a095c07300da04ac36586e50e8e070466c806d00e605d46878d6300e234ac3ad8cdb0ae6359427e807300e2146c2bd88f30f2e183c442475b8af2336a0e0c74700e601c4037806d083a070466b8d2919da356c0ba819309fe34343ad8d430aee146c8d991b711e51d6e27f829301a642741ec8011002e46320e0c41d0e8e01c4037806d072e0f7c66f8cf502ea064c68a8d31038215cc66d41c180e601c4036851b2366018c150850511e61e5c3ad83d91fc207043214e2588e2325624c88fd885a115a3b9c07300e2171428e474780da009c00d85a70b4a046c64a46e58e8e0f9437280730ee632d471581751d491dce3a383e50dca1b2c09580731de601cc715849f00e601bc72b813b0ee6175c23790288ee71e2447e807300de389423890e1089a1dcc23681bd0b921d74088833c8e4b0c343924e2588a611c2710c62900f1384613b809e8e8f01cc36586e51de238840378e511962) (ReplayFast.packedGroup 6 0x12843b1411d890e10041d183b109e2121c200888b075e00ac7a280951f0a04740d5c25d1f82031a08ec2830802008c0f78f3d006a04741d183b100563c3412e8f45012a031c2028fdf0d8a37946f685490faa15242008035004604740d58a49186231240de84a11b4e39a40b08e0883570fbc2a4809504ba100401580c707463d140d5835106ce3bec7088a5514da3d8450c4e11837a04047058f071c0a380c1ef8c2283570d248c581ab05ae38426f6cf431d9637b41a883671eaa289c5188a3314563aac5114deda3163d542a48a2a9bcb3f7c7118de5187a298c6398c1902020edc7684de59fbe37941a883671bda314c6288c33188a3aac6024ded9bda3a2c52c8a7514d628fc755c4a10a4e1d32745c1bd02023c1c7048e75894231aa6f2cfdf04be09741a4918b0b22165c2f085730a2e08dc6f28c53171a30cc73a8c4a9bcb37b46f28a59143a29c473ac4a106aa3b1a6f2c33d1ce91b162028f3d1e1a3f74786809504ba100401580c71fbe379478a809504ba100401580c707620ebc7a28f11067e41e4362859f1d563a2a788c349231606ac16b81211e213f7e1b68f1c9fbb2cd45a08a09162e2d2c5a98427037a12fc5938707076e434a7e0d16b033246941a44f85880e0a327b2cf271a093d862138f231ec2458a755c1bd0a92171459e8b570c8a2d4425085531d551f5661c8c5718ee297c3ea8c749c23048419e8e109eab04042a48b6d1c4e2fba3eac1010fa93c462a48f109c2339d45368a6f1c222862788cb5716aa2c0c708c3551ebd222e16884870686050c7868407051a3844445820d07de3cf47888549080a3c747aa8c39188e30c462485ab21e53d567aa8c5714be427c21381011f093d567498a5514da29bc84f85ab21493c4679e840107460fbc2028f1d1e863c447a9c54917993d0e2a48be09e233d0c5138a311466288c51584a10a4e0edc7884f43820215248758bd89e7b1014650488b9c220a34200803502b2067c1a181431e1a08340f78401006a008c08e83a3075e3d141f784051e3a3284711888b1866293461e8c53037a3a76250913521dd222e711846d0b52222c5318c5b0202427c17d8f590ded222e749888b14ea29ac2938f3c9c4728bc5f28bed17f62f445ed8bc3020212841db8e229c23100401a8159032e067c1a1834502860e8c1d883af1e1a3d147a184051e3a32842788e110d8a167c74e8a011406282c5028a0d13fa12842938f11076e27fa74ec5490b922cf45ab8b47160612840de83551d393d0e1f78b351682282458b8b4b213e1bd438381bd080a3c7425d8b609e7b296453a909f1ec2173a78ec6070bfe3c6e2c585e09e2b15245a34f0d84ba025430782d3080200ac01a8f0d080a3c4e06390e106ba16441a44f0d868605640cb8390890f3c342434f0f9f4a1122401c5a110053c36053849502a205ec245858f0b3a43848438348890f121c8964f098996154c29b4eff859e0a3277dcbf1191631dc5d58efb14dd389e7138f229bdb324c5da8a7705b204046f64efb837a0c5a779c3c7043213d2778c197018d121e24380951cae227e022889e8fb303fc0808942890f101c24387d90af23b9240dc0451035230e10684f68fb302543ec88c31cad1f663ec8ef0911728fc7498bc28fb3050c04a860f1cae1f64749888a9de302544198e569dcf08342794ee5841a0a3276ec1b713293b4e0808ed08f7701143dd4ed1a35e112244bc045112d230e46188ca9d9b06f40b3488b90fe15244454ecb979a3a6e2a48bd09d2704043cc4e8b8a922812744c1c3126d1e660de84bf0f32059a73ac101037a37fa732c5b70bfd121e2438495012a178472b858b00de01cc23648c38a92230a72dcc390a9230f272bc25d02aa031a729cb310a922cd2728cf8d0889392e39e86729c7b0114459854911492c262d585af1611384658b8de58a922c4a419c8330a9220fa6eac20f209d374e0c68fc081c7038c7f44749819a1d2204dc0cd0135374603491289b9f064c79e4dcb853e40326dfc59b069136d60238e109b47063c8c24d8b8b4a45c26c4c0df21711cce06987328e5b01ac3964ca9892e32a2372c4930dc918560d186148d97068c36548878c1e221a6adc0d1224d350e15a911e9a0b0d547bc4ceb8352405a66ec4972195336e0ce81cc8e4703243914cd785c20d1a65ac60722e9120e0d184828a7714ec7aa4cb18c0a3d92656c3a308ad32ae2828612995305442464ca382a2122c64fc59d0699326e15880c6993343bc46e4c978b2e0d1a372c1510dc90c8e1738322920b0cec7a648f58b7245a2479c5c120d9231e2cd851c910b04ec70647d38b3a0c9a3cbc383210d1e4617083488f1309bc16146139da6184a3bec1a90bf212d23adc1d722f91d665918c01020228ea372c42f09151a2e26c80388c7316ac7a185e68c6b078c7a94615890a12d22ebc4db07f615020edc1a506e5060e0ed82368257098c14240dba02a0522031c28100b602a2025c08901be062c320404580de01b4031804b008a036c64b868b19c5036e1f085d707c601bc3458e40808b018c025812b01ea06b402283e107c6175c06d85df030601bc03980710bc215cc6c58e471cb6146c0b185050fa5060e037840d1ca5036e1f083e300de103c72940458256018c037806d030632e40b18045192e06b402580f50dca18d433185df0c2a)) (q (ReplayFast.packedGroup 6 0x29aa8e2c495240247149014ffd9ffa3c8a901c54d13e5480666e8a6aa3ff152c55651f9a3ea47448a091f8a3fb47cc8fdc54923ed47e62a4849523ee47160a88ca3091616741a482af04d600a48b591c502f147de2a589eea3eb45048f2914123b147ce0a891cca3a345048f391d1092a46fc8f991f5020247dc2a68af5153e3f040de8ae0a3ef32245d38fc1037a31ca8fad1f50a9a2bcc4018ab0a3eb321c4018beca3e747cc2a691f115e547ce64391f18c16476a8f5c63523d547b604b816ca3a345048f391ed0a9247c408084950a962bb454d91d11f8206f456f51f18a9247c42a591db15d547c630591ef8a962baa8f6d141237e479a8f5c32f064547a62a58adea3cf47648f2ca8b23c715345a951e1835a0dfa8efc59d069d47760de81b512dd476e2de83330bb147662a4854b150d475e2db85faa3ab07dc8e9c2d905e9328e24b8ca2a3a32ab44018aeaa39f176411f857aa39b122c8e5c58f0bc147262a4854b1595471e17383590691471607a8fe8a38731cc8e0c54d15c146de16c91b6a37b1aa436181bd06fa0dfc16b82b9237a0bd28b9c52122e546fe0808fe9a2963fa2879c2d121e53f061aa8fc086fb19dc36181bd069a0d1c0a18351214e0df404b82b9051146f60f7828487630ec426f51b783de0bd286fd0df097d46ce21e8157091546c616c8ff29e8f165c7a351af812e0a328d6c3690b8617fa8d4cf8d088d467e2e28516a01b40345b05141892a0474651840a9faf3f5c3ab50f3841a0a12205c11d21e6102c8a04c97992e17fa8becb8506aa30da879d0f3023a45f48cf51a585ce0d9c1a3519f88020ebc7a2919f034206948d2834ca33f10041d78f45068e0d2c2cb819f08d943ce08e90f3069a16448b851958b5616c464150f3a2fa43cc0ac51938a9231d28c2c347034205628bec495194211c28bad0cf226a081c1425171880e41c41444ffd85b23ff289ad0cf007244ce0528288a253433c1428289014a07fc01c5127820243b288fc5c10b3d434e0de81b5138d06ae71e81ab074542fe75585d09f37042401c41ab814e097c04a802b21a63c8412e8f450932031c0a581ab02f53c367cd85d28747097c04a8e3d0056434c79083a2995b025401c811519593b7676e8a2a874738f485f849904ba097c78685a50bc2181c869802b1e8a43cc08a83a2a1e700d420043a3812a115c1d1803905de03cc6f281db069143ae0de8948a17f097c71e802b012a434c7908e3d217d43a624c840308ad436e0de9134a1ab06d482750bf8932434c20190bea1a7008c20050cb89320f1486d50bf88ae039408a4e3d885e126471e848a879f03341e74f558c0a399271ec09502a2055c72b842f0036126471e83c31ea9429602288b490e30114438506d837a413e1aa831691670114459502f893216948cc4f55822a115a081c10306fd3b2e7aa85d29ca745cc5ae46fb85b20be2243c58708fd0476243811d1ca6029c24e9029209e1bec765906d214a40bc2a490b91871404680885d0a17316ac053849d07de12842e8873b0e861bd438590ef0972050c0d6817aa05f16ac05383ef093a109c8174fa781fe3e9a852d0a50a923122852c54913ae03fc8a58fa6a0db12746508f1320da1524623506d8a92127465083ef18ea109c8654f138a92322a765c25d1e2640a4765905320da1524618506d8b56029c2a48bd918ae42e42e881ef0e761d147aa828d1f321b0c2c382b905ee42fc1bf4f139e2600ae0158400a0a715246324ecb893a3284465c54918c51bee243811d04ba414c24e80a7209e40a46508e531e8a0fbc85290d318a631444658f13188a12747658c3d09421bec87791630286161c0be817b01ea06b48cf46fb8dee1bec39e8755200a34142908b8d20da312a869d0531e8a109c24e80a707de434c86a85ab205d43560538c7d1eaa3c8c5da85d10b5a41b464750d3884e127465083ef18f6324c865c4a122c61bdc37a86eb0e0e12e422290bf835a03d448f50a5893a029c8278ca11ca630cc6368c6b0b56429462d90b98ba21cec7aa8f990b0e0bd2852c1ef21470b4414650878b660d542f4506d8466146a829c0a7093a0254200802b0ae6031c2f0814b0b2205ec0cd8348a09f3c741a1840102fa00d4011811a9ca740a4729502f8ba21cec37486f5088a427c07a814302f940a681484f1076210027aac49d1ea940a61df8400a043073c0bd4f558e761d0c374870b21a9394e05383ef1ca63d54814854920422d5c5a38427093a3a2c37b86f50dd61c1c86a50299eaa40841f78b61093a2d2c7458f610dea03d438390be9e27127404a8f130296031a810c833093a3c747ef911a9eab3d545a0501f87620e8c278501b8b564294745501785b2407c7b5501586aa3dac7b685e8a01f067c0758158a01b0d545824fe98ba2394639d8f990dd239427f1c1ef076a13d26c4ca7514b20d441b48a1d05b23c8c7af873b1f321bd484f82f701fe36227eecffd0ba53f063518f6a9f0b06f40b64f61a1d23a2a7aac54916793cf62a48b569e2316e428b4efb820203fc4a64ec7875e00d42d085bb08da45fc17381349d5738b439d4e8b884e458a3eac1010fa939d601c8e6985de388e21c859e9c2346bc2234ded86a21d326f2c4390262444a49dc10101fe24ea6d3c4a10e990476168811c911739d463d47d5837a3dac653837e8d8b) (ReplayFast.packedGroup 6 0x48e2578c4d3040613ca557c1551cae45d209fc7cd023a0f0c8b3842f0926115c07a86e50916050c2a5813f15e227945528aaf15563e7c39d867102ce06dc4a94af1823a10bc249848b07f205548d980951c7a21c48ba413f8a96047421784930dca122c3e683c322ce246422b80f5028616947be9129226a466457889f113ce27b47cf87430cbe11b449a8121038604fa89ac5930b524424755c5d103de3aaa578c54b15e216ac2e8873b0ce23b340b381b512b52bc65628ae515e2392e7668e4b1f3d44a608e842f09261b9424583f902aa46cc2d280950bc238f43039175113e1eec022883311713df62a5811d0786459c3728f7d13c229fc2a58a891f3e104c5424f7d823a10bc249848b07f205548d980951c7a206c8ba48ed89a6081c2794413837a104a3e6c5490f9a23b48f74f3d8b8a167a486c5811fb923b63e6811d11da047437291fa91db47fc24985a50a92152c8cc8aed15be20ce0de85ab102b104c2e847cd8f9a0fe408e8493085e122c0aa814323661b940d588150a922fba40ad193247e02542a481bd121a433c89a828905da025c1a390a706a219d47be47cd87f20474249842f091605548d986e5035620543e68549106521fe1738365068d20ce04a887f22511f3624983f9085e122c0aa91b30dca025447688330a9202543e6912891db152404a88ed225120ce24985a50bc2181c217848b02aa46cc8de87450a923e2c4899128902b0fe404a8833102a44a2419c3f9012a20cc3d7912890673c5424985a50bc2181c04a81bd1e7a20cc2a4904f160520ce173834706ca20cc06351e586f60fc47bc51c9837a457a87bc493085e047e030805d08ad047608f9029023942e6850860189421bdc3a990ef08173e740a190f6823b180408e8c45245a1534567411d823e40a4205924302393fc62d082e70b7a167a205c6012391047608f90290816180408e91c88c4318842e7440b823e40a42054fdf86e60d1a205c54908153c767a890049d8f0b9c1a7435386aa0d4a745c2ef068d102e08f8601186231246238c390a962b2c85c840a9ccb0ae48f04601823e40a47458607023e00ac04a8601248a39926c4cff11561180608f8e8b1d8e04748f28f1d240a047c7458ec70c0e04748f2802b07de100430080370ad609ac92385c10bfe3fa40808d889e3b00ac04a8c87237e29ac24e8f1d1fbe0dac0634ec7a45e3a2c303811f1e8a47dc732836d1d8e10028fbd241023e3a2c08e802b080200dc300856b04d6491c2a4921123ed491e3038f2f093a325c2c88fdf0c75180601580950c0249161b5921ca4833a2c8ec811d823e00ac04a9241023a3f7c86751418d8e1b4287dc0ff08893a2e8a0811f245a40a41f79227248a470c87d8e8aa48b2b642a68c60a43f0edc2215141a43e450408f92452052182c2d08f2f23f5491690f92438c1616842f09241893a102a91fc54914d948f603083caa477152c4f552398a962b8a91bc54b150548ce2a985b10bcd487e90f922f823e40a27cbc2d90e623e5a90fd22d023e0fbc90f9233245d48d62a58ab2a467488c80d854923d148c62a58adaa45f15242a58ad6823b102c08e9160a45b102c08e9220a44b03fc7f4522185a245828a0c11f205248948a0811f23ca04041f79221244d48ae0de8fc0a4532bcc2a68c86a44348842a68ad91ec22b82913cc890a9a2bd2912c15b081548866308f6118e547ce019826aa283047c814815b0816450408f9221020215241f791f2a44715248f7522182b6102c90fc5492433152c57651fd85ce0d348d28158a3e7152c56b8f6115bd452607e8978a283056c08f840b20524762485d1490891047e24a811f0c0e42ec48591412415479e0aa836d091616542ff490b823e125430390bb12151ae635c87389217125408f860723e645044859201092a181c8fe490b823e45048f39219092a02544858ca1020215347f48af29217125478d856b0c0e46fc4858c871cca48761b680c6a43312546509218a3ff15248ff521b85b216d430e52198a92484278dc6071e3617ea908d1bf23dd42262a68a8a823f047c24a9211228246cc2d183f9012a225c84490f4a42f2f4490ac54b154d422620184f10b32166c2c98213211143d627b84f3078e43d27cac3511f29484e5e6854d154d48468a0811f24151c363868642a417482c908854d188948462a5920b959647162a48ace823f481c08f50158a96298a749c9e70a9628fa08fd01522824714749811f241629d4907c54b13e9482e7f480ff2416152c4a4520da3a609e41bc520b9fd203fc49a5015a38a047c8a08e9313c2152c5044e93892a0544651848b0b3216747a4834909ea0abc204826b02f600a48b5411f892a47142d190e12412047c7499015240f125465050158a962fe2749d141092a168c8708ca11565047e9058101228212549048e93023e481c906860b202a182c2a591db173d40562d983551ed640547cc85510d7a3e542bd520d8a9631ea903cca115c5047e24a811e9d27481c08fc11f02863a4a905d141092a482490584950a9632845af520b99422a32904c5cb08e1481e63e854b15c9480e2cd84f0a3f347442a49202a3a347dc53551c5a38a12548a091d123f23284902c54d15e547e66508c86a3a3471424a91410a9247428fac0ff1279474665091eea38b47448a091f523f24712900c9f30a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x54466e8349226a12bc1b280290c754a1691785e3238a49e60a8928519b948be93c85a51e1a47a491341eba45e05447a49135069a18d40f55285895e0af2940c3bd08ad49f6100820f00711ffe2d5815106923d241a8830701ea174439d87390dd23c9c22287ff1f3905be7a4816f060949e63018f0d244d48d69298f0d24ee49fa1aec2d90b661c720f5c151069a07ac1a4835d246949c624b81510b3a0bbc87284af24e149ce21b84d71e79480e21b868ca403128489e90031ef12a1e3078f2e8fff127c21290e48c074a0493e8f0d250a480c3018a871fd203fc4ae46039e1a49cc1708a9b1e461cec37486f5248a2b5c213844501ea170418283071e92050c7bd849f0c06127c3ff9200a4074a04786927d250a49e42a58b531fd203fc4e950af8a962fb2301ccd7215e180a900c2e1240248bc2d38fef0402083c9018437075611b2942cacb0a963112941c635049d49ce1b485c324e54a0693e92531e1a49fe575854b190d49f68e0927924ee153493e8fe901fe15244af527d8a922a2a93dc6070ace32d4831857aa4f3169c8f452758a9a49d293bc54d24a649d62a48af28d1f0a443475273865a0c8a8f4c6071e5d3e5e2d78f96a38b15342a48ad8a38315348e24c73a3d231ca8dec54923810c8e17391bd0645480601992008bbf028c2ef5271839e4972937c2d901fe0bda913c549244d49b61779134a4d73dc4228485b90b612e2934cd051eda474a89bd1372269499e1fc91eaa4cb0edc22846618cc21c3a653cf77194e0bda931d17f080149860a891c2a4bf0ce47a6525d82f205ec02b811aa4b70b648a64f2b9e5617424acc1c312b1496621b859ea4af050c89e4f0da4a63c32850c4a10b56428437b8753227a3e740a183510f21086e53f854b164d0436086821b060d495619c85d89ee73dcc228405b80b605f2873c49f08d90af61a690e7069102ee15e82bb0175494e24e8ca09ebb0d7c7ae51e18ba23fcc3a280f50d8647840bc525181fe450a927c49f0bfd49360e1837ea49717047c84fe389823f8a30cc1450cd21862924cf510ba144f6213913ca48f084c27b5245895a3372921c49d0046028c1e39170a4830b642d783109e1b3c342384779808a1de291fc091004a48b291cd1eb068d48d601481ed04ca031a917c091005e44d25d8c5ab0b5e16b45d84f0d87863c327c6c1c3209d3c3624d91971e1a10bc37281511f193c3624d842d08ae04442d190e1244613c424d842d08ae043c78680c1096a46d28e1d1c30692066c0bc4e53a00a394a916c3490696024c8f552298122024c1a5511f885a447a911c0bd039e41f2901d1eb007248060a69134a3d70bb41778038a3af0244047817c9ebb0d2c1a480930b2e3d727a3cf471f210e3e1af838ea387073c0bc51718802105285cc2a504d53d76304835f1eba0d2c814c2b10bf914ee1a3853b0b3d3e46304835f0bfd3e362308f8d240644d27c6c5a305da134c2cf4f7d847617627b2cf8d08f53c6e2e38233099a146272bc4250b0e395a786c49b0b32134c2688f9b08ad108e84383550845395e7c884569c97050c23f4d8986b224942e491ea995b0b9c1b48348991f1af41bf4bfb84f2474a1d7c0fb05f506ae30291d6827f16ac2d78bb4823b3c3417d402b823a12642d29199023a06ac5fd813f023a0ebc015460189423e1a015d227005648a489483ef238616ac647854d15622b6425085d10e721cf479386011a0a0b9c54f4c8f8b5631845f68c8f09420b9c2e88ba71eca1ce2647c5ab217231825fdc3af205129ae39d8f99240229ac2a68a9f1ff2257a535cba71ff2274a419c1b702cd0ebe1d7846f02391e661e184f0875f04fc08e842f0926122c4598155012a031c1d7856b1e350ebe08e8493085e122c09f91290dca22cc419840308ae03d40a183af22ce2fec9138a6b162e1e645044a6b94d61e646c44c7d8a9a2ac2535ca6b13e63df453a4bfb995a31f2419c4930b4a025472b9170875f047421784930806115c07a813f22521b94245809507f2050c8d983af17f610bc249840308ae03d489488b3012a101c0a1811521ee323c6568e4b0a9a2bcc558883313e5392e5f68c8714d632047258c20995b31ec5a58c731efa2b82647ce5705152fee5fd8c9314ee31f46168e4b191d0ebe217849308ae124c37288b32366045487b90f4805700ac30585a509323cbc2008037006a008c1d78cac827f0474237813ea42303ec907c1b51f8148160b99066827f04740d5813e8747181c834413f874604fc8149222a3fb128468251fb80ae02a28fbc4a103861f328dec635068d06ae0d584990b4a45c28c9c2e723fa45d6072834ca26b0d341a482af04d50e8e08e83a3225316947cfc49921c13df62d581f7217d0e8e2a4811d093216948cc811d074604fc7be8f9f225240a48ff4f9fa05228aa7bec13f074604747be8f9f225306ac9104f9f827e3e7c81491e90b56152c56b85d112ba12843a18f8183863e027cfd02924313df608e84990b4a3df40d591709efb40a48fd4aaf85ce362a1d1c549027e056c08e85a509322abc1d191709c7b166c1a34aaf823a12642d29199205248642d5854b23fe2b5c56f81bd09421f367a785d0827f04742d2849321c20474217849309160fe409f87cd2366025471e90a5155d38f63729235241e124c1e1842f08ae03d424581430f32) (ReplayFast.packedGroup 6 0x11406081cf0b960cf40f884611d2d1e9e2e087a6903f125c93047df87de15023d7c3511f451e860808f6a8de7125c2f0450385b24a7200dc01b0b163e7a00dc5c10b8a17242dd85a908c21bcc48e884310d20b6444f892f119a0304039807100de009c00d87a1023603fc28188df19ba1f7c0e58f6b036e1a7c6ed8e051bf23c9c282830d2249140e07f84a124a2109c7078e290a061b9a379c4610b8216a42cb889f0de6207c42485d10e861c2c3d78cdd104a128423d47af8ed2227c3d7876d836e12fa379c5c90de6215c912876c8de716a42e8873b1f321bcc2c58a868de71bcc7b552b38b8201cc0378435095a11b2958c139026e3452957c07100de4ab62cd8593064d4aae038806d05aa094a954c4930bc143c6878807ca30f181c8c352a78c1e0b4c2bd52a58b360caa951c26319ad3116266807300e23112950d0b504c638f21c7c609071d0636303818c95eb029c57a4809892e20226dac0cd1b6917de24b85f6879f01ac1e7474b81121d2a81ac007002e105c1f1903507a144e6342862f00f2001c1134c8f81123efa13dc27b2272323a94fd27b0c4903e62fe82b101f20d2c0778158a18f431c2e7529d81f63fca1b1c38d055642421b0c36306c2031a8abc4cd22ad4a6e2508f78a04302440479020a47f48fc94cc0a7041a428a94bc08f012a105294ac091012a123a949c131064d0c96192823b06553fee7d98ffa95d3024404780bd15d14a461e39246a47f00a4267851f09e1419e0488093017a02fc833923e878313441e084f0a27f032489f43c98792491a223c427088d4a362e3851ca0cb47ac24d906500714a2602f811aa50f00e40a6922ca4b310dc1d94e3f8b924962684cb2f08a22cea669cd131a1238fc669527796ba1494595527188a22aa2933c3dd096a11b292ec3c10862115a91ac5610a85388e2e28e22a44f0244049834ca04302f481051ff896a18548fbc1a9069147be7d9916e8bef053c2fb516f886a45ba8f0d0410919476615282ab0a85470e03084f0a3830b8418246b7833e03ac09a455d8aba1c0c35b46a38d460bd2786c5eb1ef23c328dec2b70ae1442e2d9910aa2270b7c8b750a196d212845b54fafa3a63ebc8855065821205348e14def8b5637bc7c550298522185a80dc45908c2077a7fdc5c91c45041e279859b09a2134c183810700713f5e2288ad485cb0b8c17280389f670ba47d9446988d211742cf4fb385d600e2795c5ab1e55189e2d586269f4f2dc42a98b6e9f2f172421c82eb0b3d3e0624f863883831df425a81a703813c362d88bae9b1304cc8894c738d5e1d4a073c0e701d2167a622c5b90a392bd624e841495d3073c0bb4ad99eda179a2fbc43d0915140e281861c86b717dc2cf434182860d0423e849f192d0c0e1ad906482df05bc1814acb85e6111a4e9c5c50a31201e2ce90cb02a2201a404c151091d201e2ce882324ce123a3ffc1ef04951b961298053049918ee19a8fb28c330aa41b9460386d21892297d27d060513261aa8378898f007408d91d688170d547eb908683d70db40a58348831b0dac2b585fc827f153456d40f986d640a41a3402981f23c346398f0d01f204fc014818d18c2126c2d29253190e274c0f58c890b5612842e890e10e863e045f641eb877200a20c6c49b1e1a494c07c813f190e10bc0a8848f251a04445a9818d03d61b92014cf0d24a603e409f8c870c06311464485ab098e2e9c173802918c2109c205402985ce00a2263cf0d24a603e409f8c870c0632242d58c4509923c3492980f9027e321c3018c890b5631145748151092e337424f852f16a63ff416c82790ba2478426381eb17d914be17087fe899331848508b531f4e274a263c49702a20b8417787430e1612e40d6925c827f131c09f8591150d04fe09f85a5250e131a09fc4c71b12131c0f58603027e03e4786852f1e1a03e409f8603098e07ac26444c7827e03e478684c70c761862297c54b23b22b2c54d8aed15ae109c297463b85ce18ea297d01b0a5e3e5a30cc4c7027e03e478686190dca47fc2a58aed15ae25742d591f68c7747fc2a58a9b15da3e344ae4619898e04fc07c8f0d1ff6152c5658aed15ae109c2d5840b8942102a264c54b15962bb48508ad6898f180c1dcc5a523d104fe78680f924a647ba07cd1bd0c76152407c928924ee063424d82e70b223c341dc90e1027e1744913854d0e722b645588a9f1e4e47f21dcc63b0b2247a20c6c49b05ce0b5c2ce8151091e4a3407a8ff3248a04fa07cc63b05ce48d42a48603027e056c94486190a9a2b6457a8809100e2b3c54f842709423e5c2e884c709921cec39c86e90dea3c9c2288445227a3e741dc80f90319186631d86190b22125c8704619a51218ec17392350a92180c09f82e105ae49c42e8873b1f321ba48e082f5238a13ac228418d831a1862944c63b05c24a22947c52716154a3624d8457081205f2945c5c50b3e1a2e26b868a8dcb1b9425685a5085e054489b85c924f118ee31d91bca45f05441a44ffb805249e231dc63b246a1524917928b094216ac7fd85d0a51712842d5854d156217443a1870b0972070c4af440b8816174223dc42708171cec39c86f51e4e102c23d4ffb8c1e1ce43a18f270e163e7425c8351035a3fea944c549211118ee31d81eb23894a1e24d90e0a50b0cbc7fac60f1fe918ee94291c50053)) (q (ReplayFast.packedGroup 6 0x57c00c8f4d125202540498d371a9e159c2998d528097024c04890e2803305142b6835f013616840af85bf09f2023c0498091009600642de823b047e0a1c0ea85f91e2216642cd913683ab004c048872d03aa33e418c8d208e5b024c0488cfd1a7e0c6639690311b45012e2de823f008f02f40478047198a073c6ad4047819a032c0e78d068033026c1ce841700d602f4047802d0126024400c8cfd19860c6465a85f90a36350411d8d19047e011c09a8d3519ce0a5c025431989f20c2c18c831b0a36339c2fc80df1b9e34fa00cc09b073a105c0af84f9003216f62b3851a803301ac05e808f005a024c0488319047608fc09a82870b7a33fc6628d1b19d2011c06f8019009516f604785bd04e209bc65f45bd817a00b409a87670fe21fb43478029036204940e48ce28137057c05e8095011e024c6648d3d0b7a1d2c11d8d1f11ea08fc02381d504e60a1c6a387670fe2026c0da8029039234423a5c093012a34f40488d0309f20214696851b0532075c2fc905f1acd16f604a808f017a424c6d2456d82be21920e2ccc31a3209dc69a415f8b7e13542b64145828a057c3cb85bf0ace024c69d80951abe359428b853309aa24a20afc5b91f1e16e40498d3b011e23d40e2823f0476057c6a282871a3a09bc3b341c58122024c28e81618b360d320afc0bd005a0ccc09a8cef0672024c69d808f047e08ec6a282871a3a09bc40084e9038a355a0a2c0bf017a00b401781451bb216f40af833b06720ccc09a823719de34ac27e8d6502c207163de802d003a04dc7d48cd882c3024c69d81d7053202f4016813519de024468080951abe372c3bb8d55039e1e346758d0f1ac2071420c874a82bf023c6638d570122340405e9297093a058429187d10676057c3dec1cf1a1d05860488d01011e331c45487bd09d2058468e8cd905fe489a6ecc79722762196494854912211e5e05e809501221e5c820849509691e5e0488d01012a37644718435092116f67a68f8f017e00bc82185bd0ae208dc332cd6509fa34aa0a2c921012234040498d3b017e02f4016802f23e208dc4328d2b1aa21a043328d4d0f3604d4677830d01be062c6aa87971a1e23dc0db814482eb12641e1817522114b7601c815724594b6e049809520b14b66269820722114076104828485bb12b480e40f785ba03dc17b52d7856e150a96ac96512fe040449c52d395f604045084f198e223c642c284ec9fd716bc7f591d2a5a313b42c282f494cf1f2c53352cf97fe040451c52cd80561222965c97703ee2752964ca4f01fe282a95fc56b0af53d1e2e3832a9c9b158c30292bf0af532c67608e4d061a3bba1c7c19d032e3d1a1b1c35f1eaa32c43048363071d42361f7908ca58f097c1a6456d8ada145a7fdcffb007132a61fe8ca8a58b170425985fea5870cf412651f7834647da960c06525810b6e16d82f6a583019c0358ceea553169495452bf8356418c658515b8942456a365c26306960d1c2cd80ef0d96151a91ac4d524694af634d82c0a577126c22b4eeb865a41ea75ec5612119326e0498c9a9cc73bac27f8ebc9c3b0a7c1154da18a7a09aa655c41f195536561f8915e82c7058c0b0815d1b41058e6ca81631cc537c66f88d7e9bd737ac6b94df19c0a057c6f84deb9bd6057c6fc43999bfa37dc0238277073236d23a4c03d0e9137666b084751abd335666a8e1d07c6387a666cdd9027633326c7c08b0112363a95cc4ef20450afe0ea826f057d4ade09b8d78a56b29844a381c3145945065218a39094228da5f4d09d07a626760088017802e1cfa4a6c94d17d226740db8a32929b253453381b5139d25360e181bd1299156e27d83d92282156a18ac06700d20c52930c2cf0509092e027824aa49f194c04f50bf87fa425a83fc5670a2d408e030821ca02b03f42244f1789ae0f6c28e4ef582223e4a747c4d50a311f2e51487cb14523a3c39c8f270e763e642f18a650b563bd478b8a5e9deb3bd45144faf84123ce277ac2d50c1e29942d58e8f0e723c9c2bd85510bd20d4477a854d13d93bd673081cb032e0d2c1318ef49e2f183c16a8f9f0af607bc1088551140617a417a83511e2d3e7e16a860f231e15ec27984f7099e15c415a8e97a072093a747ce8f14c21f2c5328e9720093c5e16c838d065e285a3e5c2d50f953a3e74789ed0c1e0b542bd856120293bc61a58ef107213a3e1678e8f14be1f2c532917314c2183c2bd85611deb152453147cb8f96227c19d860d071a0e4c0cd904b0af53a3e167820d050a3a3c532900509e613345308e978a4a28e2747c8f506760cc478f824c9cc30b4c30783909c5316cc7d74e0f8a0a13f477a492f8b6639847bc491d8692164479740b584ce097401440b3832e02440634019817202d4059801891bf019481148cd832604b2434c4cf0a85215e2b1857a9093158c2a147ff85721ffa421c5a520fd2096060909290270d4492747af81a201f23d3c49f09711e0e26a90b48ed316741a4475d8f5e0caa00dc01b0b76429200dc01b10e2209444f875d0ed21e0c25087a68ed317242d4889f0ed217443a286c30b96006c038806d03860dfc15c833d1e2e03d43ff90be8ebb20942ca849f1026227c0e181bd21ca1d72409c5a9102a227a3b4c5cb003617243b485c110911da6409889f018603042f1835506e6073c3b4833d03863a3a412c5c90036) (ReplayFast.packedGroup 6 0x19ac0ec85350d26096a0b0c0df0f4a24040db80bd02b6072c00c81610096056c3d2802d003a0244423811501f637a20b0c7a5120206dc05e815b03960584016801d08ea012c423811501f6117c704416182b60254047802d003a02447339047009604520a3c2d10439048e2cc81d4824302f404a809123c1037e00c803107ba051447a8019017e02f422f8cb506e648a2064c2d10af500f616891448033012c0a280190242211c43682d900ca01d405e8095011e0214016801d0f4a04d409187e3022a03ec7b5869f0d56051c9148161070603246ef8e171af2386406f803c82c30d4404a808f0122344c14c81c51b3a453c1228381208e062c09d90291bf9051e00e802d022a02f409a833d0392334a091d22302b60064047809306ea48a483e8383070e048c76c8edf1b8a0a4413887488247006409083e3116d03260328095011e02140488e371ce236447378123007b0e74064803d07c640d487841218242051c8f88161017a00b409a808f003a024408a81c905321d840e283e30ef50a6603a8299027204f471a4299999a37a20a3c14702c341f409080bd039d051e09080bd0392051a090c093012204848b44147828e11bc3e14147803a00b408a8095011e02440a381c5208e0f8c3bd816107c621cc05f808f005e06d46b78dff019200f4199909509f213fc11b8df8828f007401681150f6605143b080bd005a024c04881350f6e051c16c82f70d3e1aac14c835106950a6603a8095048a0aec067813b061e378c6f086e10532105c30942bb812a023c7028d6f227e381a122c5b506220c4c27f91b882c302f40168331067604d46894147812636746fd8ddd02761d8200cc1450031011e27f8d64803300640238147231e08e43324147a452006405f8245008e051c96d8029009605840178237017a023c016801d01220dcc15d8243022a07241f988890fae1e6c65e81b5199d0fce0478093012219b425584ff1a7634741f98cd88957023c04980911a46345c66883f384e632f43d642bb8032011c0b080bf005e08dc7a689211a4e13fc6a641478032011c0b08093012248a41af8146848b0b4402341618126024412281611dcd095e7cc91d2848b091412482d509e6166c96d80bf017a024c048834f06e63d3412b4047863e011a12bd15d125107166cb8df0808f00642559229038a156c1af85bf017e00bc11b92db017a0254042802d0126024409a804707e6201433482571a8a351c69a8cff1a4a33a420b829903ae062c39f4257a582006496d84e1012a02140498091057609c412b8cfd1a7a339c294818b082e1c32334c095011e02140498091198633246638cbb198a330465c81d7082e062c8c643f3811e19a41f9866d998e13fc66046699a8a13fc69243f3a582025404280930122095c27f8d231a5a33ec67282710522105c67b4257a582025404980911abe34ec6808d2b19de0a640eb82710316037c40582570d1e1a441f98669029116fe05f802f038a08dc91483510032023c049804b0ab60d7c428881911120b642da84ab049e1fc40f782f50d3e1aac18884ff1a76331c1388d448ab7071491480bf017a024c0488373028f0d340a3859722d224820e2d2290032168c05f80bd0b7e1994255855b038a0dcc8d59166838b0d7c44987f11e9a08ec0e24665812602441fa834c8b7f00642669229017e02f41ba83730b7e41fa0e2c08f012607143328cbf04de3312332c27104e6346a0a3c0bf00324b6c2b8802f046e199427f81468b7b13342dc851d1efa463a2b6c24f231e08da2adc23d231d12ae047809322a1006600e808300310fd62cb88c6863f0074041431984de35da143cd7109d235f20afc09301220da47634019803205161739226803300640a2815f028e13fc4848319050e02540498544863302fc04980910631051e05f80930122051c18cc57102c207520a3c0bf005e08dc04a8d2d0126051c69984fb0a8a246a0afc0bf005e08dc04a809302be0c6469681471a6613ec839891a863313fc49084ff012a00c400e809308de22bc1e583df1a7235646ae8299082e0e74299855a82bf057c27f890909fe44ec143c5491235057e05f802f046e057c4908031003a11bc45783cb07be34a20afc0bf005e08dc05e802d02be04d4672415f817e00bc11b85e3050e34bc2fc809119f6062c06f83190062007418f852307be24440af8d28863f024c45b885519ae11bc3bd881d24b6226218cc0951a5a0e7420b809119f6052433686e307e90a1e0488cfb03160254696839d082e11d425586ff0db60fd20eac0950126151a0a3cd230a6634ca00cc09301220064090c5970699006600c81d5028e0484913859d08d9006604a80930122006464f84908033006405e8095012212548204147828e075404a8091086a425a0eac019017a12d20a3d229012a024c048814719fa34f46738d3f08ea0a1a0a3c147245202f401681d5026a025418d8d4e850f02f40168135012a02442e3831b063e4a342cc84911f1e238a0eac14509f2075491484f9028a02f4016809106321b447d8828702690c661ce841709f20f62143c30b063e1d6c67d84751a5d07561ce84171949051e27c8145012a023c018801d0122338465c8cf319e211d420e818f073a0fd436e86df1fc219a41e9814707be332c67684550795057e23783ca81370b4414340198c4a))) (q (q (ReplayFast.packedGroup 6 0xc62391d0391b0e36146b984fd00a635c414391890d121c04294871f8b963892386c3e50dff0f741d08d7c8db701b4049916b056235ec063903b053e065c6b58d6d061a460c32b8fb123761b6a116c06d1935003e00c84fd2096361a006c19100ce0c3400686431f9e1a0c009822c801b00340078d0a8dc7107c2108d7f0583117c6c1429185220b021c0c38119d51b8609a8d6a8dbf35e411d8d708db718fc6b8429b81160a6c32146939f9a3f42348d039208a494c712468f89fe3612336cd770cd709246bc42c184de0b02334c1971add19960458fe487e7100c6be400389fa000c1f9465d80e613f488d8d7503ae35447a08fc304de18a46b884031afa423c65b863f848e35e231ecd6b08d6360a001c003001e3ed230dc23b1af1063e0758d6d031e118c6c1454f8a0a0e5c20f83d88a630b4480e44e988ca116c2cf44c78306095225ecf231755124614c89ba88ef3ecc888445988b211dc4f480ff13c111de07d80fd150111664ab89350202253a222c6072589110e7488d4a87e70a8431f4147828e0a2a1f6c1a101e50f3e2dc83998ac23a3a13ac34d03420d1a0ecc947149603fc50341038b42182c2f084110a9e040c0b1c2630511040e30585bb0bb20ce40d585a10b76182c23784630a9e15ec222810303b215940b191f1203607bc2b08551097a494c66d845f0bb2127c08c82470732408c13a894d08ee12440e181bd126a15344a2427582320f3c8bb829904ea0edc96984e505b50f3e7058e011c0637e47028ddb199e0f9418684ff16fd0e6630585a10bc2103483a42999df64524506427588ee124425b862b0e0a110c793857f0bcd058e0d5860b0352476c1b941038356168430585e1092a12d40d181810b76153c2bd844508de1164231877d08220a342028275081a42cc2b0855103b212f49298cdb08be176424f863d00ea020c028833900760f3c0b1894d0cca0a641cc83ed06ee040a1f6c4e7098d0e666c9861b0b62148c41c8a5e85332534859847702060ddc75b83df1d71058e0b18e791cee39f472e8d9b1c7239fc73d80cd082e1cba0b1c163053209e42738abc82c70e64298852309d2186c0b18e0287330fb425b870909ce19748bb814107310fb61f9840b16022a640fb8b9c879f0fb41e78e8087db253433283ed07e6040c1bb8d931c9e387c09b894287db12dc38487050daa3c9c1f685e7076e16c42d98ba48ccb253414c8665096e1c1479385e70bda16c42d9837716dd199659089a316f62ef451c92cf241d0f3e7058e8d05b636a47528e87079e4b4a31ec60b0b76153c2bd8445049d153e0d5860b0b4217842bb8495080a18f425a42db9c823a7c74341d98c1606ac2d085bb0bc217640ec854f0af60e0416d84050c7b15042cd91f68a9f168430585e10aee1254799877d072112f630591db0cca06ac23785bb24a6127c22c845f0a9e12f42b084d5233d153e5c889bb1672310452882d9096e03ec8ce44bd8c1616842a784b70c7a1c1c38290b3099e3e6479381ef0b3e12f416b82f51619199630585bb24a918f625b87051e4e1c1c7cc84bd179a2d9c586854d05b22a9c17a85bf85a2156e0f7812a897b12f468281c312fd153e4d88bcb165e2e1c1aa8d0505b224bc3a887571f321b0c800837a897b12f4382870f1e4e1b0c682837f17160ae42d88535a22e15ea298cc7713ae2eac5ab87bf096d131e5b68bd91626496c4ca44ab8a9a0edc93843f3955615345f041038ec60fcc08189510a9a260a248c491140625bc5908b0101fa0d5466a44918fb20bec8a58ad888ef11dc4c98b1114ce2ef407e8ed1076a0edc83a8be088ef12dc38387051f323c9c2f385810b620bd458a4475896a048406344458aca158422c85a103ca47c411b43f3973a153454c4399896e1c1c7cc86e9088a161c21382f712d90a6614c839902062efc1cec54d15490e6660e8bbd0ec62dea187d1d90aca15ea16dd22905990aee7b891428207070c08184b8853326b44c6876312f909d69528ff084b7232422842458a9a2a4a0ecc1ab0b7606cc24f889f00e601bc02288b9094211b421a889a835744ec2b18e4d0356127c0d941d5885a3cf20b0c11102c10716119825282c3126c8eb40df884e03f4222401981be00642e5804b02c220dc0c5847082c3037c00c80930a4220f401e92350fd1037e00c81d501be062c3ca85270ef5037e06f80fb003a00b4178815b022a05846ce808f038a07640db8dff1ade09d4122854f0c7a1c8c0a08ccf0cb6091c1248f9905b60e62122cd9d011e35bc13a801901221484273871f1bee08ec6f541d98032024c47d92db246a23c429088f6838b03ec0e240df83aa062c0ea8161011e024406f81770936115494b40df81261f4406f92350a921f720ead209003107160e285311b39071604a808f0122411c6f9418b89320f0c94b4161817a073c0e5804b005a12748a984c6828f0074017814681bf00643eb85210fa100966ca8d048033006406f802511c60254048845b08be1242012c0df02c21f8c0c580df02c21f8c0128473120202f4048804b20fa48a41c1835f126612d4739402581be0584012418b893a4082012c7e308e6240405e8025012a023c018801d012602440258847028a489c916922320fa21b416b835106be0e1c1c18933096a12847bc892f1dc63be46e48edb0ea641ac138847706ba) (ReplayFast.packedGroup 6 0xe2c0e5409d815e13e400b8d6b0102327489c8d73013a144c0778d871ada10846474199802e35ac06b803501a20a9c15482a51ae635ec6ba83dd09f245ec32a875a831f064c16041298c9a35ca00bc0d1002e361c15882b701d61a6200bc0d1002e35dc07582a9054a1a6200bc691002e35cc0948cb700ca03ac6b680d1056635ec1568d75015e063c044808101ae000c20f86471ba61a740ad819906ea0ddc0e48d6e833302bc1cb412981a2005c6b982b3055a35d46bd822d1ade0ddc05782bf047a35c200bc0af08c6360c210818f00d203ac6b680890102005a007c003001e3612068c027005a01fa00bc6431fc2119c6bf8505002e0f6204ec50f0a2a167a040c02d051e009c03fc003018d01ee2fd85930a8100ee15580c680273ec43ad400788be35fa001c0071aee000c3358cb6800f000c65b822d1ade034c04e8d730526361403481810c7e35c400381d32072020c14384f70046229c4d280130d361a5c34186d9044e08ac27c8f311afd004e6b780d3013a35cc1498733058a35ec0da81a102ee28ea003c003196e40e46c28287013a35cc6b881d3057209340018cb7045a35bc06982931b0a35f402683df1afe020c0118f3109f2089c34086890d061924380869b03fa14a439982c505e2172c6bd837506ce0cf2001cd85013a35cc00980cf1ade06640cb819b1ad635b46bd830d00060ca46e586571e76001c7d8862f00fe13e470e4003802603446bb80030aee361a009c19f013a35cc0c080131afe13fc1f18be9053e35ec03d81291f6e0202009c09d1ae6069c6c1819f03020a746c0808d007601ec6bd8dd10d06004c0ebc4671ad5004e14f830d044a004c7e7407b833606946b7813b1ad500ee14e8d81011a02746b981a71b06067c0c080c1017a32740eb8d87058601ec03c8d7d00760e8479a85c508b614348f5859e858702746b98069030218a489582930aee35da14ec3a9013a35cc0d389191e7e13e42018d7d00860f9403e86291f8635446ba829d1e8a0554897429d89aa14f428c419f8162069c6c184191b02067c1f283f2833f1b8c6c380b1034e360c20e8d7f033e18a420c8d8100fa010c1f941a7813a35cc0c081a7035206746b583d31af508ae05c809d1ae613fc20e822b1b06069c0d48d6b061a35ea0cfcfc30cc6193c05c809d1ae60a7427c8d51044e08ac6ba8013033e35ac1868d7b03361ca46b7419f8302067c0d38d6d1b0610646c083a90a7a41bc200429d8c9e02c404e8d7303020b0c6bd829d1b06069c0ce8d6b07a722146b742c3833606940d08d6f1ad643f4394429d883224646c0409d8302027414e8d6f045a065c0ce819b196e35b46c18d7b000602246c38d79047e08ec6c28d771ae2034414a80410586237c20e84191afe3604289891885870f941f18d7d1afe144c79a429d8d8e02740c0813b019e35ac6bc81a5033e069c11d823f1af635b46c18d851ae235dc14a80890082119c6bf83e3083a237a0f1c3f31b010276367809d015f034c0688d6f045a32da04ec3d3030203146bc8241047632dc6b88065053a02bc3188d830d3a157c6bd82952256360404e8d6b033235bc1bb878905860e5c6ba826d1b0e078c6d0409d9af209042af80af1b060f4c327865d1ade065c87e809c8abf0f4c3278129830206940d08d6b21fa04a21e9c629053a1b1a1cbc29705890a766c286cf053a0314068808120320f8c6b88d7f0306144c6c38467072e35aa14ec61b053901fe03f83e507c635f479a8d7e853b35c414e86ce865306640cb8d6b1f8e35b214ec319196e010418580d100f218a4327829d1af20c746b58fcb0cba19a46b6429d833606940d08d6f065235aa057c1a9033a19746b740038dc636140578d73054213f40018d6b027635bc0ce819b1b0635ec2f2830d04561a24381855e80070a840c081991ade033c3688002815f019403a8181072e02bc14e8d6b1af6067c0cc8d6d1ade022406786d91af21a5c1e946d187c61a462338d7e872f0e5c0cd8d6f0d2204ec363c319196d0e5e18c8cb7072e02246b681971ade04ec32e4397996e35ec1518181072e04ec6bc8d6f047e08ec0ce8d771b0a35c46c180d1008210842f2918111be1b1c1f183e50abe35fc6be84f91e690e5e65b8d7b054619746b78197033a35b46c184210da201046b88239072e03446bb46d1833a360c21082a300ce06047d580d10d9f19346bb4691863206a46c18421034235b465b80cf015e323a194c3291ad9197665b80cf1af619346bb87330d36186c31690191ae1193611f8d7887a708fc7dc8d76872f02240c083971fb10a760cd81a5034235bc6b58d6d019e04ec64740af818232dc057829d05460a5c6ba8d7b1aee45ac0d281a11ade35ac87e813b047235c4020864c83af019415084fd0e7e1b640038e20801f01cc00c80c722360a3c15982a91aea35cc6bb81d7001e089c06886890e06416c299865d1b010e5e02086de845b08b418cc2411af108b66c28d730e4640e41168d7f0db6020c0298d75004600ec6b8828703ae0c62116c6911b0640e46be87231ae6361400c84ff07be0e5c20e83d30da23ec46a88d75056208b481d8d6a845b35cc6c284ff207235f41ef83970d22360c20e83d30da23ec46a88d750d9e3cec391872d061a35ec0cd822c8e5b08a400988cc86330f7427c8d510d0219246bc81fb0492)) (q (ReplayFast.packedGroup 6 0x3fc50040af812a4242004c0091b8236c41378dbc815b125484040a384fe1a5417a409d84c648d203fc54d15c901f61318546808700e426e826900830ff42a3403b842a044c183401780723c841de92ba8027177405484148023126c05183c50829003e106918e801b0adc891400980123b5c1398eb4801309dc1388eb2800f12bc872400585c20c1a001c007000a35fc0398017007635cc149809d196e02bc03280030012361400c80c7056235d4045800d0c86199431684f9211e1bfa006c009000a35fc03980031b0a006406382b7001d00260028d7f00e6027465b8017007635cc05780030022003c88d8d75001213e479a8d7d0086003436e862d0d0601e40098fac801b00146bf800909f20f741ca800d1b02361c00180730022003c88d8d750a66001c1fb4011801a360404680051afe001c0398017007635cc14980af0006010433280110391010600b803b1ae60a4c057800d1b02023404e8cb700ca001c6c3909b0d2e00146bf800309f23cd46be804308ce3eac6b5813b008235ba008c007002e00ec6b98293015e0044001873706160c34370400f9af606440ca863c801b00146bf891909f2002601d80051afe005c6c380091af6001c6b98293015e00340eb4009800a35fc003809d001e32da003c0051afe01cc00186e31b0e001c6c184191b023f4c2b48918800f001c002c009016e0012009c30b0022000c09286e0801300ec6b9868f013a32dc00b8293015e02b46c24005800a01bc009841700123602009c017007635cc14980af03f9002604e8cb700063f4c00483e107e5002600b803b1ae60a4c04e8cb7015e32ac6c38d85056213fc6ba8d510d123f0c369862907aa00243d74005802e00ec6b98293013a32dc0578d6b1af201f427c807f1b0e361400c83e3015a10746c18013000a35ec4129060800b0c3470e86851f863cec314917b000a1eba03fc017007635cc14980af00fd01f600b803b1ae60a4c057807d1b0e01fe20f81a680fb005c01d8d730526027465b80031b0a13fc1f186171b0201fc6ba8d511f8618a403e407f9156326a01dc03b055a35d415a8d87002e02bc04e8cb71b0a186c6b88259052214cc34d8d810c5a01f6201908f1af9010614b8727039d00ee0388d850006006406340179aee361409480170032000c27e84ff1b0e35fc155872a802f027465b803b00e201cc00b8d731afe0f8c6bc82431ae2074c020807d0c521b247e1822701720f5a01dc03b1b0e006404e8003016203446b9851b205a031c6ba807f0552022c6a88d7b0d06117c3718dd11b05034600c8003205502c6094803b1b0e027465b8003054240b46ba807f1aa23f0c31480b11afe107c05640b1813a32dc386809d196e01f402186fe815b0f8c309403b8032000c01d409d8cda18fc6c2809d1b0e00640368003018e35c41128d85051e02bc1168d6f09fa074c1138f410d0609bc34d8d750e660abc6bd409d9b0a00640368003018e02bc1168d6f05620adc6ba8d7b06ee18fc15f8d708103133c27a407f996e005e0678d6f015e35dc0018d790712073a009cd6f196e04ec05880b70172004c03880171ae635dc6bc807f1af60e04185868680ff02c405b80711c1a35ca009c07f000600ec009407f8032361200bc07100e635cc6bf8725082e35ec6c085f90c2a43f400b8d6c802735bc65b8d77002601fa00bc0b70efa11cc06d872880270ad415b8d730e4a35ea008cc9d006a02746bf818f1ada03bc0788011083e107420b8d871b06360424284010a72167c2fa8614802303440a78d73013a35fc00b8d6b010200440cc8d870a0a00346bd82af1aea354434486d32262153c0f14011829e35cc0088d83013a35fc00b8d6b01ae02b40578d77033e0aac152812d1b0e35d432b8505002506660a78d73002e35ac04080d7056e0ac46bd8d7503220c3481b414f81a20ab46ba808b01020a9c6bb80af002e35ac03382b31af60644321865301ae053c6b78fbd0e524adc1208cb6829f034415982b50022360c0c78d6d000641140a781cf11e63cca008c22b1ae6004415980d0802308ac6b98011015e35dc15380d0802335ec143809d1afe035c00b8d6b0332233432c86d30ca608ac6b98193031e35b40778067010200cc7e7829b002235d41ec82ad09f2444411b4287833202746bf80d7002e35ac46686590da608ac6b98193010208fc1438d7707a202bc0088fce833308ac6b980171ad6064c04e8d7f01020c2c3268d771af202bc120823b050e32dc6b8804100fa18cc0cc88df0da613e48d04287848236141f18cb684570a1c6c3822b1aee005c6b580d701a20aa46bd830d06ae1ad44664287845635dc15580d0834f14140d3422b815e005c6b58193013a35fc04081fd8d1e069e84e899d07b1063e0168027002e050c01a801f23d60a1a04ecc9d034e02746b985150a1e39a204ec0171ad6063c01680171ad602741868d7b0102069c27c81fd0456000c3954287887203ca115c2a9055e35dc6ba80af0cc9089618c8d7283fb069c01a801f004e00b40198c9d0dc6361c288850d1ce907266bd911b1ae9067e00b8d6b004e00b4001819e834f00d41ee419fa0c635ec815830d1ae506660408f1f1aea022c46f409d803e02740418cb6813b06646bb803508720f7400b8d6b01ae000c64e845f1b06064c0968f3b013a04ec6bc8d6f039e) (q (ReplayFast.packedGroup 6 0x398c45541b3a1ce06ca36fc07100de32c236ed11d0b32440202fc2690699016e02f805a8db7098c883834b0b22166c17381a90bc23f2485a46d3885e3c92368cc210a962af2367c1b51c150d861b88444845708ac1b081c88d9b0da40a74597806a009c2cb8dd51dd51b2663184a118e91b1e043808d1b311ad679084568d3b38fc7fd441d8112107234dc59f0d3310f421d80388beb16642fa46979d5a3a942828e8684c3137413085428d2b169483446919e463ca4843468f8312064c72046899dfa383c760412382464a5203cd1eb057900fe01f80cf027a01e2343c60710ad1a0e13188688b2f0cb47c945198b2e166c28c466d814e45c2335d27524fd19a61e188c283db13740f646658b6212842f54287850e0dea331cf990c7d19761998dfe8cb3451c8a14657a28606dc7b884ba8cab36d47ea86cc8b030dfc80886bd0b021e72329c5ff093e3e1a326d0db1ef519267d9803909ba362a31fc7070d7a070c7bb8813097106ee0dd86408c7b003c5e64633841a0b4427b8631881e0a32248c37b2016401214cc2990922294407d8b388c5f04c4079462d9776149c5ec462b8a92069a23bcfb308ed186e0ff820b007111de2e48fc508ed02de05b89af020225b20b3c1670ce619bc7ac8f631ec9185e521852714dd18561bd86bd0d7e3e6439e90d68c27184c96480fd01f62cda309c9b9129604044bb45f581e61a2a2d4ce0b256239022cac9a50a9226a22afc5491809153e5e7855317a114e62a880c88a6b3d0c5f24529820248aa28bc39717ca298c0da89ca8a2b050c88242dd8ac60b72289c8cb18d514462a48c56855716c415541d58b4a075227ac19d039d131e0b09222883f107c31244b78c1e4aa20a7c607029d03be2e280ee8963126494041e183c24ae220dc031083512a60438d8e81f30dac07c441d883a3efa251cf9d1e1905be170816e88e71264403445ba48a49e220fd05724f5038e00f80e28837007483344198b4e444a20bc4b123cd0fde254809e87e7131c12943db80ba3e221ecc48508010f5e2ca87d28743043c084868a872f0e5c0db81c3145d0e5e87589988653148461341a787062d7c5a58329034e20fc4208397093e12e4384873d0ba216b41d0439796960ca41c18b5f034e32d45ac85ad10290ca65a58b61065212845a0849516960e5c5b0832909422d04162c4352599069e0d38b17058a2d2a1c1c60b07050b0e24982c287ab12847bf43838b423cbc1c143d387860f04278859909a64aec8658f9a87531abc188438387062d4c0d38b17169628240de862b0b7617640d381d112ea2c5c5a58a09037a11bc5938b35023203f4705844907ca0ed4667824709ed0e0e0d38b17169628240de8975164e18ac2378b35059b0edc80a41c7868a44cc8f541a7838e28241c18b4b16c20ea458285b3221e15444ba81b7034e0b345a043a986622d7c1668b411696443c2a8838316c2456c3aa870b071b128425b42cd859a2d4c2d183898c1e3da21c1d10f108220fc11542cda1120e0c41f8841071a12cc166860f071206b41b08390871b492c1c14389a54e39545af83830b822d2c2b38b5922e61d0c38584b9093e3e421c1c9751696071c50481b705aa39545af8b610b56183c1c484a116822d2c0e38a09036e183c9548b3501fa437a0e3c3830c1e2d2c72a81c716c212845a092a908e1071e41f8841038e0f4a1c1c3a907062a2c8f1838b8b9648fa1c1c841107e071c5b0838316be2d2c1c583310b662c121c1cb61169616ac1c541c7871a071c1af8e60838f0e0c0e390c911e50e36169860f06c20e321e9ca8b0a9a12748cb8b5287a3128441c43a99caa2d7a1d0d29f16b10e5e24f8329865225d21cac1bd00490e2e95383818aa2106a194c32916c22d2c72a838116bd0e2625c87051e4e14d21c0cf511f150ca65a58b61162e070c1948b5f16c247c4582900d23c90ca60e18f4f1f1508d611a81ec86330b5c39842c5838625d2161c02b21a10b061e19166857f183c85542b1853a3c7c1a342ad8a9231f2155c4cb0aa614220c3c189030d0a9e5ea810114650a96106918f2166191487942a184d207b214fce831c8604ec693429d856608da14dc1a106e50a462a48ac082bb05748a1428b89423e82143cf75062109fe2568277886a4402139c6e915961cc2138c0410b3242fa137c7570bd509668248546848303ec07f8a248193182c064422d89463c72115c361088a4322113c5210b5a3fb20ecc1d9044e03f40808972844f26d407d8b32844b05ec02b81788407017402c817c83fb19148de834683c703940ac41d78ac607262e086070bf9069e250885a833f151c204828a8333098c04d4195893232820c8d0b300c241d20c7c20b2145053e2b185fc8253181c16592be824b474c7b6908681e3159406340db878a18da068c0d10b5a316431285af172603441b8836f11ae227c06340d181a216ac0788b4501b631942d68c691826149c48681f715ba15243c18c6c81e316ac2d78b9b1dd616ac2d488e50b5e2e6c2d68c6911d20b7c0778233065a4a4c93e40ef89ae0f6c28b40db8b5616bc5cd85ad1e3631a2068c5ad0b5e16ac2d480d111ca2e6c63488e90ac231b406d85a3099a463c8b380610466080c78b8ffa81b716ac82940d784123baa068c5670b5a316205cc0350046045205bc0b1148a03ec59640b181fa) (ReplayFast.packedGroup 6 0x171c119832701c601c434583ab251920166218b51237e29a221bc4370f491ffe07281168fe30fec00947ed86061e523f4c55103de04923eecc2b0a962b0a3ecc561221d1ad625082d925361d3435a875082bb44f40ae84ba8faf153456247d394762efc86a89a48f9b1f3461247bf8f7e2df23e8c0a7093a05ea3e6c54918591efe2a48b808f7b070c25080248e07127438147bb8aa203ba2b7c56f018d1ede807832a8f6704a406347af8a9a2afa370c54d12a9037e303869501bd05a60b4847e842b170425685fe840b10b43d240f381e6036c01c40c188ae03042198431042a081401c444385c2110a35acf9909ce0bd2311c54b12a9180e48f8e65120d165615c890686c7069423642518106094206fc0df06be48a4238833b06c5157e39791f487070d7c914822a858b1b8459140df81be30042af80df1772300460382c50e861c2c5ff81eb234628d2186c2d1120d0b16791917316ee180c60140df81be0b145df81ab05bb15245e140df858a2f1406f8b0b03d646fc51140df858a2f145df86070b4e3cbc2f084951776288c1ce80d7131a2d94791862301bd0b1635a830d0c0e0e0c256849505ba0b121c1c5a10c0e3cbc3d7854923e206ac2ca8383181e496c5c047af8b6e30543ac8c0b22861ba431f89a48d6b497c186401b80361ad23d6c01b193502ce00d80b28d37006c34d469980361a622fac01b0be91a7600d869c8c93006c32443db80360f6a30dc01b0c3511de00d847680f3006c03c436380360d8a1d0c01b0741003600d800c87a7006c1e941c78036071a3d3c01b2065096600d8258815f006c057468b80361a2a3d2c01b251503c600d80f08457006c115469380361a4a00bc01b002d1e7600d92dc8f37006c86c4475803611d23cbc01b1ce91e5600d92388f1b006c864478980363bc23c1c01b250d041e00d81068ef3006c8324777803647ba181c01b06050b9600d82e48ee7006c7d94473803611ca3b3c01b24f91d6e00d91ea8e97006c87a4749803645aa3a3c01b20591cfe00d911a8e6f006c867473380364262384c01b20c1031e00d80c68073006c01c46e380363c82186c30d0c0e1c2461181eb0a921bfc371470980360c342e0818d0e1207ac2a486e3227648740a7472b93ce46fc53f41eb803617040c686071e5e164491381eb018d1c26591864da44a2692186c6070b4e178424a8f2f0b820c3432687010a5d19362e085a70c0e3cbc2f08495061a012c380864d0e121ba42a48c0f01be1652384c01b0b82063439d8f2322e61cdc25980c68c9b1524399430d9846305451d8c0b037a0c3424f8f870c9a1c240a1873d195a1caa39bc607196a46b45bf430d8c0e32d48d68c1f16fa16b418647338c0e3c2c3808a3e8e5f040407e89688e5b030c85a472b9e462df2393c1ab0a960e0a392d1f116f91c8e2a68a7e8e1b152c61547059846153456146ff8b161bfc2f0458b803644ec2b186070b1616340a785fb109206a48864703814e2bd40be83ef1c951c0630390810dff101403d46d18da20a462a682908dc7069c51f91bf18551b863ac8fe88dbf127440145d988be146a2afc1ab0abd14be2a48c2a80f7006c2b186070d0e44ec03d854120c6164c0a7451d8036133c1fe854704d20f5c0c8869887af006c85f815522020ff424a847501e2099c2a24321803642fc88083fd068641842a2431784c638f403e4043803642fc0ab804283e3030c2cf41b3837a268a061c01b209101c600d852e80db1adc8b640458036029c48382c9093a247c059817c8037006c022833b00d9011600d82d5008901b6955801a808b030c852807100da093c00d8045065e214c19a84191035030e038806d04a503060d9830680e7124c866406f83de42ca013c0f50009006e061804510e20304013877900360cb419c8853116a01bc3dd81b5062e413c1a888b90f224acc0ac406f8186011400d8339064222ac039806f08e106ce2ce845680e7030c0228339065a214c02288b510e21de42e088b9247e0d54452852122f2227a00dc321008a22ac0d983d7003601be02288b50b5a17443a1870b00e601bc44f81f1085a1e9c23643d7808a06cc45a881b0ef2489444b41b38186206c3bc804500e601bc2ea8ed508de214c44b926f01fe1a9c3779143113610d40d94321808a01cc0388321214a31142dc88a50a3a13541eb431385b216cc1aa90870ea21d4c2058f990d5e4004189444384124312190c4f900e601c428d855120ae110c3b991b5093e189c2a483208887415c03880730a3615448c88773236a244c24f8626883307bc7fe43d78a9222ca1b9c55b1fd50c86039807112561d1c491430d8f9a204c18b429f82224702061c0c310e201c4037806d008a42941eb83b5234e0dcc23884190f761de40da829f1c760c84429830d062d0dce438881b0186429402281f106420dcc429441982224aec2ce8304864301c40378321255e0d44022807300e20dec35f873d251a17442d688aa87af030436f81cf0bb24abc037807107ae009c3bc844308aa1064944444380de01b422146dfa34e01bc03685d90dbe225c22a8d4b1d221de236fc5d901ea030c852804510a616bc78745d980de01b4669877886e716bc2e8873b1f3201c403682d905ea1ffc80840c3905a030c0608f4d06e621c47a6807300e2011442988b906aa182c36f85d90b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfe03880df17620bfc2908a3b05b24a744d243838aaa11ac2d683828aab0b14368446b858a00ec42842c581c600ec16285270a4a2d4433485250fa50b1601d846b058a149429380710b9648fc5d285af0ba21cec7cc85250a4e01c45d282d1236e241a235c0e3058a00ec33485250a4e01c45d28a690b5e0b6494e89d0858b04bc01d82c50b5e0e0e07183c3222a03d443842c58a4a2052097c5250a4e00ec40240e381c604bc16285cb247e09b401d807101be0b441c186450a42308445388a316fa11ac2aa88128c8b309c17fc549183d0b1609780e300760b1460185210c663002162c12f01c600ec412852105a20bfc16246318202242a071c12f0a4a149c01d80e30c8a18c494c8b508c8b14942939299188518c62e5923f0a4a149c01d8071174a16bc2e8873b1f323fa48e980f503de01121c1d2a7070619148b040e3825e00ec31980e285ff230c1068630825f04bc10d8029025e225c09788af00e22222097c52500761f4c292803b00e20bfc014812f0b5e46c408089f10a9629c2097c029025d0bfe17f854b18952056038881491672e042a58a92915f389c7498101112d22268df8a10902b2eb42a58a9c900b205457347d3834e152c544456b825208da097d1bf1435038e2928527100900ee071856b24120b8401d80190412459410240e3a41215ac07187d30b4a126c2f08573025d1f4e904915901c715ac00780e300e21efc44e87d30a92139c444456b8ad6038c36847d381be1f4c61248a588263c8a071c0e3114a082407188a5241200648b282e1007608162d282049157013c12748a581c62274904812f241208c62b98694825f1714452820b03fe0b442d280710b960064077861b0eb61e5c19e82310b8a006406386e5025e47dc0e048a585a201c42e588a1851a0cf4027825481c7038c2b5c2c12411038e014889d0032107c29380710ad6474445080e321a6413c2a58c8891432ab44f78adf20da2bb244fc2791ff9227689492089137206c3cb48998a96069a44bcc050a962ada444cffd034d15561aa86910aaa3e8a442c019083d15562aa88739e461d1436186910842413c264881983123f9a3d3c5af05b245522fccf6b221604dc827423184621b922b5ca9b0a962e9a11ec23d048e0c9a17fcab70a4a2b32038d20900e20f0c17f43258636095217fc2ff00e220642e180190c0e0d8427b84f1248e1e9c2cd84d10f3615ec1ee81311bca17e4192436f86de15ac8c348719d5613da432c5531e55216e1088eea90af17242d18019216641d441e8af105ce1a4a42acaf1042600e2074c0e92511214e26884d303892146613854b157d20fe1e085a3003213c42cc8593107d210608492ba907b168c2678f96906f1e6c278482da56a06d40de89c8904b28f460191bf1649207e00c881d80721e6c40dc3bf09e11d2e27b83bf0e950bfe40c85cb00e248fc00c847107820f0c88a85c909ee13c41ee805d05fe07bc269879b038a04c46f2849f103a0c941a88fa3129a206c7839276903b04c42e483250e12443a15fd2a7001a0afa40dcbf70a4a2f1a40cc5cb00e21334557847090272fac2928bbe80e3204c03848158a963202409c12900320d84063480b9eae3e5a345c7a7049d185e168812a80e301c4292868b182a185c03885ad0a4a1a2c4d288078386205230bc0710a4a1a2c28c8bbe80e31a2c0388c8518e214645f5861713a11d76168826322c11a2e03885210a4e14645e08c171852185c4d3462d84c60d441a346179f161d0c38590dc8a330d64942450f885a11b2235cc250a4a3212003c435000d0fd612f8284865f0d94126c367018d0716089868a83831664287846c80e308cc038832f05aa093402981c480e308cc2e383990b960704038883707ea209423585510ace2074313849f0c2e11c2235c071038220941fa88370b8e08cc1cc80190a32146c904846b0c2f070c65a881d1f161d0c38582c309762cf42938b1e88d711ac20f881c87eb25a429389708383006420f82f10382201c2e382330732172c40d83f50a32146c235847108ce0cac1a88fa309420b0c31646158b56128492445dd8bba15ea1fac81b1f161ce479385cb0aa2189c8ad849f0c5a20f423841c185e2171c1198399003207044e985190a36166426c83f51f161d14361846b2412119c19583511f463cac1bd83790842062415c80d3052e18547bb81b50eba149c51c88a1113a185a3aec2b909b2166400c88ef11d6297c30bcfdb09360e84136845720463a5a30ac6170c2a268a30bcfa305e21284416446b893e11ac3ae46158a4e271a1fac8191016489440981c30466070428d89d30b3214642e383990932119c19583511e0e18540f780f501f6115c30b8e9705a200a20e0c233003215442b481c11e560d441738f470266031a0e0c23310820fd40e0881f08c63d1a40fc8191016070c1a8861501ea03ec40f861687eb08cc22f83f49083202c912881305ce10b42d28569003242146c480c6907f0f6c22b483d8466171c1cc82c2906f4a3c589482d905a149c16189a0905b0b0c4df48259642149c5a3481d9656149c5ab4071865a01c240dcbe10a4e2ef240ccc770a4e3072409cc090a4e3122405c9d70a4e26b2403cbc70a4e2fc2156c2ad01c50eae21783aa8d17042c01c43ab8b4a43dc81340e3a15e2ab2038cf39041e035c2d382e70032) (ReplayFast.packedGroup 6 0x11c2083c1070391009e0838017004e074401d85cb067a3a643b38871107e25ea083c10d002e009c01d85cb0ba61cec7cc8107067a07441d1800f0a9215aa083c1ef041a152450c8b03075e260a013c017004e07fc10b821109e6166c4338106842f005c09781ff861a009e01380288393005c0974027802e00ec2e58217004e15241c18b88804f0b448a287490b96085c2d283b9004e1cbc0f781ff0a922c0c7ee877905ae00d421b40278b96085c2e987391e4e0e8c0f7854916062eac5ce8ba51fba48cc16b84a108b62e5200bc027002e08ec11381c9007616bc2e687450d86145c0e8837b06a2335c3c886350d6e0b6a11dc0270051089e0e48027007616bc00b85cd0e761ba44cc8ab1044e28bc11d8bd101fa11241da854d1e6e2fb211dc0270392116415642278392005c013888f08d60ab20e4c027007616bc00b85cd0e763e640d38f6b005214348034027802e009c3018227047608241689145007616bc2e687450d86145c827837b06a207246298a7713ba03f440a423b844e05bc1048603004e0b448a285af002e145c817824b04760c1c07a904f102a29da301c2d104a2089e01d85af002e173439d8f990b96069c8e981ef0e5d009e1688017133200ec2d785cd0e763e641138a2f1ff2069c104828d012e19c428b8026844f005c01d85af0b9a1cec2e5822702de069c16c861f0e5d089e00b85cb042e2fb41688bf3044e09461048906844f172c0d383a305b207bc113401784a2005c904845984222102128c6030df600ec2e5833d002e0944160845884a3005c30186fb0c76172c19e803b08b22bc42e5833d0b5e173439d8f990792074474c853b105a474c41281ef04a2253231dc5cb067a00ec00b86030df616bc2e6873b08b23e640e88e9910a607bc31d44598232116470d463ba3a618ea37dc0170b96083400783a28b2b172c2ca46038b96005c2cac029042f083400782170745005e00b85cb087e11c21d1c2d10f19005e1d1920b0746005c2ca86030a9208242d789b3149206d400280f51029180e1d18f528b2b005c10483a31ea63c8c3a286c30a9226cc61c851b838616541bf43a3802e043428d86030a92113c82792190b4e0e8a301c10d0051146e156810d82de0bfa013c02702d9005e00b82ad005215242a591f9114a2b7a00bc03b0b5e17343a286c30e763e6400b8f530a922cc48e98f6b03de03d43019176802f00ec2d785cd0e8a1b0c39d8f990b960cf42d2810d002e152424c851b140a25c40da915f23322d5a28dc42d23a63dac0f780f501b6020c227837f0572095200bc10d0076152428d842d219600ec2d785cd0e8a1b0c39d8f990b960b443979145083e07fc00b8b570ef21eec348451b8a9216942e5833d0a35005e7b580f5002d146e12581ef1fd647a428d87d2821b00ec37d810d0b5e173439d8f990a922c4c7fc8a2a8df700ec21685af0b9a1cec7cc90cb114207bc0ff85491626220c37d80f509621de2450c5cb0e5f0b44450424b85a2092a186c20906190e0e58192251305085e10b83828abf1cbc2af89fc912f037c60448898a96253a086c5491329041e086810690e31d9c0da854b12a114ee8ee853a8ad7113c74c42518ad60942125c285051a3c7c1254853878613da286c1a70a1a3ff471381ef01ea05d2420d1090316214c0ba47678ece283a227c84121a63b745f041c18b260702074c44f01d1219606f8c249037134440d46c781121b1a258c43109611e26914878886830d141a040f9818a03e2428c5af0a051e76914879c87a7062c1e94795a4521e5200bc49b0c06029c10581ff02fa053400b44598a96116229ac5170a9221048698edd0a69210651589450386297a41fc1b716d51d9e50b81c3127118ee4fd8967036e2c4229dce891405146e1aa8b568a1b00ec53585d2879b02940c7416f8b9611c40b78209000a0b84025916505fb044c10242e384ea3f7a11dc59d05fa0b8a0b7d15702de0cb4025853a83970d54777416f84760cd431d8ff5033605bc0e5423b8b9611c42d3803b0b8a10b402582e1005244dc0ea86b709ae13640e280052382083c11d82430ece146c0ab85d3079a14347a286d10e8215ec00986d7076a0f9a29dcf39064f0b7c2e3832d04660c9c2d3813124061d9a171c4b105c5146e216851b0a1e33ac29d42e385c6071406d82e48e070ed438148258aa61a4240ac5d120221cec15c867123da0a32409c9d713060d544ca480583423f223e9cb5710ca2d423c6d2c31e3e0a123a4c0a1031d19160aa8555091a16748fb455582aa123a0a9c153018d072630392c50f1a0722222c36d08890e4e2cc88410f350ca60ab926c8537168c870412f825e2a6c2a48a9e825f152c2a68ba681c70b8479c80e305363d22071c2e11e7242b41a3400d8bba40f400683928077038c2aa812f00760ca442885ad042213cc2cd8f2d0c8a152c55d8955100e2a92322cc191786201c4d44555825e00ec07183290da104be01d80e3065204ba235c2110707041c279859b02190ca603882ff8a6208241688f1f058b22ac146412fa412038c09784990786445427b810b107d086e0a68783069a1d240bc40e3858a038c01d82ff164a14845918669058a086c17fc0e300760bfc1c185cb09360b442d290e100e2458478f833d0dc90bfe07183830cd20b1401d80710f7e0bfc01d83291841)) (q (ReplayFast.packedGroup 6 0x2a540ae8a9686e71f64336855b0c1e198434a82d306ea0dcc34586150f960cb45c3468b970a46fc50a455b8c1e198434a855b165e1854596455b8c1e1984802873b0dd21c442ad861524ca2c822adc2d3167e2c7c26183b70ab613b2330cf690b1e1634330466d8a9a401439d8f990b561a2c349869b1fd60b643d084e30e6210943369129158e1854564466d8c1e19b234dd1bf22522a52349c60f200a1cec3748a8514fe1854541866d084a10bc90f8a808d17183c802873913da27c44f189e10986486c30a842513d619b624a86610b1a1782330d11d220215447c0465f837a124231dc05d20a20452150c2ed054117fe17385ee8beb08cc26f45efa1623e5409545dd82020bec27591a88b9b1ab47cc84e723a50e3e930838f1dfd147696d851c85431374150416f805e05ba11ac4d90469171e2d2911e889b136c22645c5800a4b0a2cbc375105902de0ad80b6838f02440e34503954627dc547850312c514c613186cb192d0e3e1af825d1cc20e3c399450da536456c23bc3510aa24a82239c091012a1232228c5c30d990fde2a887de873308bc15040b18892114405880b7128108d6174823484371d6c24d803908aa086a1b2c2690ef10ce67eb8ac8865b04048a58e510b990c9e256924a8647158c434430186be075a0cfc263033d0bfe2e2879685bf1edc1a442afa16600ea128c19307ed09367e68200841f1e6c34d420183be420a0f1c2c9055e104414441c98b3617d20a9c3fd092a42fc24685990bde4472089c1c904a1012e63a8a6d037a2fba002c00500960b7c1938eea81af1274336400581ae47c406b925f0009035e0a985a700960b8416f80d710b63bac100820f0d3a044c2cb80c30cd5044e02582df1dd6083c10085a705c21a741968f930b92216c06b81131016078c1d88693092a004c2f0411385be012c775820f0402169c170869d065a3e4c06b81130186136c3ff813108ee09341a442df80960014163c5c1088a0634063429da276031a133c2b9235d08ee22a84f6846f08dc14e823a84b341dc7f785fe8383068c2ff415383820cd406b8152841347ec8b841c58b8e08cc1cc41c18382082416f81c500963ce4100861f0b920c8c1b280c6838b08240e081c5040247049048ef50225091e0788542846308e42bd403180620f2c94b421180720ffc12c4209866a054a0e2c1c11e7103ce0e180f283830cd4196815382a6005a0d2c2430d0d054e38080048227012c0898473038903ce0da89ec81c71ff47ed40758a1a07040e18a64800b001403a82fe800b18ec118807505c2012c071800501e608448598af102a503ce0718339066a03cc28a41538562187c3454005848e014400240f3866a038c17081a500960ce410483010402083c12185dd08e2006c37184030a82151426d80c304ce054c07942098096001431d916502260e8c13485d70389078e89a861f03c507064cd850d146101d619a82e1034a012c2d3807504120b4429882c7000a0a3412e804f00ae093c06391f70381187e062826b04e901d631d80e306720cd4170861f002e01d4335463b81c60ce4238461f81c60ce423882e103a90b1e12f82c68c073c4c64942c784120b8419a82e3058e0a1227fc49f0aa21b720d2c6b7057a06941a44305a2fa2f22172c2e5129504f609e830519bd0a7e0a8849708760ffc24740e381c60a7c27f45fd8a9232321d6c3ad0a8116a627e84fb1d8916562a48c6a875316cc2f483a90ea515ae6148c2f0a42219228ac0170cd514360db81b517cd0c364ea83098a9a2582172c9cd037a266a071c04b1f5e13fc172833505c2038c79c83090596080418682b104a50c362e2830c836706cc4c642e59f5e0b9427fcecf08e10b9679c820f04020b941078473877a1fc434a446b932212844c9445b905a265a1c9c39313b511662a689d4801b183c16a800d0bc111361fd854687eb152c64641c183820fd221bc54913a90cd672a83350c1e11c42d38875238104f62d4813d0276379a1f6c57b056e41741f680c687eb388c21b803883ab13540ea4305a56233d215fc2bf110d0b9617283048773126420a43af875e13f427f8ef6875f3afc27d8ec2808f011c69584fb1a650e8e2a18545012a030a15fcd9f057d011e27e80468727152c4b0430980a6020c0898308861b169c02582e123820c342cd84d709b20c160e2830487071524641430d889a167a183c66102810b6e0c583c307250b1635c85ce84a305d40c583c3093249748b8805900364b64054424b81be2caa120c2d104660b1211dc2b50bf9089e8a1845101ea1c0a0a3c093011e051c1444217884e486a0ffcf870a2a3b320e4c3c300e505be01b82d10c360fd2086c54912e1041e0db8aaa80eb13340ea4027927609044c740178076005c0138b71130e174c3a286c30b9601d40838a9f021a28740da837f02de08445b88987143a06d40e882791d0105be00b802716e2261c0868a1d036a00ec2e5833d03a23a62086c59500e9041e106800f05fe0e8a03ac017025e005c0138b71130e041c50e807502de2eb42d68807173d01d6013801716e2261c01d81b505a2174c3a1865f0b960cf40d380fb023a05040f7807504a9041e1688251002e009c5b88987034e2e7c01d85d30e8a1b0c3a1870b244a070c7bb8b8d06a20ee45da84bb172e11cc91740278b96009c08382111082) (ReplayFast.packedGroup 6 0x1254201903e8bf723b401c82190e95177e24a880285770aec25d4197832e073a1b8c5a10c0a3cba175c2eb06e115be57885a3099e15ba2c6caf1252220722c5d117220515d6267911c8ae72c4c0e189708adf0b9c27884f300c21a722b5c8650942302a2adc3bf078e1dca17ec10b05f9150e7ad816c8a6329d40808c508a1b31340808a7283332b4408089f481430b9c858910704c60d9c12384db029a030c30d80a10331140e05c84b0845f2b8c4b081b713e9016e24d810f00b64aea0f6c2e9045e077c0f481ec89ff1c4c27644e3a1961de2255c2e72161129e02c80a888ef0b9c1b490b082df05bc01c440781520ee21ccc2e707310dc621c862e86c30d841b780c68633170c1b7814f06e2031a062c0c50ae10b8e3038563029e17ec0d480c682f7038c0bd80a7113a005c159c2d102c505ee071849d113a005c2e580050566006429385210f5e135491a85611d7a0c6413485d7080e0cf40a5817b02fa066c0288783123a080c2bc82548567038c23b889d0836001424e80170b960cf465784711e5e41c421685730dca432c2eb827305660b8a23bc89d002e038c1b2c6070b163cba171c41b0eb60d94171436b843a077482642a787f600e20a9c2a7093a054c8e5836a82a705440a9446b821e177a1e6c6e303e10e762eb854304d200e218cc56f06310dae1fe88088633150c180c0b5018d0a9e24e83fd19520544322904084e712ac3c142458d66071e27f874c81c700140714187876a13b20aecf030a0a3b22071c0e30a4e138406f8301002e05742b0809d0602005c26a911d01c6149c4e9821f073a09142d78723030e1f5c16c83551e960a1c35681bd1f32475455d4187948628dc2b58a3882bb0c04071815d0a42149c00c8017164a30a45bf8355030e303435a8c16830f0c843d7415d8a42149c5e040f7838e0d2a071c301002e038c07b86070a620db40c340f781c60c0400b84e106d603dc2d2849902ba02745d885cf0e721d1479386c3060a0d4415382731ede188415c812b03de3fac50a8a210cca286a139c0e306d603dc270830102ba0a9c00b85a509320c141a8809d1762173c39d8f99063209cc5ba43198e9a12848508a271ff211aa153c301002e169424c830506a202745d885cf0e763e641538621057204ac0f78feb05f6285c07d8980860b098c22692a121620d2c2ba81c6854f005c5b582738b7e3faa0aec0171612173c39c87451e4e1b0c131809d028e11340ae8b4f163628340de837d06fe1d6c15c80a502c5057600b8263089a1b0c0ae82730a06197c0de837d06a20dfc1a582b9038d09ce00b8b0f0a1a2be20aec4a7162103de1b5830101c6005c2708263013a051c2268bb10b9e1cec39c87430e8a3c9c38586c302ba03dc3658cb31fd60a9c0f7822d833217bc052875a81ef0c045d885cf0e861c2c39c8f270e763e64136822d01ee09cc32f91bf037a12ec18242738e723c9c1398a4523fa284a139c7391e4e1cec37a8301002e09cc250842708f6166c1fb42738d161f143e38a57210e34142ac887281ef173c3a286c30e721aac793873b0dd23e6413980f70bba2e1c45f8c3b210e442c264915f242215642ab86a084e7173c39d8a1714a629845238feb0986109c2758272845b005c11683190942456c23b874c8633138c5e5415d8dea1ba41808017013a2ec413184e102ba2d3c5a28b1b167228345ae842706fa130c18c415d8d86005c131844d028e02740ae84a70a060df41e6875a8a0727e48fe8a00894f09b459d882b105e2c045a490871a0a13248af85590aae129c7f3415d96222c34587815d13f5138e5b587a114510dae18080e30d9a005a19cd08709fe341214ec26305c508b65e48b690f42289a071c301002e038c0ddc6070dfd061e1b5829c81c71634071854d0a05038e19c83010b1a153434983010b9e1d14361855b0e861c2c39c86ab1e4e1cec7cc869b0cda32cc7f582d901ee012427181f30c3a0c540c3910b1a0a13241aa915f210e197c0c98421052e034c071418795521fbc555915b097610ac11686b50546061c0dd469b9532278c5488601152d156e53d855b13c11a4e24c8017024210bc1eb466d93ca27b44f589e10ad70d5435a455b94fa472454244ab84d21e5219cc56b060216342e787450d861d0c385873b0dea1ba42a6866d0ab60ce45538ac9239227a219cc72b06720d542554339876e499425583390cbe27aa336c301002e1254330c121086a0f5a2c6c5ab0b5e19b22b5c54d0d362a3a180c005060200ec00c8373060215ac270852701bd15ae89483010076149c2e584e10b1a1f642b5458d860200ec00c858d0a4e3e2c39d87430a9a139c7cc86e90dea1c2c2ad91d314fd1636307858c860300142a4912906021ae433085d30e763e6437d8693200e3daa37dca4d200e3fa2366c49502420c82365ca21065a2e422c6c49507fa3da42c7858d0912425c88e81a301e11ae618081a70cc3367c1b9c2d304c6058c22680a50fd90c0689483730cc20c042a686b913e50c061b983010a9a1a6e34d89f68cc3069c18086608d7346fc567469ba37e2b4a336c54d154519862a68a8e86e715240028373034e19b4802873b1f321984349d1bf22522e32336c373143a069c802873b1f3219867b59129200d0fde8ad83f722c50c861fe807d062e16641904373800a0dca2adc9e31532))) (q (q (ReplayFast.packedGroup 6 0xff412f825684d745bc28a425f890a17842d3802a84af03bc0b783fd092a47341038265012612bc06342078d3609aa0b7c4950bc2163c24a85550e8e1eb42bd40ef84be125407785e1217602b40a3864502de11cc1688591028e0d1c384857a81df125412f86450bb6181c09084e9014a0e3c0ab85090e6e0a14077881b040d03be2ed825f092a181c09084e90c8a05bc23a80a7014a0e3c241815704ae1e942b480ef0eb5095e00285090bb6097c24a8607024213a4322816f0e6e0a14052838f02ae1b34650861b0e6e0a14307860708ea21fc24f825706a20d1c2cd840f08be496212bc1ef002e0a6c3ca8603094620e43a88b4d04ae2e82284c25f092a181c090864508e70974063438fa12e1674963869884bf0b441c783f9012a186c1468285014a097c01c438f82de0fe42428033003e0bbc3ce91f70e7e0d320b7c49508e60e3c24a91b308e612242c7843b09d202940b744e9892a1914838835d018d0e3e190800500550cfe46d85e8819b03f407d8afc8197032c0668e8c867b109c1fb431980ae03940b98114821b0c6434381a7021a0c6434381a70c66222218cc33d23e20c644bb433d85aa0cfc4bb82d106790cfe0bd801712e201ee37d807a867b1c9c4a743198ed6107c4b985ad00e2173c3a286c305aa259c3b58319034e0ae41bf853b0a9225c494c888884630d441aa84ab12c9072e26a81c5039613cc0bd89708397259c3b5841f12f207144b285cb067a48d426a856113a6467c11885db071e072c19f84e8871f1dac038803b12ca107c4bc87d912ce02743cd853b209d0b1e13f876b0642253c2a6851d12e1089e2138226858b16b41628508804700dc011821c833f067c16387cb17950b1e0cf87c5058e291c1ba838f000a2cbc4d881d1023203ec36742c7833e0dc41638ac9033e03242a88005165e310415287b6871f0e3c6208539110a30ea29cc2c715922ffc2918538871f1eec1c78bca8f970b1c15f8ac8871f067c1c787c5a3e22e1a1c7c38f000a2cbc1638ac9024a139c29cc63318710e3e0cf82c70a722b220cfcc3f0f8a067c0bd8c38833f30fc3e28b87058e2b240028b2f0fa63fac0f7819f071e30fc3e98005165e1f145c38feb03de3e7c00b438f8f960e3c61c47d3858e2b2410682ae8f9730fc3e2817a871f0b1c564820d0f8a30fc1638ac9033e0e3c00b47c58f8a0b1c56486331cb51f161638ac911820cbe19784aa858f0b1c5e587bb9182003444e8c3e858f1eec5c38005165e0b1c620854d0a9630e461e86ffa1661fa437f42c791820b1a3ddc54b187a153461c88c10add0fbe24b83ee8f6f04940f786171cb5060e0c182b504611ebe74581588f13007c177910701511df60028114836706cc49e45fd800a04622afc3b515e9150e929923e87df054413183ee8a1b001459844d780e21d3222dc15300510f8e1f181ce87eb157c4cf8a3501f62c721eac4d708b50c0e2138101202d099e0de86c30cee0dfc1338f8485370f54181800516b6143414d8bf514e631e40de83f50a86313446182d1041a0ed414680971ece161c4854543990631e43be8c910a8617f23becc79060629cc1ea8c4d07ea0a6c5fa800516b614342a48c8d08ee2ebc3d087d50d4e0ae433a8163012e3e122a1c3f507aa31341818a7305362fd449082630642319c2508395175e0b9c1be91070dfa495a1eac3d50cd20fd21eacc8307ea126414d902f192216945fa830314e6248463c81bd0a923234190830518ce0d441ea43f5800a2d6c577829b17ea0c0c53983f50a1a150c3b3c27b02da1b6e33986751eb21b043b382fa8a870c0c539829b17ea06d44ec43f595de1ebc57783c30a9641d464643ef8db6328a060c49b02220302181c30315de48fc3d743838efa47fc2a243038eba1eea14dc29b12420c0a14dd10f05360b4c3078383191a098c2b2878887070a6c319838286bb0974144421182ae084214dd12905350be607d8ff9036e150a14dc7b715de0fd48908c83053614346268c790a322ebc490822b192216cc28e8c6705f212847b0875307de162a17cc42705b23d64375835d05f23f8c223425b84b64a6a14dc49d15de0a6c3d747bb991a152491f8c828f6f00145ad47af8a9a320a3cdc20324691e562da85b1176d1e4650f8101171d1e3621381011c211e0e00281a680db1254036912c8abb112c1e543578a9a253a151c2a308420d5c2f2855c82cf06dc25081668ecf09e41bf474b878e020492147499e36005a399c5dd2179067e267819f01011cbe2d9831118e63de2395c2d906aa329a389c0ff0c7e1c0e7cc86e90e0517763748f990bb91c0e17b858721f51c0623b835a8dff440c37dc40320e90afe19d82be8d971fa4064421986a212aa006c33b0b420032103c219040e00e235ac75b069d165e60a81c3177d135e95a8597036e2f8a263c6b50d722abc8ac84c70b32135c26c84e28d73227400b46b5838a05ea350c00506791a6e85c8ffe840702d49298093093a031c91f814b04061a4a1efc5a11e5d065e0cb83df07ca343a349c1dd000a087203ed1070b3601f21adc5a30642133c34182631de611343ca875b056e441c13a829d1e4a0d6a1fbc73b0e721bd479383f6880b10142f043e3833606747aa4117803a00b408b41979d420f8c686417f82fe065c0be468b8a9a113a336d2cb12c1197e03886b28c5f) (ReplayFast.packedGroup 6 0x22a4432837300764014059884318022a1c2c880eb0e723c9c4328f9d08f60d449178c0a816721944548059177e0dcc01d90050e763e6419a8b2301662df47b591290eb103ae12e8c1480b302cc45480df06ea0aac6118017013a098c15b829d220e09d42b282c904ca091c130812b00b216642c984db0e5a08440759266856f0dd405982ab1846005c4328b7d0b360b8485a8b230aa216fc09242ab81660aac5be42b58ad60e520f1c2e119424a8c0f1829c85573284432800505a203245918551024a07bc152c411051902ce8f882e718460a9431680b2854b219461185ab00e2173c059873b0e720d4437a8f272316050c60a8c2110ca0084605856b08fa14b48ad425d893e33742b540b380e2219426b80b3177e305424f88650b5615ac66e8a3b037a431a059c60f05a60d648e3892507220974059427f84e22d3444e820284e309fc10142278dd21bd4113420384062d24138809d034909c60d38f1504062d2400781a48407080c1388b470a462c82138c6330349080e27c8b1104062d3c1388b4d1ca61ce479382a51602421c2a881a5002e1a0c0bd8b46854b13e41388203169a394c3a08717169e069415281a70aa6152415586b3168e087c1a892990042172402a42a589f209c41018b4d1ca61d1436187391e4e2d3c2d88b11034a09b4415882f054a197c7ce90c706f2155c2ac8818854b08640d24271840606942d0860b0bc2032416882a5168e15240d3820d8822058a101c83104062d1c1b0820c840720c40d282030b6e3284315814f829e078c171420d840616dc30381a509f223b411b820d11860b4474b4203969a0694418820325322d1c138817a84072d340d28831056a2d1c1018831169a0d8400b42b581c609c61b785c30a920b8c0d34203a5321c020d2c271034a1bec0788b4d23e22c0415a8b1104e2069485984cf03562d3c82c85410406154429d840a856b03c45a6827f90620032135c5b90c16473c1e741a5968e153454240f1950a0ad4138826b04fe133c5a48563064611442eb8f1f07ba13cc0d280f084d72a1415a826b20ea09c213fca8504fe0ad62a68b4684ff20c420f826b22cd09c644c8a8484d72a1444c83b5169e16ac1e1816f1f4a3422132c2c906b9097e40d85fa84b70f7479a90fe84af0cb40cf4231804e27ea107cea51d460f8468a41c7883244220abc0210801043600280b1821a00c64bc81c712d6083c4b8896f12d202c44bb80310b561744267833d12da055c2ba40b1841e25c42d1876b016216ec40d84cf03222bc43cb41c788de25dc01881c712e2072e267879882af15444bb843502ae069c2b089730a4a18e424f910082af14ac01840b1821a25e40588157039625c20abc1a7046225b43058156846325bc250823112e2459c4b9874f246502c64b5810d12f225bc1da80b112da07fe2508f728163182c118815712e100c64b781a7046225c40ff896b021a25e44bb923f0b56174439d86e90a96253c46183b5078e00c405841ff821a25e40d3842d222a0f0c24c846f01ea459c4bb923f12e616ac01d85d1126e154c39d87430c7219c438584a112da07fc25b89668463043410789788397071c4bb810d039625e2107c1c712ee083c24c81ca841f071c6508976839725ac4b78969076e16ec4b591f122d225944b3835504b625b4163862a838f18ac1ab81c7021a25e20e3c89d12ce08c40e5874d038e25b4250896e839714840e541c7913a172c4b38231038e083a0e5c1cb12e5083e4bb896704621aca029d03900a613da0c1d1db0305055628c8bb28243001459440efa38613ca02ac2e705bd008e3c88b06804303bc002825f0062055401082e7226a008c242802a8047097c0188021004603bc0aa82e70c3e1254303812100aa116c20a8579018e19fc02c928310fd055624a80230c0e048407781550b1a182c30785148063001402a80ef0046116c018801280ab015421784950046181c09083bd07860f5c1e280050eb60b0c8fb80ef0c1e055401c860b018e0994107405584be015424a802304ae1914303812101de05542c6860b0c1e031c107c87f0a29015624a80230c0e048407781550b1a015431783cb068a0e9c10740558c6a008403080552172093a12bc00501de008c0aa84950c0e04842c6860b0c1e0fe4018802b00420f6412b913484bf125401186070cc1083e01180ef0c1e182c2ed826a82ab00cc19440f1875e1a22018c0230c0e183c2ed80ef005612540908435095e0ff41fc83d90eb644dc2e482bc804703bc22d8155092a4204077803107fa03c40b78693004643dc107425785ce1452018c25f0062055407784952102055c01183d904ae07760ee8206806303bc0ab803102aa12548408023041e169489490f7080e0eac0f087770b76145212fc15501de12548408157004600ac161820fa47a129c20a4157892a42ea0aac49502aa168c27984f7252216642cd859309a64a5410781570806425a0b7c27f0a3905560b780f104bd00c624a80308247118c84540f1892a0ff409182710a8a0554078425f892a097c0948417018e00c600e88230061097e12f849502420ad41658645018d0ad6077816f0052125412f81210af60adc1c780c7056a093c33f8e9708290e3e0aa91df0aa90ade24a8709056e12340aa80c684bf05bc24a90810056121412bc5e10b220d320b7c49502de)) (q (ReplayFast.packedGroup 6 0x90600282028417481c0f4c1c9112208143f088ff215219bc7b1802103d22382102d2530482249c47f802111c20814406820b10d6021c04582e7049a24c4250826309560e0c0538dba8483494c102824110190936929820b041221aa0f4c089011a427c87781e9119d082e92988ff040a2034929820b124e09062a49299121d082e92981c911220fbc47081e506ca24c2102d2530a9a48fc48742018e261e120f2c355011202348779003253501e67768e9506ee3b8202dc0ff033d001e0a8829f085e016c003807883bf03f405841c9804207240ef87a3039200840ef88e1000a21140c788cf03ca06dc8ac87e083cb00840e481df11c20014422818f119e072401081df11c207940f4d02f12610796044808d1d39077e00281df03ca07a4237877e83d307940f4808d0112080423e90ef093e11bc2dd8f9111a5080630685a101121bf433b81fd08de3cbc3e041e988de20820f2d0ed03ca02c407e86df0f6107960468089213e1bdc37590ed0c1a168492881011e5e1d7a0efc60d0b42021c41387850662216417c8f2f0f8d072601088ff11aa0cd42378271033e1e2c0c7c0ff21d905fe2a587da82fb070c25d407d84c60c5c03e88050a8905ce0768468826742a43d8412380262ca2088ca4117062f1461783951835020e091849b0106029c0be4083824610b402d8109022211548ac846f247e051c04180370fa22bd427a82a70055048e168812302e602e41449159003e210c30586a1021e042404880390b4a0d1493982b10dc9048e8ac849b014e05fa060c6a103a23a6403a80e3089d02e6809828c810700e43ad92c680ab033c0698d48803f026c04180550cd20b9c00f85c9085a16946c581df049a0ec457a409b8106015433482e7003e172421685a504020014281408380aa082c17380b9005a026c04185a505ce126402a842d0d2a1a3400f9175050614248b8409b85ce362c2e480b9046604c4195802d0392026c0d0802d056d02e624c82e70b4a0814838914480ab090402a409b8b9204c417583430655015617380550cd2007c16882850b9210b42d28d8b03d212c426f4055831e19a4173801f0b9210b42d28d8b017201540f285f480ab02e41738d8b0cd2007c060805505ce362c05c84d907b9015602a85c905ce0cac6c592ad017219a400f842d0b4a143c22981a90bc20e142f980c1006607a404d8285055248143be40c18482137a05cc5a505ce17248bf8455000a2bd405c40839b160e84181405588aa020c098805520f6045402b828d0266397c39b405585ce04c400f85c90b4a0c747f780550926048c8bf815681070b9c060810f2146020c18c834d06920a0419242a7812a0a9a0c7c057031d007e173842d1b16075426e84db061e185c913910708ee098c255827507ba007c01c82e51bc9007e00f806121ee4aec0ac432384fe02c429d81b713f50c3e2e480051b16136c21685a5244e441c13180e506320f6c04d42e584c61b341c1407580ea0b92181c4550bf90b7e2d1855b09de1a72104c15f06c1033696a80cd142603fc4fc41618a060822083c70721b903ce079893512a606f44ad40f381e6041c4f240c182c20302169d12905930f0c83a8016808b46a407a804503de4b42163c0710b9d0b0e03885d2857b008424c850302260f0c10442af8cd211c20d9c2af135206cc00280b1057a25f42288012857b001415789a90366016485981ef01620af47fe89aa857b0abc4d481b300b20af41989075099e182c18787d905aa0cec81c83f2857b0abc4d481b300b206ac4d6898d000a47c405886ff12f906ce37081b3131a0af444e89aa857b06cc15f898c8367001437082bd1356138406f82af135202744d384c3135a0abc4d4809d134e16c413180b106ea494c0ca8021127a267c1fa81191342268c0d981d1060612844be8e0905ce0e0c25542bd85860af40f782af1352153430b895485870abc4d48521134e027437042bd89c2037c4d682af13521dec802873b1f320014058854d1fd6255417a897d04c60b5c13a82b790fe031a157c2af056b152402c42af8c66188a155c21906f5083e76980b0832f065c107429da232116a139c6591ed509ae2b0826a84c303f432b425d874a1572123c4dd073108e601683ec83fb03ec41940eb8b5e0d4c1aa81ef01d5004e059805923e2147c02c80b3042247c41738247099a134491f802109ee4a440ab88c30026090c11c92ad201e3d22009c01303fa15ea123c4f100b1084641e92db099e0b9c2d18e3f10aa13ca075c2af0c4102ce02c8543142202cc85984cf20ea07bc1da80210f322de43c68b76816718cc45940598166300402c8bbf066a2c8c075833116fa084493789a484231a9c37780eb00b22efc19a80b318021b7c01087592286302a075cc2300b22efc19a8b2301661934600405981663004432805916fa0b9c01080eb18160844611847b0255084602c8724825701c480240eb804215ac60a4059982a0164010856a80b3219402c8abd0ec609e40029269164502ce4329129177e02cc5be812b147603ac0128597134904ae60a802101662df48948bbf056a2192059c0b323e2308a059c05922522efc43288a90b5601c480287390e863c9c3858021181630548ad856b0aa217ac36885d706a212ec0d681bd147611ac139405980b22efc05982bf184502ce02c8bbf0c1e) (ReplayFast.packedGroup 6 0x39aa0a6c0850392030c1348039021247ec04281c904d200e407280a306ea01bc2e58089010e1b1c6c8853f155e1a82061c2d90b0a07240428171040a080425480e5018600e4884814d03d108160e48085011202340458e6d0a8e0394061420183920214204808103d2053401c8109015107a6100806e82e30b642c2849900de02140ba817103d2102400d814d040305ec42f41e9811a022c75882f31c2505c6043808b1b560bcc001414d80de01c40e4808500660a8426e8235073a087c19b8551058901e60ad87391e4e3e640e4808505ee03d40ba80790b3210cc371839d04d2154412381c9014601bc0bd885f210e212448a407982b63e64051806f05ee03d40ba80850932058c0e483750b96115c0f4826900720804204807900c60bac3504063810a07241348039081201e4051806f011a05c41a1814d00c608140388ee91e0a0ddc7534079814602240468e7102e20d0c0a6806300f1080604281c91f3201bc0f285a50112023404382011b8e364429e853f068637342cf8dc308c237242f28aaf02f6171c48a4201810a07247cc806f03ca16940468087040a01c4100859f0a7e375a102c0a306ea01bc2e586a08403164c55741e982b612647cc82f701ea115c2078087011a022c6dc8f9905ee03d487441e58b3a0b5c17b80f50962036c3ad41638146056c3a286c31f3207240428263089a08b40e48695010a0c8424c80a300de098c1ba808d011607bc17d82f501ea0b5c88390b104ea0d441bd8379035a0ae448f81630da6403c22b84090a8a392403e85510be204dc32f87a8832b0224046847f11b1056e33881c901460dd40378085031e056c1908195118a001494c835b10421f0403890a904ad06560ad818f0e8a1b0c45d82810dea3e64044808d03d207bc24382f482b7063c37a8671039201bc044808d010e022c84f81e5032a2364002815b2182098c0bd87c700e2029c6de41e9839201bc05185ff02f507960c7808d01121bd484f8671010e4a640ca820521821f1a0cac24d0391063e0ca81e5000a023404486f5213e19c4051806f0b96021c91f818f2152430413f41e5832a19c4051806f0b96067c854923f0f8106560f481e503d215340ca808d01121bd484f87f90ce2072404390c102a61eaa0f4c6f501120234462909f004223620f2c54d0fed07260f28549039107960f281c98112072449680a300de0dd400b812b0e761bd40468021193223e20f2c06f00760794390873d0ba5079603780a306ea005c0e481e5066e022404681e9098215f42c18585058e1cec7cc86f50402463c0f7847f05ea0084102c005104d0806044808d0042236484f8aaf118907a603780a306ea005c0e481e5066e023404585370aa207a448a82010e7604aa100c089011a1bd401088d921de23ba0f4c06f01460dd43a441e580de028c046808b0b5a3c2416389150e76152c338881112064a6485487e4839301bc0518375038f082400b41699f162452051c169014505ae42f91d3106905a644e806e82cb407c0ab415b81120234410909f104d028e0ad888d0a92220405187b9253200a20adc87d01461ee4037815b110205ec2a687ef05ce11441f790b1112a21ec1a884a109ad056e03780a307161ee2051c06f000a205c051802110f6449c43b849902b61fbc0b2888d08a222542a6812b11021cec1e184cf1f3221f472b83f682cb056c2a587ee82b7001440b802110f6449c43b801f0147001440b815b00de038c00b884f1102133c8df81c710ed01be03781c90eea001440b80a303d205943398f591ff247c4427416580de07243ba8005102e021c05180fb011205aa037c16900de05940cac0050fcd059603781690eca01bc0b480a303d2022404381b501f605943398f591ff247c43f5406f800a028c0f4819501621e2c85491f10ce61dbc7ac854b0a9a474c3cf806f0f25065600280a3040a06d40ca827f107604ca0cac0a3036a07a4044808701f6059433986751eb21b047fc82fb032a09e49264195a3e221720bfc54d00b1028e10280a30f6a47c40f440a3840a00143d881950f8205a43d58089011a028c13c91d30d3e3d8c2a6909f0a961f3c3e3816f0fb5028e10281690f5600143d882d9010e022c05181ef03ee1f3c859817e831f00843e3416983d207943028695000a082c10281c901120234043818f104e205c3d8827f0502109c0de8168831f07a40f286050b6e001410585a1040a0724044808d0116063c0e88119040222ec0cf88770efe42a40de80fb0cde37a46fd8e071ec60d0413192628403449c46a820110f5063e10582050f8e1f040c7875e83cb079410581e904be09c4237819e84e323540e4887d01120234043842702d206d43c5425f840a1f240f2c20b040a0724044808d04e21ee43f287c721de079437e87b50d860b9c12f87db21620d447bb875e84bf072410287b904161f1c0f287b50112023487786f90e3607a42d080850116152478487cf066e13347cb825e84e3072410581e901120234043827111ce22540de8169084e11bc4694271800a082c044808d04e242a43378f6321de0a0c46e85490c662362141c20b000a02240468271215219bc7b190ef104e19d436081bd032a22ec080922b055621620cac19503d109c610581c90112023440b887b21de1bf433b827085030014410427183fa1dd2126c0850641)))) (q (q (q (ReplayFast.packedGroup 6 0x186201bc05323e22bc4305857b006e350c129833b10360f7465a841b006e168c3058af10af647c46a1824f10360f74266821305fd00de30585bd006e182c8f885bd01da41d4278859b0b3218cc27b81dd0baa11b435b834c806f2bc4076803725b6133c0c885d50b46226a01bcaf101da175419d860b076a47c4002857b0c66031401b828f0ada15c40f784ef1eaa0564039846d01d206dc0e48ae90ec2083c3c040c5839e0f8c06240ed8c16094c0c18254806f182c2bd8037017a06dc06240378c1616ec8f885a3006e3eec35b813508ba03b411c8dbf0b3d00de1e185bb25220efc319840f15e200142368599087203a42798855103e00a404887c3006e04f47158df51c6210746f3402b8042055c015917f0b8247fa059c0b315f506ae272863082bb466c7fc40ef8b520572036c0ef179a01b443c81ab17a605ec1b785c305c63a6a0d5c1cb00d903be03680ef03962f4a077c07b038d01b60778bcf00da2f4c0d5921303ae133c00290b315e2084c2788b0d03c614945dc41e383de21e47f582df16cd075e90b81ab833e2f540d584a100422f220d5c06d17a603bc5ea8fa30c4e0d442a892a10a9d01b60778bcf17aa16c40cf806d03560e0406441ab800a06ac0f78b0d154e07dc2a58bcd21662f42036d1f101de2f540cf849f09422f242dd806c835706ac5e681d703562f342dd8af10b4621e426781911135075e5e88633242906ae0eb817b17a615245e881ab0a9a2a9c0f481e3161907a60778bcf0986075c5b3817b17a615245e881ab17aa153455385b5033e474c34f8f272436109406481030aa244042f384a11791075e74d81d723e22f4a0ebc4e124260b0c39c8f27033e03bc5e78451095600845ea83510cca2f22077c87903ae2f4491a8ebd09aa02741348aa70a9a2f342d1901f01de0bfa0ebd2150a9218f20e5d1f1131e072c0e48bcc839706ac74d41c98b6e3d34002860b252206dc0168019063e096408d83e3027906de2db860b083e163412d84390f6612cc1b192c482b301ec00283d3057901fe03f8c7681f318242e0924b1eba0d7c193802901f212cc0ac91f30f5d000e0019054832b000c439418f8006190205dc003017505ce001861082e3000c7de416b80061b620b4c0030c85058e001864682b7000c7ed414d80061cd2099c01f08e103ce34580f282572aa44ac8ad4823b213411f85670bb232d2061c5b722d240bc06140f181e206dc0da8bd681e326440de89bc818716dc30285490356001406181a68197152c63540c398b62f6c6198713138102260448c308147471456b854b18c10236563854d1861022e52c91bf186502268df8a54810f153459e4085982600145a289c5010a31bc0458bdf010e297404485d30e763e647fc808c8113022c5ef808518de00ec29287d918d1021e0458bdf010e028c0f7808918ca153456e82cf120d028e0428c6f01162f7c0028b451ffa023628c8b9a8117021c0428c6f000a27145a28c5f0116126c04681ef1ffa2e6c03885d3023a3f7439d80f50b0a1c4447e83b509da0f0c632408d81123194293854d0ba62b743a286c30a35022e62f81c314ba03ec4288581173601c42e9811d0e8a07bc13c826715b902263a582db2211021e0428c6f000a27145a29225186d02164e285bb000a2d148b48bdf18be11bc61b8081820e01e607f870280e70c6c7f7902502e501be6988d630a0a35a202ac0551336018e307869508e1015602a89db086e0abc1c9805580aa150c4ea806304c60c22031c05524420c3202ac063137212642d2802113860dd402a89610396116202ac09d23320c1414d89df06a2273402a83f10cc9018e4a580050162040401089c304e6450c4c486f105ce1b0c35482fb03de17bc859866c80af42c4131835106fa09ba02ac99b00ea0dea021c22721f100de02a80cb1b51000e03780030e760b0c01b80030e760724037804306a2075c7c5886e808700dc001885d01461af47bb876e806f000c39d8f2300dd000e002800303de010a001c057000600dc7cc81c901460dd4037808506b6038c0b540578006072401b826301460dd403785cb010e022c05386a11b6d000e01b80031f320724037847702560b1c780884a808700dc30b81c8806f063c3388043000601bc01b854d00ae018c19b85ad058e0b4a031c671008600dc2a682c100af028c47790a90f9d010e021849b0b4a000c0378057233205a202bc06f22e6131c19b4043871601ba01bc0a30ffa42a43d54003800a00dc00186710fce028c03785cb01e21534099923f106900de001815b0ce2028c1ba80050406020c099400382c601bc178815b1f320724043808b000607bc8e98037078a0f0c1b5869303d210240388dbc806f056c7cc800303de0bec07a84b105ea161c042849902c6115c039843310aa00da001c15b093207240b18f9900060f140408e5700860ff401bc6f50112023401b404389323e641e28e570dea022404683b900ae01cc01bc1950a9a11fc3fc4003810a3e640ad81e5039216940018037006a10c41fd84db077a0ecc23283cc800702140ad806f0932058c37a8711039214ac044808d010e01e42c2858705b2030c13486e3029a05d400d81e9076a01c4021806300060bcc2768daf1b1a236429e8343090236cc1518dac80c7126404281c9018609a400d8089011a018c2048df305e6) (ReplayFast.packedGroup 6 0x44a40448a5b1732318c61a82d9001a0edc3184089a25200d402080e3011100d644e8e550c66183c47180ad0b1a4a447cf813d006a07743f640ad8c662b6c03d80ca8083001472a8b4301c62cf43198a830a9604f40d3403389ba00cc13482ed00be01048c2405780ae0c2c071800516260b6451585af253a265202cc0051625015e074830b01c6015c5378f230e763e6402c80a1800a2d5a02ccff913ad015e1858057002e172c02c82b901be028410f81110aa202b409241118616038c0888a6924222742088c4d513a5037e18580e3000a2814836824080b3132486186be80af0c2c02b8058815b07bc2e240a186aa49040f38ff680b3038c1aa85af002e173c3a687390e8a3c9c36180592392128419c8a5480b316bc2e787450d860d5435985570ab2297c8af8379037206bc47585af0b9e1cec7cc824117f6056a02bc5250019010e0028b028077034c0c4815a8027050403c865a801f1284021400d8242004c00688f5001e0034009805700b209ac16e400f8076003c0068013006e09ac3e6400f801a004c007803704d61efa007c00d001e004c01b826b0da1003e00680130142003c02c80ad0a9209ac60c40ad802601642a4860b04d6301406f81a7015a303c3de81b281bf037c2948a3e81bf0f7c00940a18026168400780590142126c45640a1802615241358005034e28fc90881b2801b00345bf80df1782015c02c803b000a2c942a68abf001a30a400986cb0141037e0068b7f01be00346018335164a004c0888a3d020209cc2ef8c0c822300346018335164a0b64009860d0b421bcc606914d0365037e2378012801b003406f82bf0025037e009803700b2037c08885490f05037e0908135022200340098037019201642a88549170222c406f8bc2826b00ec0888c2d00ae0ad2090d1f100250446009860b001a0b4400985a1041a1782050c01305a20a94650400d802600dc02c803b0fae0164050800d002605fc3f982910c1647c40818a9301be15442bd86dd05722aec3628ab881bf0d5416c85b10986449409287510ea61d5c0fc81f309ce3e6439886af0e321b0c2838f6b01ba442c1bd839f026e061400140a1800a1c8a006c01301be02843fa800c81bf2a94050c17f00af00dc009403b802600dc06f40138142044401d80570616001410481210a96004c53f41218026069a02bc05701421ae2088c03b0c66016201dc0a100ae1ae400282c30e760a442a48c19034e00ec51f85dd003e301201dc6b9000a069c161873b0dd23e64388803b014e04446028fe902423b2a088c01f0d7102860508057026a02840bf811102ae058402c805705861d0c38580df02ea2aec55289e7037a008425d8ab882eb015c161873b000a05d40c1827f0bba007c0cf418380ae0b0c39c8f270e8a01c4173809d04c612ac1be8351178219941228bba82eb01c401084ab228237b20b0c0a101be015c0bf8ac50222290c02c82c30e76001412585dd003e225a0abc89d00ad0446050817f0eba0442090c4410089044602b82c30e861c2c06f8ac51576116c1c68ab881670d241a3814b0601028602b84e1000a0284185807b247e004c4fe827f00f62cac16187430e1614640108b0b0c022c7a050c057000a138403d80b3247e133c27980a103de3ff402b827f165641b44fe40a180ae001427080b3014204f458540a1899e10642794057822214640888bc505ce00846088c1b01422904090863301be016461784a10a5e027402b85b10535048e2508056824304441048ac302220014185854d024502860508ac3247e05fa050c111116e028461586330569044609081571706044406f8c2f0b66008460882d902c2301c213861d0dce43ec0d9415782ae044402c84c5098630ac04e829a82c344a45c1811101be30bc5e2815700b200846088c1b094249a42a481ef0c2e30aa0abc705022318cc08887dd027b133c2d190e1081a13c2088c633158604f460d8021182230bc91f84a1022104f603d870c826b05ec02c411b81d2311c8f88b89136604d408d8a48826b067c0748c470c0a001459885c11ff23e64482863f00d9046e0748371188d03b606280ed120a138406f83b7000a069c0748a750a62112437886a90f420552076c0c501d2241462840c581da0014062806d01d23144526819f037a046480481d10cb903b600281a7018a01b40748c510c0a067c2e08b8d201226dc3318f6a818b03140768005034e170408d812789ce1394769411b8c0a001408d81a681db03143028005034e1704076811b94c628bc389894881db00140d3810101d9031608d8005034e13840748c7b17f229d45d981bd0c0e1e842ee869f0d7a0dec1a88625042a0a6c63580c5042d046e00281a701d217048f88c7b17f229d40de85dd0c0e1af4383837b06a2194a076c51702320744705405f85da017a074c20903761ae2062c4c30996321a039c593216d01be24c81750786058201bc005006e01bc259863300de056448291f1006e118c25681b7003a00b400c831f0236073c09e8ae901621e043b887870f8609ca037c073004201ba039c0370352068c05e8af10c66182c081820710364a4435a406f896a00da023c04700dd00de01b86330c162bc416a82cb23e216ec72c8243024e463c85985990b36134410383dd08da1adc03981db069d01ce3058f5504b200b483c40538336)) (q (ReplayFast.packedGroup 6 0x1bc5368375191631d4364804b004a2ea400f8c4702020aea037c0d700de322a06bcc7500aa03ac5f7902f01ad03ae488822a81cf0d7c1a540df98ea29b457591290096037c4ea40e384f61b6c7c240dfa2522fbc07d827b1f0a19dc387902f0516322a068c76715d501be073806f0052034406f81530056038c1bd86bd0d761bd479385ed0bd615442bf9195211a11e2071c0e318e9039e63a8ba901a20094071c1c313a9037e1aa8ba905ce0d4448880b281b3008401540d7988e00142e086070e262d52068c49f19ba1b22065c00516a9030e16180168173036420240b781b207b2056c0d90609029e06c81f081430364073408d81b23cba043c0d90bc1016606c907080af03642cf4043892a00aa00bc5cb08e20b4c003c17b01b22274002800716da2c4c02b85af05b22f847f980f5053a00ac30a91e917e1001e074889d000a010c0468007002e2d5c576891700ae021c7fe873b0e8a3e64361827903ca01141bc4017800e22740028355002e0b64043904f1c4e3d7c39c8745026e1aac02c4017840615cc8274007913a010c5d58017085a2e747c587430e16001c50c81bd1f0e12ec24f91010055001e5ce8bab10c2001c4c1817d0055023644e8043011a015c5d585ab10c2286400b8263085a126430b8321089a047c5ce802b0eb6048a046c0830085016671382d90b5e0c54361904f0d220d547d18def0992108414b818901a6493c0b4404381d2227404680a1113a0234086889d011a010c44e808d00b2413c0e1824080b3227402c808d81d2021c39c86ab0e763e6404680ad04da02dc0538b890bf201b205bc0870e8a1b0c39c86ab1e4e260c3c78813132a341492084c905260652056c0e9011a021c39d8f990e8a1b0c0568983102625749068994815b03a404387450d861ce4355873b1f32029c0368b892216457c09b8f6a814f03a404380790e7502360748bab13ae1e9c62440879f1612f2042c0d9071101ee06c90e080630364543402b81b200ac305803080e70b641aa86a280633cbc018402b805602140748072805700c491f808718ae00c4039807b005648fc0438bd9172a3e344df4087805605ec039402b805600c4037c0a704ca0b9c0a280c702960d9c1a4402b805614ac0148030805700c4037802b00e648fc04680870a9a001459e9225137d021e0568351010d02b6018808b85ce0514059408780f62aa403980710b56021a037c02b00e601c42d5807b006201bc0a282e70a9a2aa40598351010f04ac863406f806201ec0a2923f18c22abc21684dd09b6138a022c351016500ae0188045010e004606c8005028e1d74173802b15ea00441de806e808b0364018808700e60b0c39d86e91f321c44038808b000a1d7417381a7005630cc2af8044811700c43ae8c60810f4a64018407b81b22a1c0184073806248fc63180730eba04fa037c0d9014e12740379071017101ce018923f0a2501be06b821b079501061db800c806b19540b64031800a01bc01b807b006a280413f8b3d037a030c042807315fe00c48af86bd0dd2003423782cd165900c60378037000a00d459e80c3006100d603791f100f601bc3058037006a030c2db8a5518ae26fc5ca86631ff100d603d806f010a00d45298a1512821cac2378040806b0214045806f006a11bc5c2854d0bba152435e8086806b00d4078808500f601bc0028fc108de02da045c07b00de00dc52a89bf24222e52044c0d302b5021e03d8b93142a2e5c54b81bd06f60dfc1a882b904c642c422680f680f701ec237806e80f700d45138005161e01bc036810100e62da416c803717b2074408c80f10356382a039d1f100df00d4002806f161e289c5ee91bf00da01cc03d8bd9015a153400f8aa880f700d40028b0f144e46fc03684cf221207bc7fe8aaf16d101ce01a8005161e289c8df806d17b615240518bd880df0014037827f14a6317403d807318b60014051851080f701bc62e80d10ba20014037827f14a63174039807b099e44240f7873b1f32474c5578b9280f7003462b80ad0a9a149c1618ad50e761d1438886c304c60b9c04e91a5069a464c2f78c591e4a07bc26181870c6d01ce8df819e80df00140378a5b168601cc043807b010a022461a810124562e6441e88e30b190226039808700f60214267806f14b600145a1808924562abc5cc408981ea4452043c07300de31ac319923080e701bc631859500de318c039854d15b6021c8178084810f00145a18a5b003e2e6490889c280e730d409f80d914b600145a18101037a238c0438b99245602148cc8073029d021e25583510e6501be043806f011202b404580cb148a48944a040cb85861d1436191bf1ede0864046408b815a022c52a854d003e27aa045c4130585022603784cf0f3201bc043807b010a4b6c7c587450d8602248df8f6f0ade45f2044c0890c6627aa044c07b010a084450a889f01d501be0438005011218cc0b280a3011601bc91d40a38c660af2037c005237e152c56383c30226101c02e806e8113021c0518035002e02242a4801f0115022601a801714aa46fc00f8c30810f001404381a7011215243198b3c810f001450081bd010e02b457f807b209e0212043c005105201c4228808509220d44255856f010d02b601a805701c62e52044d237034d021e0438a82808303ec07f8a44806b146401a80411caa) (ReplayFast.packedGroup 6 0x1c406380af03361da4015407f80fe020c049409b81a201c404d40f9893a02b6046860b003602b400a40458122011207bc00500650116031804481e3260c01a898481cf054401a800681cb010c048809a801b0fa400640df87ce0032053c3eb001901de03b800c814b0f94006402b891600aa04dc48d0055024e247802a81230ff4015408387fe00aa03fc43b005501f621e802a80e3125c0154063886a00aa029c38700a5016608d8c488007019c001403d8eda3dc480a403380c6007404d803d023e0164042854d000e09fc017816f005609fc01e84cf00661e6483a810f076a49ac7c34059823e00f400e809b04fe00bc01983950222006c255403d8022152c00a8084806701c401e8033002100f62a58549010a4a64003403380e200cc003854d0eba0212019d23f00e100be24f84a10195008609181bd01d10076104801d0042181c2e0818d046e0bb4017836d03820d22017c0210c0e08dc01780c6803b111409480c7007a0c7c049809101ce057c89d8019012a001401481cd003a0ae42bb803300b211bc3e181171c1638547198e2f0a66145a02cc0070a9a0312019c005006e056409f8131025604d409687d50265007689d801d005e0014127821d006e00ca010c41f22760084168811d006700442a580c48043159c303857a80370054010805900c61a54226807f00fa1d741598033012a02942048039003603943c44021800a01649108059004243cc0034021801a0084015805906a2018c2a48011246a054429184c30106029c30b81ef09da1c543779264814f018c0cf806d00ae043c0de837b0d7a16fc78c408386a20edc275819f00da015c08781bd06f61a8c35d82d91e4e03c43328369014d0166131801480a315240084015802218cc2a480068023004431980de802303ec06f80110242054c00f80f880230054041802101be03ec0a08051021a110c02c8011034e07bc93480f881c7153400340df828e0484028810d01be03ec07b81bd000a069c07180f5022600220a9c0f700a2043400a8083072a00840a04147a47e002207dc0d9002a020c07b80fb028e002400780f7002a020c07d812104c201520a3c63301be00140d3802900a2043407b8121028e012e0de80e2800f001c0254023800e008a02ac00700a901d6003807482a3001c14d414f800e08ba0a5c0070331051e0038530828b001c3094141800e222a09fc007108d04d6003886c8267001c3f14131800e2402096c00711a104ae00388928247001c4fa4121800e29d208fc007163104460038b06821f001c59b410d800e2fe207dc00718a103e60038bb281ef001c63d40f3800e2dca078c007171d03b60038ad081d7001c57140e9800e2aca06fc00715e5035e0038af6818b001c40740c3800e2e8205bc00717f902a60038c7e814f001c62a409b800e2d8a04bc0071541023e0038a78810b001c5464083800e324a038c007141501860038a1e80af001c52740518062001c042802b2252314402b8005034e09cc0284057800e00140d391290a6101460038154809b03ec0b34017804209cc0154015800e00545fc80f90c66005a01ac5230019005e003804b002a2fe430481eb0d2a03b200ac209000e31ec00381eb14ea00140d3902f0a6206f400a80e315e500560038005034e07ac53a902f06ea03140258531176631443d086a70cea3e1404b87d505723b92004c66b000f48240038853001222740e88035089e482400380050a06005c038830b087e015c02883dd09f208cc7438e811d46074c114845f009a1a0434284671d5219ec79d8e410d1e0eec00a812c80a3015c004889d03a200d4227800d0b96065c0288e2480af48240048007078a22740e88035089e030c3a1870b002e01c40418e81015236a425f827d15bd001e0478007011e020c00480050c761c7c002808f0106408c17481e100c209742e48056811f023c161873b1f3248241e083c903de002444e800503160b041e1858d222a0f7400687730b9204c40e880f5047a065c17d8322811f2274164920881074824004809b002d00260048082805b17dc0154009802e172490480a70896005c2e581332412005c05383c5077a00141c580b72046002444e877880130e2c00b8071006a024c016808f10020e8c2bb8008814f482400b849b192a10b42e4810f0212020c94b80a6810748240418028814f0b9c05340d182a200aa065c2770055022e629809d189d016624c8059120d00d601a817b0b9604ca00dc499252e006a03fc145065d01be226861a806b227401a4045891200aa01ac4e102f61534022803501b203cc16187430e1603a425d8ab521ba258a01ac4e1008a03cc0bd82c30e8a1b0c39d86710a9a2aac4f6895b06f60dfc14a8005034a03ec01a8e2c808b01bc0bd82c30e8a1b0c03884e10a9a116c015804515561fec4ad845100fe022c1a8837b06f21d3435981b1037e129414b815a808b116c015817b028a01bc17380710a9a032c2288963008a369a065c45b005605ec03782c30e861c2c2a690dd08a2185455a406f82f60b0c3a1870b0a9a15244af8ab121ba2b82025c02101ae322c0158055000a2d540258a6d18ea098462380df003e2ea40ae828a8097012c0188bee8097032c0378a6d009606d402a404b80de29b40758c470202012c06840eb80960084015806f01bd012e06b80210056))) (q (q (ReplayFast.packedGroup 6 0x9fc25080e480030004006400b801201040364001802a141427e8069001600042ab85590b620d5401d910b00d61af435f8f990daa474c27580de802b002c00082d90aae15640068f4b0b9a0082006c00b00020b642a8800900da010417880a100a2242a005c54d0001000e48c83ad07b9000600880010aa6024403d809d001201b407f827301950006008835500020b642ab85590b62003403485010442002c88580251eb21c748e98f6b03ea01243b183790d7a19c400181370029000e0c980e1249e027c0b880030cce1944214842b0292192c08282510132429a00ac35506f21b043b18193093e474c0fa80e1084a3dac908926f0272015400a842b031e09f406a405580122922024c001001a00947ac8bfa804b16c42ab800100d21404005910b0a0a13f41aa82d90d7e1d4c1bd83791a0a062405d8f3b04f20bd4352869f0dae18740708729014d002e1aa800a801b0d5416c8f4b00171ab43578f990d7e4832000c55100020044050805480030b642ac85b106aa00340338001001602ac18a8e290d5e07ec35f867d257a0de2006c35505b2155c2ac85b100763d2c8858501044213f42828025032601ac35e86bf1f321cc436a82f723a6037402481fb0cf2193c0b58173013e01dc1cd800c80d70dec0358378804b00943b1806b830a022201dc1e70d5e1d5c35f85eb06f600ec1bc402189860b641aa85b100420c4439781890d621abc38b86bf0a160de403580888127092404940b5847e024a043c2430125014602b80ff00a100be04b807c805b024c016854d010e2a6404980310a9a00b4043805f12a2070c270812f000e2a74046807d013a00d40178ea8810f024c01680050a92021c4c381a701162e7c86e8707001201e4022408785a200c41068086815b0d5416c92691a0a1cbc497802503ee1d44111818501a63e647b59001249e4af2038c0710159024e04980b480530a640668355004e00a40ef806c817f00ac5254029805208c2003c26b000d02f601483d4817300a430c40b78052204a05acf8f000d009e0148026816700a429a40af8052113a054c0290559028e014839681430324003409d8206001a04dc0291f4d025e9298006812b00a40ed40938b76001a048c02917d9023e0148a2c811700a45b8406d805201b2042c02913f5020e0148a2a80ff00a45f0407d8052074203dc029132901d60148b1280e700a458d406f80522faa030c02916dd017e0148a9080bb00a457c405b80522db202bc02914f901560148aac80a300a44a9404d80522fc200cc4e70031011600392530089012e0158a48808b00ac5094043805624fa01cd20101a100de18384be806700ac4ff40318c16001a00dc009000e00dc63b819f0082001413f91f117460b644e7819f04fe006c485402b800e00c4015801123e22e22018c02b0052001c03680310066484401b80588067001c01b89b28063001c01b850c805700ac0cf402d8666001a015c02b000a00a403681bd003a2ce40e881190532382c0258549006a022c569402b800a001c8f8802b005201b40de802909c201b42a6920b152a00bc012402b805201b401580230a92069c5c69007245500ae014806d037a00bc7c180070c160d4405c8316805339540034023a3e2001a00fc49f0942005603880148037016c13f401381fe004a00cc4e51da1004601b800780220abc0038051003648a413190b105de01bc30b40118062004200ac0d10055004600a80f700120064008814a803300540048019002203b200cc01500f6010c07b801904e6025c008c54d0a96001c09e8010802b002407b82f1003200540118061018603cc0258096802b03dc1788009028a03dc00e8f6b1f321af40168015011e02dc02580a8802b002400e801f1ed63e6435e802d0d3e3c9c2d9854d0a96001c0088029002900b609180d701d2472407540299ed61a9c37784470a9a0ed42a5800720ea004200fc05701da01b4025819e803303dc1788009028a002407b851900321464074812300aa03b407580790e0e468a00cc0f705e2002408c807503a21534003854b1c16215c00840158196024424f858a801311bc00a8033001211bc89486a1003e00a4073801905c20bf48e0401588de007c016801480430b642d98286802b11bc178801d003e001c01480e7001244a4010809d00290086273854d006603a404b80d701d600840394029a252007c237802d08de007c00480c0803f445423783c3031648fc11d805d106e41d408580a2801311bc00483c90012445400f8109001220f400280a2803f0024002923f02290026002849908de00cc01480f5003e00b417380e3060600e40a7800900f607540e880e71d4500e600f80eb00aa00b4091800709d638b4383876c805311bc003854d007211bc014403988de007c00e80d7010a03ac0628123029e0024258842d01b611bc02a864905d6050c02681fd008a19dc24f870f097100c691f802d81c600a601880f9003a03ac06b802d094203a401480971a0a1d5438584bb03860152014c0f9018a007407580d7005a0b9c01481510b6202cc1a883d0805303e40e28028805b034400e8071005a025405e80bf08ea026a016c01d01f200a401680b5069a0d2c2cd92d6805b01c407c802900fe017c0418179044a1d6c01c834d005a01f4049853f08c20282041c0710106026c0ce90408107) (ReplayFast.packedGroup 4 0x6e012801d0022007c02680810035007e012807900220094016802900fe00042da87070ea2179c2508063003e00ce3b68082805b00240118011005a016c0128b89130601e438390dd173900b60048023008a00942a68041006a130c00e802d117a00cc37681ef09fd00b600e8023005a262a019c0230a9200b45518617176900a60008312801f003c0384025812e002401280b104fe070c019807d023200a4705802b014a00da015c4490dd2041a014c00900660094058827f003a008c00891770532033407e80290a9a16cc4f080a10aa20cfc86e4025804a015c008854d00e90096004806d016209fc0088075003a01cc005803d010a07fc0384021828600e200ac00900562942006c0090085000e0158a4c8003001401180010022000c0168b02800715440508011004600040978001004615440088031001a155c2ac84f90bc602742bd800305720b2c04980b5008e218c2f280ef06f202e404a80530d7a06047cc801509fa13ec0788e4502763a1200ac0650d2e033c0b1816b1f6218a401f82fb029a46ec723400d800215440068023000a01740188011014215ec02d805f010e02d401a81f71d5e141475d400d800213e42a880230006026a000c0050002154c0d38031061613e42f18551013a15ec00180b510c6179407780b90342)) (q (ReplayFast.packedGroup 3 0x24006806d0002009404b800f011e008c080800b00c1003e0128009000e008c01385490116002e16c800900da002c485400d801a0074026400d80f6002403f800d00da009403c8707001e00ca006c00100de001c05440018012006c016801d004a007c036854d002a26ec00689570002108c038819f094202b200ac00900da00740188029011a005200fc01b005a010426185b5004a0b642c4842701b1006e00d8009004a00b416c801d0022008c4d989d700f602dc00081250846421c1d481ef05721d443ab821f1f321b0c1278f6b06f6013c07a9177035a05dc01089c6803700240168011004a006c036802900b1) (q (ReplayFast.packedGroup 2 0x402580250202005c012800b020200745ce8bab037a0aec06c4001800601f40048001017e00940ec8119017a006470540038012001c0068549000500360058007005e0094020800d0a92049c0048a63200e00ac4a4400d8a9200940068101001204640598e0a801b00240128a630146401c08c8e0a8017) (ReplayFast.packedGroup 1 0x50022025c00480030002297c017800b004a012c8bb8945023202bc0098e0b014a00aa001c0230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29530 : (runProg 6 (evenMask 217) (s29530,get4 s29530 0) p29530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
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
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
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
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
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
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h104 h107 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z4944,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1923 u103 103),(R Z5666 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z3261 u125 125),Z7073,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z4447,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,Z5198,Z1105,Z1105⟩,⟨(R Z2321 u61 61),Z5853,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z7409 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z459,(R Z4668 u112 112),Z459,Z459⟩,⟨Z1328,(R Z5320 u112 112),Z1328,Z1328⟩,⟨Z2626,Z6772,Z2626,Z2626⟩,⟨Z3756,Z7779,Z3756,Z3756⟩⟩,⟨⟨Z705,(R (R Z4806 u76 76) u112 112),Z705,Z705⟩,⟨Z1637,(R Z5450 u100 100),Z1637,Z1637⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4965,Z932,Z932⟩,⟨(R u7 Z1997 7),(R Z5694 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨Z290,(R (R Z4487 u100 100) u112 112),Z290,Z290⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨Z3564,Z7461,Z3564,Z3564⟩⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨Z1388,(R (R Z5356 u100 100) u112 112),Z1388,Z1388⟩,⟨Z2668,Z6803,Z2668,Z2668⟩,Z3805⟩,⟨⟨(R u71 Z745 71),(R (R Z4841 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5492 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4300,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z5000 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2145,(R Z5773 u112 112),Z2145,Z2145⟩,⟨Z3384,(R Z7200 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),(R Z4564 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5254 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2507,Z6718,Z2507,Z2507⟩,⟨Z3618,(R (R Z7595 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4743 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),Z5393,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6828,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3862⟩,⟨⟨Z776,(R Z4879 u76 76),Z776,Z776⟩,⟨Z1746,(R Z5593 u100 100),Z1746,Z1746⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6990 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4348,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z5037 u112 112),Z1056,Z1056⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5824,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3439,Z7298,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z402 1),Z4643,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5294 u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2560,Z6748,Z2560,Z2560⟩,⟨Z3668,(R Z7691 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z657,(R Z4782 u76 76),Z657,Z657⟩,⟨Z1588,Z5414,Z1588,Z1588⟩,⟨(R u120 Z2852 120),Z6866,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z847 65),Z4921,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5632 u112 112),Z1822,Z1822⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7046,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4239,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z4948,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1957 102),(R Z5671 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3294 126),Z7079,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4452,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5203,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2342 u125 125),Z5859,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7427,Z3506,Z3506⟩⟩,⟨⟨Z473,Z4676,Z473,Z473⟩,⟨(R Z1340 u94 94),Z5326,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2635,(R Z6783 u28 28),Z2635,Z2635⟩,⟨Z3760,Z7797,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z714 7),(R Z4811 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z5467,Z1649,Z1649⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6910,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4284,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4984 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2091 57),(R Z5701 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨(R Z294 u72 72),(R Z4492 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1163 71),Z5239,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2423 u43 43),(R Z6194 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z7486 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z515 u43 43),Z4716,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1392,(R Z5361 u100 100),Z1392,Z1392⟩,⟨(R (R Z2688 u20 20) u56 56),Z6810,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),(R (R Z4845 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3018,(R Z6944 u116 116),Z3018,Z3018⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),Z5015,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5778,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3397,Z7232,Z3397,Z3397⟩⟩,⟨⟨(R u7 Z335 7),Z4571,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5270 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2516 57),Z6725,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3642,(R Z7603 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u29 29),(R Z4747 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5398 u112 112),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6837 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3868⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R Z4884 u76 76) u112 112),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6998 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4362,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1067 93),Z5042,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5831,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3446,Z7304,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),Z4648,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5299,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2576,Z6753,Z2576,Z2576⟩,⟨Z3708,(R Z7721 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4787 u76 76) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1592 93),Z5435,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2858 120),(R Z6883 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u44 44),(R Z5637 u112 112),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7053,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4251,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z4954 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5685 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3317,(R Z7105 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4463,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2347 u125 125),Z5868,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R Z7445 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z485,Z4688,Z485,Z485⟩,⟨(R Z1363 u28 28),(R Z5345 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2656,Z6787,Z2656,Z2656⟩,⟨Z3776,(R Z7815 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z722 7),(R Z4830 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u94 94),Z5472,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2953 121),(R Z6922 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z4989,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7170 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z306 7),(R Z4497 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5243,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2443,Z6602,Z2443,Z2443⟩,⟨Z3577,Z7506,Z3577,Z3577⟩⟩,⟨⟨(R u107 Z535 107),Z4731,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1427,Z5376,Z1427,Z1427⟩,⟨(R u54 Z2729 54),(R Z6816 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3835⟩,⟨⟨Z764,(R (R Z4861 u76 76) u112 112),Z764,Z764⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3029 57),(R Z6957 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5020,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z2173 108),Z5784,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3424,Z7265,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5275,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2541 121),Z6735,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7616 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z635 93),(R Z4769 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2825,(R (R Z6846 u28 28) u116 116),Z2825,Z2825⟩,Z3882⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4889 u76 76),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1787 u43 43),Z5613,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7016,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5047,Z1079,Z1079⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z5838 u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3452,(R Z7356 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z431 65),(R Z4652 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5306,Z1288,Z1288⟩,⟨(R (R Z2607 u116 116) u118 118),Z6758,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3715,(R Z7741 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z680,(R Z4793 u76 76),Z680,Z680⟩,⟨Z1598,Z5439,Z1598,Z1598⟩,⟨(R Z2877 u103 103),Z6887,(R Z2877 u103 103),(R Z2877 u103 103)⟩,(R Z3992 u76 76)⟩,⟨⟨Z869,Z4932,Z869,Z869⟩,⟨Z1883,Z5642,Z1883,Z1883⟩,⟨Z3246,Z7061,Z3246,Z3246⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z4960,Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z5689 u100 100) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R Z7131 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z261,(R Z4476 u100 100),Z261,Z261⟩,⟨(R u7 Z1141 7),(R Z5215 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5990 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3546,(R (R Z7451 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z489 u76 76),Z4695,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1372,Z5350,Z1372,Z1372⟩,⟨(R Z2661 u116 116),Z6794,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3787,Z7831,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z736 71),(R Z4834 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R (R Z4995 u100 100) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5768 u112 112),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3375,Z7188,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),(R Z4510 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5250 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6714,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7532,Z3613,Z3613⟩⟩,⟨⟨Z548,(R Z4736 u76 76),Z548,Z548⟩,⟨(R u84 Z1435 84),Z5381,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2757,Z6821,Z2757,Z2757⟩,Z3858⟩,⟨⟨Z772,(R Z4866 u76 76),Z772,Z772⟩,⟨Z1732,(R Z5588 u100 100),Z1732,Z1732⟩,⟨(R u121 Z3046 121),Z6976,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5032,Z1046,Z1046⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5818 u112 112),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3430,(R Z7290 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),Z4627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5288,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7645 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z647,(R Z4776 u76 76),Z647,Z647⟩,⟨(R u93 Z1580 93),Z5408,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2843,Z6857,Z2843,Z2843⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z830 1),(R Z4896 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1791 u43 43),Z5626,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z3119 u116 116),Z7037,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4106⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4432,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u54 Z1089 54),Z5056,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5845 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩,⟨⟨Z450,(R Z4659 u112 112),Z450,Z450⟩,⟨(R (R Z1312 u28 28) u58 58),Z5314,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2613,Z6765,Z2613,Z2613⟩,⟨Z3738,(R Z7756 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z701 u94 94),(R Z4798 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6891 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z884,Z4937,Z884,Z884⟩,⟨(R u102 Z1902 102),Z5648,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3257,Z7069,Z3257,Z3257⟩,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4235,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z4945 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5667 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3263 u125 125),Z7074,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4448,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1108,Z5200,Z1108,Z1108⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3501,(R Z7413 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z461,(R Z4671 u112 112),Z461,Z461⟩,⟨(R Z1336 u94 94),Z5321,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2629,Z6773,Z2629,Z2629⟩,⟨Z3757,(R Z7780 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z707 7),(R Z4807 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5452 u100 100),Z1638,Z1638⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z4979 u100 100),Z935,Z935⟩,⟨(R Z1998 u40 40),(R Z5696 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩,⟨⟨(R u102 Z291 102),(R Z4489 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1149 7),Z5221,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2409,Z6138,Z2409,Z2409⟩,⟨Z3566,(R Z7466 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z496,Z4706,Z496,Z496⟩,⟨Z1389,(R Z5357 u100 100),Z1389,Z1389⟩,⟨Z2669,Z6806,Z2669,Z2669⟩,Z3806⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5493 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6939,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R Z5001 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),Z4566,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R Z5256 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z4744 u76 76) u112 112),Z599,Z599⟩,⟨(R u93 Z1487 93),Z5395,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6831,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3863⟩,⟨⟨Z777,(R Z4881 u76 76),Z777,Z777⟩,⟨(R u102 Z1755 102),(R Z5594 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z3057 121),(R Z6992 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4084⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨(R u93 Z1058 93),(R Z5038 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5826,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3441,Z7299,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),Z4644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5296 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u54 Z2567 54),Z6749,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3670,(R Z7694 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z663,(R Z4783 u76 76),Z663,Z663⟩,⟨Z1589,Z5417,Z1589,Z1589⟩,⟨(R u120 Z2853 120),(R Z6867 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5633 u112 112),Z1828,Z1828⟩,⟨Z3211,Z7047,Z3211,Z3211⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4240,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),Z4950,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1959 102),(R Z5681 u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7080 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4454,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5204,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2344 u125 125),Z5862,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,Z7437,Z3517,Z3517⟩⟩,⟨⟨Z476,Z4678,Z476,Z476⟩,⟨Z1341,(R Z5340 u100 100),Z1341,Z1341⟩,⟨Z2637,Z6784,Z2637,Z2637⟩,⟨Z3762,Z7800,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z716 7),(R Z4812 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z5468,Z1651,Z1651⟩,⟨(R u121 Z2949 121),(R Z6915 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4285 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z4985,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2100 57),(R Z5703 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z7156 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z303 7),(R Z4494 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1165 71),(R Z5240 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2427 u43 43),Z6202,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3572,Z7487,Z3572,Z3572⟩⟩,⟨⟨(R Z518 u43 43),Z4718,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1393,(R Z5362 u100 100),Z1393,Z1393⟩,⟨Z2719,Z6811,Z2719,Z2719⟩,Z3825⟩,⟨⟨Z754,(R (R Z4847 u76 76) u100 100),Z754,Z754⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3019 57),Z6947,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4311,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5016,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z2164 108),Z5779,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z336 7),Z4574,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5271,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7605,Z3644,Z3644⟩⟩,⟨⟨(R u93 Z628 93),(R Z4749 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5399 u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6840 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3875⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),(R (R Z4885 u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,⟨(R Z1762 u100 100),(R Z5610 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z3071,(R (R Z6999 u28 28) u116 116),Z3071,Z3071⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4363,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5043,Z1072,Z1072⟩,⟨(R u107 Z2233 107),Z5833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3447,Z7314,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z424 65),(R Z4649 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u54 Z2579 54),(R Z6754 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4789 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1594 93),(R Z5436 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2860 120),Z6884,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5638,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7055,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z4956,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1968 102),(R Z5686 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5210 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2380 126),Z5871,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z486,Z4690,Z486,Z486⟩,⟨(R Z1364 u28 28),Z5346,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2658,Z6790,Z2658,Z2658⟩,⟨Z3780,(R Z7817 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4831 u76 76) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),(R Z5481 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2955 121),Z6923,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z4990,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2119 121),Z5764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z7172 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z309 7),(R Z4498 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2446 107),(R Z6622 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3579,(R Z7510 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u107 Z538 107),Z4732,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1429 84),Z5377,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2735,Z6817,Z2735,Z2735⟩,Z3837⟩,⟨⟨Z768,(R Z4862 u76 76),Z768,Z768⟩,⟨Z1706,Z5504,Z1706,Z1706⟩,⟨(R u57 Z3031 57),Z6958,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4322 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5029 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z2175 108),Z5785,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3425,(R Z7270 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),Z4587,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),Z5276,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2542 121),(R Z6738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7630 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z637 93),(R Z4771 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1558,Z5404,Z1558,Z1558⟩,⟨Z2836,(R Z6847 u28 28),Z2836,Z2836⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R Z4890 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7020 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4424 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5049,Z1082,Z1082⟩,⟨Z2295,(R Z5839 u112 112),Z2295,Z2295⟩,⟨Z3454,(R Z7359 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z436,(R Z4654 u112 112),Z436,Z436⟩,⟨Z1296,Z5308,Z1296,Z1296⟩,⟨(R (R Z2608 u116 116) u118 118),Z6761,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3733,(R (R Z7746 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z683,(R Z4794 u76 76),Z683,Z683⟩,⟨Z1604,Z5441,Z1604,Z1604⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6888,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R Z3998 u76 76)⟩,⟨⟨Z873,Z4933,Z873,Z873⟩,⟨Z1885,Z5643,Z1885,Z1885⟩,⟨Z3247,Z7062,Z3247,Z3247⟩,(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z4961,Z910,Z910⟩,⟨(R u7 Z1993 7),(R (R Z5691 u100 100) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R (R Z7135 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z268,(R Z4482 u100 100),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2393 126),Z6002,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z7454,Z3547,Z3547⟩⟩,⟨⟨(R Z490 u76 76),Z4696,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1373,Z5351,Z1373,Z1373⟩,⟨(R Z2662 u116 116),Z6795,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3789,(R Z7832 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z739 71),(R Z4836 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),Z5487,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2962 121),Z6932,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨Z35,Z4295,Z35,Z35⟩,⟨(R u84 Z998 84),(R Z4996 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2126 121),(R Z5769 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z7192 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z317 7),Z4559,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R (R Z5251 u100 100) u112 112),Z1184,Z1184⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6715,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3614,(R Z7550 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z551,(R Z4738 u76 76),Z551,Z551⟩,⟨(R u84 Z1438 84),(R Z5390 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2758,Z6822,Z2758,Z2758⟩,Z3859⟩,⟨⟨Z773,(R Z4867 u76 76),Z773,Z773⟩,⟨(R Z1737 u38 38),(R Z5590 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6979,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4342 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1048 u29 29),Z5034,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5819 u112 112),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3433,(R Z7292 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5290,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7649 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z4777 u76 76) u112 112),Z652,Z652⟩,⟨(R u93 Z1581 93),Z5410,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2848 u56 56),(R Z6861 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3955⟩,⟨⟨(R u65 Z840 65),(R Z4899 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z5628,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z3200 126),Z7038,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4107⟩⟩,⟨⟨⟨Z163,Z4439,Z163,Z163⟩,⟨(R u54 Z1092 54),Z5193,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5848 u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7402,Z3489,Z3489⟩⟩,⟨⟨Z452,(R Z4660 u112 112),Z452,Z452⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5315 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2619,Z6766,Z2619,Z2619⟩,⟨Z3739,(R (R Z7757 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z702 u94 94),(R Z4800 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5447 u100 100) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6892,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z887 u20 20),Z4939,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1903 102),Z5649,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z3258 u125 125),Z7070,(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R Z4225 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z4946,Z895,Z895⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5668 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u126 Z3291 126),Z7075,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5201 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2336,Z5856,Z2336,Z2336⟩,⟨Z3503,Z7416,Z3503,Z3503⟩⟩,⟨⟨Z462,Z4674,Z462,Z462⟩,⟨(R Z1337 u94 94),Z5323,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2632,Z6780,Z2632,Z2632⟩,⟨Z3758,(R Z7785 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z710 7),(R Z4808 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z5465,Z1639,Z1639⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4282,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4981,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,(R Z5697 u100 100),Z2083,Z2083⟩,⟨Z3339,(R Z7150 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u102 Z292 102),(R Z4490 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1158 71),(R Z5235 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2415,Z6142,Z2415,Z2415⟩,⟨Z3568,(R Z7472 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z499,Z4707,Z499,Z499⟩,⟨Z1390,(R Z5358 u100 100),Z1390,Z1390⟩,⟨Z2674,Z6807,Z2674,Z2674⟩,Z3817⟩,⟨⟨(R u71 Z748 71),(R (R Z4843 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4307,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5013,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5775,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),Z4567,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5257 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2512 57),Z6720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7598,Z3620,Z3620⟩⟩,⟨⟨(R Z620 u29 29),(R Z4745 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1490 93),Z5396,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6832,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3864⟩,⟨⟨Z778,(R Z4882 u76 76),Z778,Z778⟩,⟨(R u102 Z1756 102),(R Z5596 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6994 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4089⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5040 u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5827,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3443,Z7300,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),Z4646,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5297 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u54 Z2572 54),Z6751,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3680,(R Z7710 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R Z673 u30 30),(R Z4784 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1590 93),(R Z5431 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2855 120),Z6868,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z851 65),Z4924,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z5634 u112 112),Z1834,Z1834⟩,⟨Z3231,Z7050,Z3231,Z3231⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4247,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z4951,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5682 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 Z3303 126),Z7100,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4455,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5206,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2345 u125 125),Z5864,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R Z7442 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z483,Z4686,Z483,Z483⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨Z2651,Z6785,Z2651,Z2651⟩,⟨Z3763,(R Z7801 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4826 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u94 94),Z5469,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4286 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z4986,Z943,Z943⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5704 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,Z7157,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z304 7),(R Z4495 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2439 107),Z6206,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3574,(R Z7488 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z519 u43 43),Z4719,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1422 84),Z5374,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u54 Z2722 54),Z6812,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3830⟩,⟨⟨Z758,(R (R Z4848 u76 76) u100 100),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5499,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3020 57),Z6950,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5017,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z2166 108),Z5781,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3415,(R (R Z7255 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),Z5272,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7610 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u93 Z631 93),(R Z4750 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5401 u112 112),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6841 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3880⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z4887 u76 76) u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7000 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨(R u107 Z2241 107),Z5834,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3449,Z7337,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z427 65),(R Z4650 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5302,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2584 u58 58),Z6756,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3712,(R Z7735 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4791 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1595 93),Z5437,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2862,Z6885,Z2862,Z2862⟩,(R Z3990 u76 76)⟩,⟨⟨Z859,(R Z4930 u112 112),Z859,Z859⟩,⟨(R (R Z1844 u40 40) u44 44),Z5639,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7056,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4262,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4958,Z907,Z907⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5687 u100 100) u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3319,(R Z7116 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4467,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5958,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3531,(R Z7447 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z487 u76 76),Z4691,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1365 u28 28),Z5347,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2659,(R Z6791 u116 116),Z2659,Z2659⟩,⟨Z3782,(R Z7821 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z725 7),(R Z4832 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z4992 u100 100),Z958,Z958⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5766,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z312 7),(R Z4506 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),Z5246,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6646 u116 116),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3609,(R Z7520 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z540 u76 76),(R Z4734 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1431 84),Z5378,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2738,Z6818,Z2738,Z2738⟩,Z3840⟩,⟨⟨Z770,(R Z4863 u76 76),Z770,Z770⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u57 Z3033 57),Z6964,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4324 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5030,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u108 Z2177 108),Z5788,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨(R Z360 u40 40),(R Z4623 u112 112),(R Z360 u40 40),(R Z360 u40 40)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5285 u112 112),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2544 121),Z6739,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3654,Z7631,Z3654,Z3654⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4772 u76 76) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1560,Z5406,Z1560,Z1560⟩,⟨Z2840,Z6849,Z2840,Z2840⟩,Z3885⟩,⟨⟨(R u1 Z817 1),(R Z4892 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5616,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u108 Z3107 108),Z7021,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4103⟩⟩,⟨⟨⟨Z141,Z4430,Z141,Z141⟩,⟨(R u54 Z1086 54),Z5052,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2310,(R Z5841 u112 112),Z2310,Z2310⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩,⟨⟨Z440,(R Z4655 u112 112),Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5309,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2611 u118 118),(R Z6762 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,(R (R Z7752 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z691,(R Z4795 u76 76),Z691,Z691⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u120 Z2913 120),Z6889,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3999 u76 76)⟩,⟨⟨Z881,Z4935,Z881,Z881⟩,⟨(R Z1893 u38 38),Z5645,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3254,(R Z7066 u116 116),Z3254,Z3254⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4268 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z4962,Z915,Z915⟩,⟨(R u7 Z1995 7),(R (R Z5692 u100 100) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,Z7138,Z3327,Z3327⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4485 u100 100) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),Z5217,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6030,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3550,Z7458,Z3550,Z3550⟩⟩,⟨⟨Z491,Z4702,Z491,Z491⟩,⟨Z1375,(R Z5353 u100 100),Z1375,Z1375⟩,⟨(R Z2663 u116 116),Z6799,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3795,(R Z7852 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z740 71),(R Z4837 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5488 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z4997 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2128 121),(R Z5770 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),(R Z4562 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z5252 u100 100),Z1196,Z1196⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6716,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z557,(R (R Z4739 u76 76) u100 100),Z557,Z557⟩,⟨(R Z1443 u76 76),Z5391,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2761,Z6823,Z2761,Z2761⟩,Z3860⟩,⟨⟨Z774,(R (R Z4876 u76 76) u112 112),Z774,Z774⟩,⟨(R u102 Z1743 102),(R (R Z5591 u100 100) u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z3048 121),(R Z6980 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4343 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1051 93),Z5035,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5821 u112 112),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3434,Z7293,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z396 1),Z4635,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z5291,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2551 121),Z6745,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,(R (R Z7650 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z653,(R Z4778 u76 76),Z653,Z653⟩,⟨(R u93 Z1582 93),Z5411,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2849 u56 56),Z6862,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z4900 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5630,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z3202 126),Z7041,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4108⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4443 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u54 Z1095 54),Z5195,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5849 u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z7404,Z3491,Z3491⟩⟩,⟨⟨Z453,(R Z4666 u112 112),Z453,Z453⟩,⟨Z1317,Z5317,Z1317,Z1317⟩,⟨Z2620,Z6767,Z2620,Z2620⟩,⟨Z3741,(R (R Z7768 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4801 u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5448 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z888 u20 20),(R Z4940 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1905 102),Z5652,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3259 u125 125),Z7071,(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4237,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z4947,Z897,Z897⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5670 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7076,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4451,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z5202,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨Z3505,(R Z7421 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z472,Z4675,Z472,Z472⟩,⟨(R Z1339 u94 94),Z5325,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2634,Z6782,Z2634,Z2634⟩,⟨Z3759,Z7795,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z713 7),(R Z4809 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5466 u112 112),Z1640,Z1640⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4983,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2089 57),(R Z5698 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7152,Z3341,Z3341⟩⟩,⟨⟨(R u102 Z293 102),(R Z4491 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1161 71),Z5237,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2417,Z6146,Z2417,Z2417⟩,⟨Z3569,(R Z7477 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z514,Z4715,Z514,Z514⟩,⟨Z1391,(R Z5359 u100 100),Z1391,Z1391⟩,⟨Z2680,(R Z6808 u28 28),Z2680,Z2680⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R (R Z4844 u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5495,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6943,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z5014 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,(R Z7225 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4570,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u84 Z1209 84),Z5269,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2515 57),Z6724,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7602,Z3633,Z3633⟩⟩,⟨⟨Z621,(R Z4746 u76 76),Z621,Z621⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5397 u112 112),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6833,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩,⟨⟨Z787,(R (R Z4883 u76 76) u112 112),Z787,Z787⟩,⟨(R u102 Z1757 102),(R Z5597 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z3059 121),(R Z6995 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5041 u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5830,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3445,Z7301,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),Z4647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5298,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u54 Z2573 54),Z6752,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3707,(R Z7716 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4786 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),Z5433,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2856 120),Z6871,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z4925 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5636 u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7051 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z4953,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5683 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7104,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4456,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5207,Z1129,Z1129⟩,⟨(R Z2346 u125 125),Z5865,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R Z7444 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z484,Z4687,Z484,Z484⟩,⟨(R Z1362 u28 28),Z5344,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2655,Z6786,Z2655,Z2655⟩,⟨Z3764,Z7802,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z720 7),(R Z4828 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u94 94),Z5471,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2952 121),Z6920,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4287 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),Z4987,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2115 121),(R Z5707 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R Z7161 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z305 7),(R Z4496 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5242,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2440 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R Z7499 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u107 Z532 107),Z4730,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1425 84),(R Z5375 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u54 Z2725 54),Z6815,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3833⟩,⟨⟨Z761,(R Z4860 u76 76),Z761,Z761⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3022 57),Z6953,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5019,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨Z3422,(R Z7263 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5273,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2538 121),Z6733,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7615,Z3647,Z3647⟩⟩,⟨⟨Z632,(R Z4768 u76 76),Z632,Z632⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5402 u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u54 (R Z2795 u38 38) 54) u56 56),(R Z6842 u28 28),(R (R u54 (R Z2795 u38 38) 54) u56 56),(R (R u54 (R Z2795 u38 38) 54) u56 56)⟩,Z3881⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z4888 u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1771,Z5612,Z1771,Z1771⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7009,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4367,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5046,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5837,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3451,(R Z7355 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R Z4651 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5305,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2596,Z6757,Z2596,Z2596⟩,⟨Z3713,(R (R Z7739 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z679,(R (R Z4792 u76 76) u112 112),Z679,Z679⟩,⟨Z1597,Z5438,Z1597,Z1597⟩,⟨Z2864,Z6886,Z2864,Z2864⟩,(R Z3991 u76 76)⟩,⟨⟨Z864,Z4931,Z864,Z864⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨Z3245,Z7059,Z3245,Z3245⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4263,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z4959 u112 112),Z908,Z908⟩,⟨(R u7 Z1990 7),(R (R Z5688 u100 100) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7130 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z247,(R Z4474 u100 100),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5214,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2384 126),Z5962,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,(R Z7450 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z488 u76 76),Z4692,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1366 u28 28),Z5348,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2660 u116 116),Z6793,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3784,(R Z7830 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z733 71),(R Z4833 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z4994 u100 100),Z969,Z969⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5767,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),(R Z4508 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5248 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6713,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3612,Z7531,Z3612,Z3612⟩⟩,⟨⟨Z547,(R Z4735 u76 76),Z547,Z547⟩,⟨Z1433,Z5380,Z1433,Z1433⟩,⟨(R Z2745 u61 61),(R Z6819 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩,⟨⟨Z771,(R Z4864 u76 76),Z771,Z771⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨(R u121 Z3045 121),(R Z6972 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),Z5031,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2187,(R Z5817 u112 112),Z2187,Z2187⟩,⟨Z3428,(R Z7276 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z4624 u112 112),Z387,Z387⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7641 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z644 93),(R Z4774 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1579 u29 29),Z5407,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2842,Z6856,Z2842,Z2842⟩,Z3886⟩,⟨⟨(R u1 Z823 1),(R Z4893 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z5625 u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u108 Z3116 108),(R Z7025 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4104⟩⟩,⟨⟨⟨Z159,Z4431,Z159,Z159⟩,⟨Z1088,Z5053,Z1088,Z1088⟩,⟨Z2313,(R Z5842 u112 112),Z2313,Z2313⟩,⟨Z3458,Z7398,Z3458,Z3458⟩⟩,⟨⟨Z446,(R Z4656 u112 112),Z446,Z446⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5312,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6764,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3737,(R Z7753 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z699 u94 94),(R Z4797 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5444 u100 100),Z1614,Z1614⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6890,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4000 u76 76)⟩,⟨⟨Z882,Z4936,Z882,Z882⟩,⟨(R Z1894 u38 38),Z5646,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3255,Z7068,Z3255,Z3255⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z5693 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3331,(R Z7143 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4486 u100 100) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1146 7),Z5218,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2401,Z6074,Z2401,Z2401⟩,⟨Z3563,(R Z7459 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z492 u76 76),Z4703,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1384,(R Z5355 u100 100),Z1384,Z1384⟩,⟨(R Z2664 u116 116),Z6800,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩,⟨⟨(R u71 Z742 71),(R (R Z4839 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5490 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6937,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4298,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z4998 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2136,(R Z5772 u112 112),Z2136,Z2136⟩,⟨Z3382,Z7199,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R Z4563 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5253 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6717,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4741 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),Z5392,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2764,Z6826,Z2764,Z2764⟩,Z3861⟩,⟨⟨Z775,(R Z4877 u76 76),Z775,Z775⟩,⟨(R u102 Z1744 102),(R Z5592 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z3055 121),Z6985,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1054 93),(R Z5036 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5822 u112 112),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3437,Z7295,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z398 1),Z4642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5292 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2556,(R Z6746 u116 116),Z2556,Z2556⟩,⟨Z3666,(R Z7690 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z654,(R Z4780 u76 76),Z654,Z654⟩,⟨(R u93 Z1583 93),Z5413,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2850 u56 56),Z6863,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z4903 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z5631,Z1821,Z1821⟩,⟨(R u126 Z3205 126),(R Z7043 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4114⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4446,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1097 u30 30),(R Z5196 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5852 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩,⟨⟨Z456,(R Z4667 u112 112),Z456,Z456⟩,⟨Z1322,Z5319,Z1322,Z1322⟩,⟨Z2623,Z6768,Z2623,Z2623⟩,⟨Z3752,(R Z7774 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R Z704 u94 94),(R Z4803 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5449 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u84 Z891 84),Z4942,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1914,(R (R Z5665 u100 100) u112 112),Z1914,Z1914⟩,⟨(R Z3260 u125 125),(R Z7072 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z4230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29530 ok29530)
