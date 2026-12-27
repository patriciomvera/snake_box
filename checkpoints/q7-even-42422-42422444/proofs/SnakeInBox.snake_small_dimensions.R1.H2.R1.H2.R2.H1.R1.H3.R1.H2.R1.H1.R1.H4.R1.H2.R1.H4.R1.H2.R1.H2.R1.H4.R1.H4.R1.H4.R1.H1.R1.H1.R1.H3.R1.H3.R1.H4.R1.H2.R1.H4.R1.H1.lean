import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s32865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1071965570347876420) (lf 57349)) (node (lf 106113677861009) (lf 8855247886883911794712) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 8043681236124437119030) (lf 12953575599) (lf 12953575599)) (node (lf 65427854647335) (lf 7453376393276635529224) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1269899) (lf 98965106622475) (lf 1269899) (lf 1269899)) (node (lf 1368201) (lf 8043591149838238384156) (lf 1368201) (lf 1368201)) (node (lf 44535120453701) (lf 1053965465221333050) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666798638) (lf 720658408315027478) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1466515) (lf 963869285364187188) (lf 1466515) (lf 1466515)) (node (lf 12819243183) (lf 8855473069064303984668) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 9150639012831959007304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 8191264180520473935898) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 981894678989979720) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 7379517383576880857140) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393756454942) (lf 6124994647185017716744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 1071957877524906022) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 105563317338136) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744801) (lf 8486466144289054965814) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023753) (lf 675616914483101708) (lf 15504023753) (lf 15504023753))) (node (node (lf 774704907278172292) (lf 900803497418096664) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 58827831894059) (lf 10469457948) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175256455500754599946) (lf 119859653066816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 828755799991205910) (lf 1974385) (lf 1974385))) (node (node (lf 810733705035399300) (lf 963870384875814966) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11215908654132681342992) (lf 8043600165833586163756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 128657893703776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753998954686) (lf 909828290536620064) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12684861581) (lf 16644104312) (lf 12684861581) (lf 12684861581)) (node (lf 135802505322647) (lf 8043645206227906461748) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 720650711733633032) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1071957877793341482) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 126454038577176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 8855473083357955145782) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 828752500785184780) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 85771235573788) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 8855301932278463594524) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 16174948529) (lf 999881586957123606) (lf 16174948529) (lf 16174948529))) (node (node (lf 7896026202252887867526) (lf 1105978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953460881) (lf 8412580083304722071596) (lf 12953460881) (lf 12953460881)) (node (lf 14430052505) (lf 8855446079352376918102) (lf 14430052505) (lf 14430052505)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 1035951068658057312) (lf 14966595743) (lf 14966595743)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 7453232278088559411208) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 909823886718697520) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 9150638986443679940632) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 15301640250) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071985919098699946) (lf 936849886958714892) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 963864887586111532) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 128653330300956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 128656283091016) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7453223280784909303834) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893321) (lf 12886040640) (lf 10268893321) (lf 10268893321)) (node (lf 12282388643) (lf 131952938975276) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 936838887815807012) (lf 3178765) (lf 3178765))) (node (node (lf 35736342700049) (lf 8486204919017992585240) (lf 35736342700049) (lf 35736342700049)) (node (lf 12684992669) (lf 981884780365168694) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 999907981276201030) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548869) (lf 3457353) (lf 8781560015069509140550) (lf 548869)) (node (lf 8264866511433774596240) (lf 8855256894083166552088) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 864796144030826654) (lf 8633977046484216512566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911075) (lf 7674755336560062316552) (lf 16040911075) (lf 16040911075))) (node (node (lf 24740957921293) (lf 1138695) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416491657) (lf 8855247889082935050268) (lf 12416491657) (lf 12416491657)) (node (lf 1477224663142154308) (lf 1080989262411497530) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194347) (lf 8191075027137100775446) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147957907) (lf 1008905281906409524) (lf 12147957907) (lf 12147957907)) (node (lf 16040452267) (lf 6715425585324827770924) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898621072) (lf 125358687682646) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2105533) (lf 747685503637438496) (lf 2105533) (lf 2105533))) (node (node (lf 981871590655615114) (lf 1026930675532202056) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512784544503578646) (lf 8412535051706494795828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 675614715459846152) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 936839987327434790) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 8633941001194523066392) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 8486484158687564480566) (lf 141300197695649) (lf 141300197695649)) (node (lf 2040039) (lf 5903651734897633214476) (lf 2040039) (lf 2040039))) (node (node (lf 1187979) (lf 963853892469833752) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 1026906483658801180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314800843) (lf 128655746220096) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792661942320) (lf 7305703369191469744150) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 30238650343447) (lf 1008906381418037302) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 8855256905078282829868) (lf 11879702701) (lf 11879702701)) (node (lf 14967038151) (lf 128658162139236) (lf 14967038151) (lf 14967038151)) (node (lf 2105585) (lf 7453340377673756033056) (lf 2105585) (lf 2105585))) (node (node (lf 2214846487) (lf 1008923973604081750) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 109963242962996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 8191075019440519381000) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 7453376411968333201450) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 125906229436579) (lf 8486466127796380549144) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 963875879145439290) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245347) (lf 828753600296828940) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1140957193) (lf 963856091493089308) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 8191246163922941165590) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 119855827861562) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 8043681230626878980140) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040009) (lf 8634112172065223917654) (lf 2040009) (lf 2040009)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594008) (lf 8486466143189543338036) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6913024067) (lf 6494019600652427411464) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 7674755358550294872112) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 16643981370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 909804095509397516) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8486466129995403804700) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 8486466154184659615816) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 7453250302382673575962) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253513) (lf 1008911878707740736) (lf 1253513) (lf 1253513)) (node (lf 169328347856932) (lf 8486466138791496826924) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698496154) (lf 5534653800828964536328) (lf 14698496154) (lf 14698496154)) (node (lf 3293453) (lf 6494019617145101828134) (lf 3293453) (lf 3293453))) (node (node (lf 87045020344130017658339344) (lf 7379472332187444281368) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244527) (lf 1080963973643714614) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603336999258325028) (lf 909828288926007304) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 1071967774337515594) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 8781650089261079969866) (lf 548883)) (node (lf 8265006124671490523280) (lf 963853888912834584) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 175926223028256) (lf 119858981978166) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911015) (lf 8781587002582412951560) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 123154362793995) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515697) (lf 100066027552796) (lf 1515697) (lf 1515697)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194319) (lf 7453223278585886048278) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537345157) (lf 1116991672695062580) (lf 10537345157) (lf 10537345157)) (node (lf 8781505959783715651750) (lf 8043591158634331406380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12470404365078690807826) (lf 123159932829786) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248936127) (lf 8191102054232423186464) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143888236557) (lf 14630871130) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957911) (lf 963869282075623476) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 8191264187117543702566) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 7896107267041817853976) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 8412724203990356328502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2040037) (lf 828747003226963980) (lf 2040037) (lf 2040037))) (node (node (lf 1695889) (lf 1008889888743620632) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 7379562406379015110684) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053962173398212746) (lf 8412679173491640680512) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194321) (lf 909828289865531414) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517438318590189256710) (lf 1053942377691824182) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 981879282807029804) (lf 16174686383) (lf 16174686383)) (node (lf 14430036119) (lf 131956831289446) (lf 14430036119) (lf 14430036119)) (node (lf 17248952545) (lf 1071944679626932256) (lf 17248952545) (lf 17248952545))) (node (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 8486403092794760036404) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 7305649318299359805448) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 8781559999676346351658) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 8486511163792654336024) (lf 12148056197) (lf 12148056197)) (node (lf 55530236715013) (lf 1008916274136809530) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411962059) (lf 7010528436916257636364) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 1035913685262712860) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 8633977032190565351452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 8855473088855513284672) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 8781587010278994346006) (lf 2023651) (lf 2023651))) (node (node (lf 153933775577096) (lf 125353654517818) (lf 153933775577096) (lf 153933775577096)) (node (lf 3557187619) (lf 8633977040986658373676) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867253129368) (lf 8486511200076538052698) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 6346382606463792283672) (lf 1318945) (lf 1318945)) (node (lf 1414164371814629402) (lf 8855419039062914973748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 7674611221371986198536) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 999903583229689918) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490135177) (lf 3506553) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 8486276978811053899804) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 1053959967663112250) (lf 118211393151171) (lf 118211393151171)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 98965375107124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 8634058096983858167836) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 8634058121173113978952) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 891813891624452122) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1080969471201902599) (lf 1269787) (lf 1269787)) (node (lf 12416622771) (lf 8855419034664868462636) (lf 12416622771) (lf 12416622771)) (node (lf 191321466421276) (lf 828739306377019400) (lf 191321466421276) (lf 191321466421276)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 9150359763266782461976) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576148511) (lf 7896071254737473241142) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789605) (lf 855758700554993672) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 891817184522174526) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1053925882802421784) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 128655075131446) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 6124994649384040972300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 774702708119928856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 8633977051981774651456) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 7305658333195195957270) (lf 16040943791) (lf 16040943791))) (node (node (lf 1482905) (lf 864791193073483830) (lf 1482905) (lf 1482905)) (node (lf 35737416605713) (lf 7084369473998944649260) (lf 35737416605713) (lf 35737416605713)) (node (lf 65427317907527) (lf 131956025983066) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577716415) (lf 7453277327278972731424) (lf 16577716415) (lf 16577716415))) (node (node (lf 10537361549) (lf 15704612970) (lf 10537361549) (lf 10537361549)) (node (lf 105015642841239) (lf 1080962874132086836) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070879) (lf 7453178234893030866952) (lf 14967070879) (lf 14967070879)) (node (lf 3326241) (lf 891813892698193962) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 2040009) (lf 7305631306099873546252) (lf 2040009) (lf 2040009))) (node (node (lf 1302663) (lf 1080947482781679640) (lf 1302663) (lf 1302663)) (node (lf 1053936882281627786) (lf 8265006121918684200988) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465227) (lf 8412697187890150195264) (lf 5436465227) (lf 5436465227)) (node (lf 16175177937) (lf 7453340372176197894166) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782145171) (lf 105562176487482) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686381) (lf 7379562415175108132908) (lf 16174686381) (lf 16174686381)) (node (lf 1843415) (lf 8265123247394833252438) (lf 1843415) (lf 1843415)) (node (lf 3187075) (lf 7674755349754201849888) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1117012563415990362) (lf 6375858207) (lf 6375858207)) (node (lf 12416639129) (lf 123157382692916) (lf 12416639129) (lf 12416639129)) (node (lf 17248821409) (lf 6494001586253917896712) (lf 17248821409) (lf 17248821409)) (node (lf 3457325) (lf 936849889374634032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 8486529178191163850776) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 1117002666804314170) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690250) (lf 7453277316283856453644) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436088337) (lf 900814492802809900) (lf 5436088337) (lf 5436088337)) (node (lf 103915460010125) (lf 119857237147676) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 119860189937736) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7453205266386399789082) (lf 2023543) (lf 2023543))) (node (node (lf 1253527) (lf 900825483422728203) (lf 1253527) (lf 1253527)) (node (lf 3959840787) (lf 123156845821996) (lf 3959840787) (lf 3959840787)) (node (lf 6107586587) (lf 8634103167064992415834) (lf 6107586587) (lf 6107586587)) (node (lf 3227913) (lf 1071957877390688292) (lf 3227913) (lf 3227913))) (node (node (lf 18143888220177) (lf 7084252369413516525592) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559213) (lf 864791188308705334) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 7305703361494888349704) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 122058139484228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 7084360458003596869660) (lf 1368229) (lf 1368229)) (node (lf 8486466154191170060422) (lf 1026940568519524410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856897071) (lf 7453178242589612261398) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 12080021511) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 8634085118581622439964) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 8855464086054305038408) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 7453340374375221149722) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 13422911560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622757) (lf 8486529189186280128556) (lf 12416622757) (lf 12416622757)) (node (lf 53332690001999) (lf 7674476113383164837896) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893785) (lf 98966247473176) (lf 106113677893785) (lf 106113677893785)) (node (lf 11732412989545260630046) (lf 8633941017687197483062) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 909801896486141960) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 8191264200311683235902) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 999913472794427460) (lf 90117)) (node (lf 123708011454617) (lf 819738698957897752) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219142) (lf 7674737322161552801800) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 100064618266635) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 8264952078723155656732) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 1080987063388209210) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 7305631311597431685142) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 981883683873701940) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8855491083462813499420) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 9150666034429723279432) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105593) (lf 8781559990880253329434) (lf 2105593) (lf 2105593))) (node (node (lf 120407060603027) (lf 981894679258415176) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393488019486) (lf 6272568599774962565128) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424537) (lf 7453340380972290916390) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8043645190834743672856) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 8855401025763917086774) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 7305586270103599759372) (lf 1892581) (lf 1892581))) (node (node (lf 647179) (lf 10200743943) (lf 647179) (lf 647179)) (node (lf 58827831861283) (lf 963856087936090140) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175328513094792527882) (lf 123158187999296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856716849) (lf 7305676347593705472022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8264961094718503436332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 131956428636256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753462083774) (lf 936849888300892192) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 846764701413228684) (lf 16644137080) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7010591510958326464662) (lf 8412580087702768582708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 7305631303900850290696) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 7453340383171314171946) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 128653061865496) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 9150639002936354357302) (lf 5570617411) (lf 5570617411)) (node (lf 1630363545429098538) (lf 7010501415318493364236) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 900805696709787676) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8486511185782886891584) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107209818288) (lf 1071939182068793366) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026205551489900678) (lf 475147) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174817457) (lf 8855301941074556616748) (lf 16174817457) (lf 16174817457)) (node (lf 1843401) (lf 9150593984532266614870) (lf 1843401) (lf 1843401)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 1080987064931844192) (lf 10671579287) (lf 10671579287)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 7674593206973476683784) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 936845484885573680) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209157) (lf 3539315) (lf 40133852209157) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 9150666008041444212760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 15435874362) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177963) (lf 999900281742016524) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 131951865233436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 131954818023496) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780617) (lf 963875882433953856) (lf 10805780617) (lf 10805780617)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 14899962058) (lf 9150666044325327929434) (lf 14899962058) (lf 14899962058)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 53328528744465) (lf 8633778871607937433624) (lf 53328528744465) (lf 53328528744465)) (node (lf 864795044384964764) (lf 1026920777309962294) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 55531981545509) (lf 855785093397463048) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 8191291226307494019142) (lf 548871)) (node (lf 8265006124671624773784) (lf 9150404799263056248856) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 8855337975369133785142) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 8191264170624869285896) (lf 15504007367) (lf 15504007367))) (node (node (lf 24740957888517) (lf 1105931) (lf 24740957888517) (lf 24740957888517)) (node (lf 1515685) (lf 819740897981153308) (lf 1515685) (lf 1515685)) (node (lf 1477220814650114056) (lf 1053968763756265530) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507192090831) (lf 6272631657866327261206) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253523) (lf 1026919680415924276) (lf 1253523) (lf 1253523)) (node (lf 12819226791) (lf 7379508371979579588652) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 7305658338692754096160) (lf 1941693) (lf 1941693))) (node (node (lf 981870491076804746) (lf 1080973871060746312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11437512780695877238806) (lf 8855256909476329340980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321431) (lf 7305586267904576503816) (lf 15101321431) (lf 15101321431)) (node (lf 3244315) (lf 7453376409769309945894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 8855301930079440338968) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 8634058111277509328950) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892553) (lf 6051225687487578062860) (lf 1892553) (lf 1892553))) (node (node (lf 1187975) (lf 981868290710913048) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 1035913683047759900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 131954281152576) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723467824) (lf 7453277321781414592534) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 47830836387863) (lf 1026920777309929483) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 900814488306401324) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716439) (lf 131956697071716) (lf 16577716439) (lf 16577716439)) (node (lf 2105569) (lf 891800691847757856) (lf 2105569) (lf 2105569))) (node (node (lf 4228128799) (lf 1035945571099918422) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 8043681235024925491252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 6272631650169745866760) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 7674737340853250474026) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8855401009271242670104) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 7305658327697637818380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 8265042150715703230492) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 8634103152771341254720) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674755344256643710998) (lf 811059) (lf 811059))) (node (node (lf 153933775577110) (lf 119856096297018) (lf 153933775577110) (lf 153933775577110)) (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 8855473100950141190230) (lf 1646745) (lf 1646745)) (node (lf 3449251) (lf 7674611236765148987428) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 1117019160485757030) (lf 14966579351) (lf 14966579351)) (node (lf 34638576050203) (lf 8265123228703135580212) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 765686708007419912) (lf 7181459523) (lf 7181459523)) (node (lf 3506485) (lf 8191264192615101841456) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 7379472334386467536924) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 981902372551442490) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 936825693676273676) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 819754091852234763) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8634040082585348653084) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 8634040106774604464200) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 7305703371390492999706) (lf 2023655) (lf 2023655))) (node (node (lf 1515673) (lf 1008911876090232843) (lf 1515673) (lf 1515673)) (node (lf 20669964338) (lf 8855401020266358947884) (lf 20669964338) (lf 20669964338)) (node (lf 794715) (lf 6051162634893771505672) (lf 794715) (lf 794715)) (node (lf 3326221) (lf 828755801064947750) (lf 3326221) (lf 3326221))) (node (node (lf 87046200935750735069642768) (lf 7895981166252251250712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244511) (lf 1116992771199549494) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603336999258325028) (lf 936849886690279432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 999913478834339920) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1008889885857628184) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047604256) (lf 123157516910646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 8781650052977196253192) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605194) (lf 136348502523915) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1450121) (lf 7896026204447548293148) (lf 1450121) (lf 1450121)) (node (lf 1646791) (lf 8043681241621995257920) (lf 1646791) (lf 1646791)) (node (lf 16175194287) (lf 7674584207470803320854) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286297) (lf 100059450884103) (lf 1286297) (lf 1286297)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 125358956118106) (lf 1761367) (lf 1761367)) (node (lf 17248805055) (lf 7305676353091263610912) (lf 17248805055) (lf 17248805055))) (node (node (lf 2214830107) (lf 15033491552) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 981883680853540916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070935) (lf 828747002958528520) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 828759099868315690) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 8043681219631762702360) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933595480224) (lf 8486511180285328752694) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876169) (lf 7453178237092054122508) (lf 1876169) (lf 1876169))) (node (node (lf 1302667) (lf 1026904286984699928) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 105563585773596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1053962173196812426) (lf 8634040102376557953088) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194289) (lf 936849887629803542) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279781031942) (lf 1080963975187660854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607919) (lf 1053936877918699564) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577650839) (lf 136354877866086) (lf 16577650839) (lf 16577650839)) (node (lf 17248952513) (lf 7453376406470775062560) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025113761) (lf 7453223270889304653832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 101166881472560) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 8634085116382599184408) (lf 15369412773) (lf 15369412773)) (node (lf 1459205866317692932) (lf 1026930672914726970) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 1116978478555529244) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 8855337961075482624028) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 8855491103254022799424) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 6272613645666841002010) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 128652189450298) (lf 10805780631) (lf 10805780631)) (node (lf 3557187603) (lf 9150485875051465343020) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707))) (node (node (lf 18144022470681) (lf 6641530511643681980440) (lf 18144022470681) (lf 18144022470681)) (node (lf 1414164371814563866) (lf 8412724202890844700724) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 8781415865796572561416) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 108863999754308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 8855211860285916020764) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 1080981565829988410) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 8191264172823892541452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 864790093561856052) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 9150566955237920948296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 909828290133966874) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 1080969473014235200) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058227) (lf 9150566939844758159404) (lf 12685058227) (lf 12685058227)) (node (lf 1826911) (lf 630578719186059272) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 810731499703140376) (lf 123705863954589) (lf 123705863954589)) (node (lf 96111964126363120197550110) (lf 8043645207327418089526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497681061) (lf 7305766411889671651336) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 909831583300091966) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 1080947480969297944) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 131953610063926) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 702640716170477700) (lf 810731504870522904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32438747504683) (lf 9150404801462079504412) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 8855337980866691924032) (lf 14027399305) (lf 14027399305)) (node (lf 16040911055) (lf 7453232285785140805654) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286277) (lf 900819990092513334) (lf 1286277) (lf 1286277)) (node (lf 62126769446957) (lf 7379517379178834346028) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 136354072559706) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 855785095008075808) (lf 16040845503) (lf 16040845503))) (node (node (lf 12684861595) (lf 16107233392) (lf 12684861595) (lf 12684861595)) (node (lf 100617327796375) (lf 7379562419573154644020) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038159) (lf 7674539163777948139528) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 909828291207708714) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 119856968712216) (lf 55528357404677) (lf 55528357404677)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664420122824) (lf 7453205258689818394636) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 1053937981793255562) (lf 8412580074508629049372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465223) (lf 8486484164185122619456) (lf 5436465223) (lf 5436465223)) (node (lf 16175177905) (lf 891795194289618966) (lf 16175177905) (lf 16175177905))) (node (node (lf 118209782210711) (lf 109960223064122) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761481) (lf 8412697199984778100822) (lf 1761481) (lf 1761481)) (node (lf 3195139) (lf 8191264183819008819232) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 125356405981236) (lf 16711622839) (lf 16711622839)) (node (lf 141302345375905) (lf 828753600028393480) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 999900284157935664) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 14362001466) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690218) (lf 101164465553420) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 123158724870216) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929289) (lf 900825487919087680) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282405043) (lf 125355869110316) (lf 12282405043) (lf 12282405043)) (node (lf 6107521051) (lf 8855464095949909688410) (lf 6107521051) (lf 6107521051)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 7379400274593406222360) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559197) (lf 900819985864540214) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 7453277314084833198088) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 130854232637508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 7379508363183486566428) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489772093574) (lf 1080983764853276730) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076833871) (lf 6125039690877872898070) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 9150611991234194735176) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 891797393312874522) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 963880277192015879) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058213) (lf 8855473077860397006892) (lf 12685058213) (lf 12685058213)) (node (lf 53332690001951) (lf 8190984947447971807240) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 909828290939273254) (lf 3227927) (lf 3227927))) (node (node (lf 106113677893777) (lf 7896017195049270280216) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372719) (lf 8855301946572114755638) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808365607) (lf 936823494653018120) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 909835981346619460) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7674755370644922777670) (lf 155653)) (node (lf 123708011454609) (lf 100065759117336) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292335) (lf 8412616117599299239990) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012121219110) (lf 8191246156226359771144) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 9060171787) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 8412526031313100505116) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 1035953265466703930) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 7453205264187376533526) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 981883684142137396) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 119861129461846) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039993) (lf 7453223284083444187168) (lf 2039993) (lf 2039993))) (node (node (lf 711654513434574986) (lf 1008916276754251848) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 65424633159703) (lf 7896026217641687826484) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195727) (lf 6493929528659879837704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 891803990382641190) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8265006119719660945432) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 8265123229802647207990) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081639) (lf 7453160222693544607756) (lf 16712081639) (lf 16712081639))) (node (node (lf 385055) (lf 10201653272) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 981870486714007580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 125357211287616) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723713616) (lf 7453250300183650320406) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 30238247673875) (lf 981884783653765174) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 8412535047308448284716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419007622332438) (lf 136354475212896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135255903944894) (lf 999900283084193824) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1302559) (lf 981902375839809622) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 8486367063997741006900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 7453205256490795139080) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 891806189405896746) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 12148056227) (lf 131951596797976) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 900825483422728250) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545428901930) (lf 7453223273088327909388) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7600842271574581133446) (lf 10470088732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 109961632350236) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8634085138372831739968) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7453376400973216923670) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 1138746) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16174686353) (lf 109962706092076) (lf 16174686353) (lf 16174686353)) (node (lf 2040033) (lf 8486529212276024311894) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 1080987065200279648) (lf 12819095707) (lf 12819095707)) (node (lf 12953526425) (lf 8043744285419708792884) (lf 12953526425) (lf 12953526425)) (node (lf 6778806339) (lf 8191102041038283653128) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7453376415266868084784) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 6715389547731715719196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 15704342586) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 7453340366678639755276) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715081) (lf 1008900883859898412) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 136349911810076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 136352864600136) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 7305658335394219212826) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 981890277923356679) (lf 12416458905) (lf 12416458905)) (node (lf 819754100241744018) (lf 8265105209906579554348) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14899962010) (lf 9150639026026098540640) (lf 14899962010) (lf 14899962010)) (node (lf 3244301) (lf 7674755351953225105444) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 9150287705672744402968) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1035927976698921014) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 101164197117960) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309887) (lf 936859785516154954) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 8781587036667273412678) (lf 286731)) (node (lf 8265006124671624773776) (lf 900803493190123544) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 9150485880549023481910) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 8781559980984648679432) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 117656804573195) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 7084369465202851627036) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 1080990361923141690) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090799) (lf 6493992586751244533782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286291) (lf 1035926879670681652) (lf 1286291) (lf 1286291)) (node (lf 16040452263) (lf 98967589650476) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 131955757547606) (lf 5839151171) (lf 5839151171)) (node (lf 17181802684) (lf 7453232291282698944544) (lf 17181802684) (lf 17181802684))) (node (node (lf 981871590588432522) (lf 1117002668079775816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091763) (lf 900818886352912436) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321423) (lf 7453160220494521352200) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 9150449835259330035736) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 8855419040162426601526) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175112393) (lf 6272586616372495335436) (lf 16175112393) (lf 16175112393))) (node (node (lf 1302673) (lf 981868290979348504) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 1053928081825677340) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 136352327729216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 101165136642070) (lf 16175194349) (lf 16175194349))) (node (node (lf 47832447000599) (lf 1026920779927552054) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 11543199788) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038103) (lf 136354743648356) (lf 14967038103) (lf 14967038103)) (node (lf 2105537) (lf 936836688792551456) (lf 2105537) (lf 2105537))) (node (node (lf 6375612447) (lf 1035945571368353878) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 6493992579054663139336) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 7674755355251759988778) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 11611185285) (lf 8412697165899917639704) (lf 11611185285) (lf 11611185285)) (node (lf 124258371551427) (lf 13422362682) (lf 124258371551427) (lf 124258371551427)) (node (lf 131407546245291) (lf 7453232280287582666764) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473613) (lf 1008892087498440732) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 8412616103305648078876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8855464081656258527296) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 8191264178321450680342) (lf 679987) (lf 679987))) (node (node (lf 153933305790472) (lf 123154362794042) (lf 153933305790472) (lf 153933305790472)) (node (lf 3691421747) (lf 8412616112101741101100) (lf 3691421747) (lf 3691421747)) (node (lf 2039961) (lf 9150639020528540401750) (lf 2039961) (lf 2039961)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 1117021359509012586) (lf 14966841503) (lf 14966841503)) (node (lf 32439015923739) (lf 8412697181293080428596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 7305676339897124077576) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 909831590682116158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 94568469331996) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 1008923970718318650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 7453376395475658784780) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 819754097556504628) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 9150548940839411433544) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023639) (lf 7453277323980437848090) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349897) (lf 1053947873035026443) (lf 101715631349897) (lf 101715631349897)) (node (lf 169328347856932) (lf 8412697176895033917484) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 6272523563778688778248) (lf 745501) (lf 745501)) (node (lf 3162383) (lf 7453250308979743342630) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919820304) (lf 8412490000317058220056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211759) (lf 7379562420672666271798) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 999900281473581064) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440961) (lf 1071971072872398928) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026904284635545624) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 125356540198966) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 5903633720499123699724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 702645114081869848) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515657) (lf 8412535038512355262492) (lf 1515657) (lf 1515657)) (node (lf 13490512009) (lf 8412616123096857378880) (lf 13490512009) (lf 13490512009)) (node (lf 16040943847) (lf 828753600967917590) (lf 16040943847) (lf 16040943847))) (node (node (lf 12147957893) (lf 100059450884107) (lf 12147957893) (lf 12147957893)) (node (lf 35737416622125) (lf 8855247897879028072492) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470535) (lf 126458467762266) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847519) (lf 7453250305681208459296) (lf 16577847519) (lf 16577847519))) (node (node (lf 1946378253) (lf 15033524320) (lf 1946378253) (lf 1946378253)) (node (lf 135802102669463) (lf 1026919677798334516) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245099679) (lf 693629113969360904) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 7010555475006696325162) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 8412616101106624823320) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933327044768) (lf 8634085132875273601078) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2040049) (lf 6125039685380314759180) (lf 2040049) (lf 2040049))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 7896071240443822080028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363505) (lf 999900282413105174) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615985504407) (lf 1080963973643681803) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460909) (lf 1080958476085575724) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 136355146301546) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 7674737335355692335136) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 1026940571136852058) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 117659824472116) (lf 12953526455) (lf 12953526455)) (node (lf 17248821457) (lf 7674584199774221926408) (lf 17248821457) (lf 17248821457)) (node (lf 3391789) (lf 891813893100847152) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 8855446045267516456984) (lf 15369281669) (lf 15369281669)) (node (lf 1459221259681832964) (lf 1053952271081603130) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407411765419) (lf 828759097855049740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 810742500255236140) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511117) (lf 9150485866255372320796) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 9150639008433912496192) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 828750302701420570) (lf 1859763) (lf 1859763))) (node (node (lf 10268893321) (lf 136348502523962) (lf 10268893321) (lf 10268893321)) (node (lf 3959873587) (lf 117659287601196) (lf 3959873587) (lf 3959873587)) (node (lf 6376087635) (lf 9150593986731289870426) (lf 6376087635) (lf 6376087635)) (node (lf 3178761) (lf 909828290805055524) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749209) (lf 6715317487938654404632) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414162721943142426) (lf 8486529193584326639668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 111063023042628) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1117010363385823290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929871) (lf 8781559983183671934988) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 8486511190180933402696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 936849887898239002) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 1116998269764829248) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170917) (lf 8412724198492798189612) (lf 12148170917) (lf 12148170917)) (node (lf 53332690034775) (lf 7305541231908302716936) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910169) (lf 7084360455804573614104) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732417495893935505438) (lf 8265006136212335362102) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15906676901) (lf 7453340364479616499720) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 7453376422963449479230) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 1116976278525132824) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744825) (lf 136351656640566) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 83571943882776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32438613270563) (lf 864776894657544220) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646729) (lf 9150485886046581620800) (lf 1646729) (lf 1646729)) (node (lf 16040911023) (lf 7674593214670058078230) (lf 16040911023) (lf 16040911023))) (node (node (lf 1482909) (lf 12214919222) (lf 1482909) (lf 1482909)) (node (lf 62125695672337) (lf 100067101294636) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907479) (lf 125359358771296) (lf 65427317907479) (lf 65427317907479)) (node (lf 140753999085790) (lf 101165807730720) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10805813389) (lf 16107266160) (lf 10805813389) (lf 10805813389)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 6493974564656153624584) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 936849888971980842) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 123155503644696) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 7674566187574735667212) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 810733703893778460) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8486367050803601473564) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8634058116775067467840) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 909809593067536406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 109960491499578) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 7896071249239915102252) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040023) (lf 8486511197877514797142) (lf 2040023) (lf 2040023)) (node (lf 3219847) (lf 8781559994178788212768) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 1026943869403299936) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 126455917625396) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564843680) (lf 747672309497905160) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211569) (lf 7453340386469849055280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 8634112137980363456536) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 14630469690) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458493610) (lf 891813890684928012) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940489) (lf 11543863340) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 125354795368476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 125357748158536) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 6493992588950267789338) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349911) (lf 12885426183) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 126455380754476) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905947) (lf 9150612001129799385178) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 891802890871013412) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 85772107743256) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058221) (lf 12214288438) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 7674638242969750470664) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 909835988728627270) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 83571943604235) (lf 614411) (lf 614411)) (node (lf 1450151) (lf 98966515908636) (lf 1450151) (lf 1450151)) (node (lf 8486466157489704943750) (lf 1117012562409111610) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833839) (lf 6272613643467817746454) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237139) (lf 12080021515) (lf 1237139) (lf 1237139)) (node (lf 7449600047) (lf 8486529180390187106332) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 8634112164368642523208) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 7453376403172240179226) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897477251082) (lf 963880280480464968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 846777897163571364) (lf 9150638997438796218412) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909938767) (lf 5903633718300100444168) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079))) (node (node (lf 123705863938193) (lf 8412526029114077249560) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 56631493189671) (lf 999873890375729160) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 936857579513495620) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 8191264204709729747014) (lf 286725)) (node (lf 7084274890716363292816) (lf 7896026202248525037592) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819292319) (lf 8486403093894271664182) (lf 12819292319) (lf 12819292319)) (node (lf 13208400238163494748198) (lf 8781541966586139164680) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155085) (lf 109960223064075) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 8486313007608072929308) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 1053967664244621370) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 7674566193072293806102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013756563) (lf 1008905281637974068) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 9150666010240467468316) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 123159664394326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 8043492070650799079562) (lf 1008916277022687304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578662) (lf 8043600170231632674868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 909818389160558630) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 8486367048604578218008) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695665) (lf 8412697182392592056374) (lf 141300197695665) (lf 141300197695665)) (node (lf 1974503) (lf 8781325796003048243212) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 963853892201398296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 1008892084880883740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 126456722931776) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317723713584) (lf 828759098526138390) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47830433718291) (lf 1008906381149601846) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124835161333678096) (lf 8486322023603420708908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 126459138850916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105593) (lf 1071957877122252832) (lf 2105593) (lf 2105593))) (node (node (lf 2214846491) (lf 1008923973335646294) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 8855301945472603127860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 7674566185375712411656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 909820588183814186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 136349643374616) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 12885426234) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 6272640659568023879692) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 7896107269240841109532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 8855446067257749012544) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 117656804573242) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 7896107278036934131756) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843353) (lf 8855464093750886432854) (lf 1843353) (lf 1843353)) (node (lf 3326211) (lf 828755800930730020) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 16711688377) (lf 8412679166894570913844) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7674737344151785357360) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 774704901707366428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 16107044922) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726061) (lf 891789696731480076) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 819754091852234759) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 8412679153700431380508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 8412679177889687191624) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040055) (lf 7453232287984164061210) (lf 2040055) (lf 2040055))) (node (node (lf 1319065) (lf 981890281211904064) (lf 1319065) (lf 1319065)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 8855473108646722584676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 8191264186018032074788) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293649) (lf 6641602569237720039448) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244535) (lf 1053942375476838454) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 891813890416492552) (lf 195719848542244) (lf 195719848542244)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 8191291228506517274698) (lf 286739)) (node (lf 8265006124671624741008) (lf 10201022488) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926223028272) (lf 117659958689846) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 8191291192222633558024) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887580933094851559428) (lf 119856096296967) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416589961) (lf 7379517370382741323804) (lf 12416589961) (lf 12416589961)) (node (lf 14027399367) (lf 109964048269376) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 828752501456273430) (lf 16175194343) (lf 16175194343))) (node (node (lf 1482899) (lf 1053941278180196404) (lf 1482899) (lf 1482899)) (node (lf 16040583343) (lf 7896017206044386557996) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 136353804124246) (lf 5839151123) (lf 5839151123)) (node (lf 17248936159) (lf 7674593220167616217120) (lf 17248936159) (lf 17248936159))) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 12080070708) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321375) (lf 7674521149379438624776) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 7674755353052736733222) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 109961363914776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 9150566945342316298294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974501) (lf 6493947545257412608012) (lf 1974501) (lf 1974501))) (node (node (lf 1433745) (lf 1008889888475185176) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1080949679992553500) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576127045770) (lf 8043744292016778559552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107185) (lf 891813891356016662) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84022336846697872777953286) (lf 1035927978913873974) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460911) (lf 963864884029112364) (lf 12953460911) (lf 12953460911)) (node (lf 16577650887) (lf 128658296356966) (lf 16577650887) (lf 16577650887)) (node (lf 17249018049) (lf 999887084515262496) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 1080981567373705302) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 8412616116499787612212) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 738665110243147784) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 8191264189316566958122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 8412724187497681911832) (lf 15369347237) (lf 15369347237)) (node (lf 55530236715075) (lf 981894675969933370) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307900137643) (lf 828755799320117260) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957261) (lf 1008892087766876188) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125901) (lf 8486403079600620503068) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 8634112159970596012096) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 8781559988681230073878) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1261025489527685128) (lf 123154631229498) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959857203) (lf 8486403088396713525292) (lf 3959857203) (lf 3959857203)) (node (lf 15101141145) (lf 8412724223781565628506) (lf 15101141145) (lf 15101141145)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 1117021359777448042) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371814629418) (lf 8486484157588052852788) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 7453250292487068925960) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 936853188446388286) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 7895981168451274506268) (lf 12282355879) (lf 12282355879)) (node (lf 113812943986883) (lf 1026938369496236090) (lf 113812943986883) (lf 113812943986883)) (node (lf 1080994218402152620) (lf 7674737324360576057356) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14027202705) (lf 98965106671668) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8412697168098940895260) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 8486484168583169130568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 101165405077530) (lf 2023607) (lf 2023607))) (node (node (lf 12416458905) (lf 1053947875249963072) (lf 12416458905) (lf 12416458905)) (node (lf 20669964324) (lf 8486484153190006341676) (lf 20669964324) (lf 20669964324)) (node (lf 794653) (lf 6493884492663606050824) (lf 794653) (lf 794653)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919787536) (lf 8855211858086892765208) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676963) (lf 1071957875511640072) (lf 15906676963) (lf 15906676963)) (node (lf 3473729) (lf 1071978769453793374) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 3422855203) (lf 1035911484024504344) (lf 3422855203) (lf 3422855203)) (node (lf 106115691421857) (lf 126456051843126) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526567) (lf 6051207673089068548108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 774702707851493400) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 8486322014807327686684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712329) (lf 8486403099391829803072) (lf 1712329) (lf 1712329)) (node (lf 16040943823) (lf 747680006079299606) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253509) (lf 100064886734902) (lf 1253509) (lf 1253509)) (node (lf 62126769446959) (lf 819749694074175532) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 128657491050586) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 7305703374689027883040) (lf 16577847487) (lf 16577847487))) (node (node (lf 10805813403) (lf 15301959780) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841255) (lf 1035926877187293236) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070927) (lf 7305604282303086018568) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 7453277332776530870314) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 8633977029991542095896) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602263833815416992) (lf 8855446061760190873654) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1974473) (lf 6272613637970259607564) (lf 1974473) (lf 1974473))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 1695883) (lf 1695883)) (node (lf 1053937981860438154) (lf 8043645193033766928412) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1071957876451164182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686289) (lf 1116987273641410604) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553853078) (lf 136355548954736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1080983766665396314) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 119858847760436) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101206689) (lf 6272640657369000624136) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 909828291610361904) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 1080973869248479290) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 7010555458514021908492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 819749699509993516) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 16510632114) (lf 7305631313796454940698) (lf 16510632114) (lf 16510632114))) (node (node (lf 12416393367) (lf 900825487650652224) (lf 12416393367) (lf 12416393367)) (node (lf 3959840803) (lf 119858310889516) (lf 3959840803) (lf 3959840803)) (node (lf 6376087579) (lf 8486529214475047567450) (lf 6376087579) (lf 6376087579)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793625) (lf 702645108646051864) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559221) (lf 8634112153373526245428) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 792708305771692040) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 114361557975108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 810733698726395932) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 1008926169741606970) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 828747003898052630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422740499) (lf 900818890849321012) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 8486511165991677591580) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 9150593976835685220424) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 999900282681540634) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615379) (lf 13422878792) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685090997) (lf 9150593961442522431532) (lf 12685090997) (lf 12685090997)) (node (lf 53332690034767) (lf 7453115184498247565320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 101166210383910) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 7379508360984463310872) (lf 123708011454623) (lf 123708011454623)) (node (lf 11732417495893667069982) (lf 8412580088802280210486) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 129757741858980) (lf 891787497708224520) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195205) (lf 7674755366246876266558) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 7379562404179991855128) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 8412679167994082541622) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 828744804203675660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907479523466) (lf 83572212318232) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 58827831877675) (lf 900805692213379100) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 6494019608349008805910) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1482885) (lf 12214951990) (lf 1482885) (lf 1482885)) (node (lf 62126769446929) (lf 7896026213243641315372) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 126458870415456) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999085758) (lf 891813892027105312) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (node (lf 135802505322663) (lf 7896071253637961613364) (lf 135802505322663) (lf 135802505322663)) (node (lf 8265145767599913156766) (lf 828750301493461000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162407) (lf 999900283755282474) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 125354526933016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 8855464076158700388406) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 8781370831999322030092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 819740903416971292) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 8633941003393546321948) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 8855419045659984740416) (lf 7449747535) (lf 7449747535)) (node (lf 17248952529) (lf 936831191234412566) (lf 17248952529) (lf 17248952529))) (node (node (lf 7895918115861830975622) (lf 475143) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 8043645201829859950636) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761433) (lf 8634085150467459645526) (lf 1761433) (lf 1761433)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 12819112095) (lf 1026943869671735392) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 128654940913716) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859683) (lf 7305658325498614562824) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 891809487940780080) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 8855473066865280729112) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834057990211) (lf 15033172026) (lf 47834057990211) (lf 47834057990211)) (node (lf 1062978719843958954) (lf 909828289194442764) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715085) (lf 963864887317676076) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 126454307012636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 126457259802696) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 828752501724708890) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462601) (lf 12886007872) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170899) (lf 128654404042796) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 8855491117547673960538) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 909817289648930852) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 8412417942723020161048) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 963870381587251254) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 8191147077034557440008) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211583) (lf 936857586492899398) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1155211) (lf 85770966892555) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 7896017197248293535772) (lf 1515687) (lf 1515687)) (node (lf 1646665) (lf 1026943867054456890) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 828750302432985110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 12080734260) (lf 1269907) (lf 1269907)) (node (lf 11879702699) (lf 8634112140179386712092) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670280) (lf 9150620998433449492552) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3080313) (lf 7674755346455666966554) (lf 3080313) (lf 3080313))) (node (node (lf 85232590957989897410068490) (lf 963880280748900424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 819754092120686644) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 6051207670890045292552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454621) (lf 8486313005409049673752) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 1071931485487398920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 999907975236206660) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae17680cd21220b04895519d837a0312882d105055540ae041902a84cb0154132519b81b612f405347738ee6029a8ccc18f02f1453602a914ca32f03bc8cac4d10189464e4038090a3230cbc062518f866203128c6c48523171a8c2785189881a07a28c3c383212146163fe8754a307189c2815181831e081a8bfc0af0a0545f60c7809aa2f7029c406876ea2f3001c03350bba176029a8bbc2f32121203643b880c867f0cfc062489582ea225285ec0a7217a04c28bac48709dd45c60d8807922e112c604284d7096145ce1c190a2a2e303d41c190f2a2d70aac0078178896b45ac25a516f806e02428b6d0f70f5d45ae01280c48eef1ddc0535169814e1db443a875500d5459e0288149026145960bc856d02fd458e1f381e8a06b169c81a5161a1ee205a8afc76d014d425684a8264a29f453c053485d90f22174367512b811a44ac3d3515580a245528aec3cb07e5456e068915980a201b28abc0490135455601c8066a2a7052406882ed21454236028908ca2a3169c27a50a380a2431c41587a704c6003c00390a2a18f01443ae877f218d42ee85d8266a29f1dcc3f1c84d0fc5453607a81af00f60f2c1c18179025e452e85f878a8e83005405387410e75452641587b2a28f03f48a2c05b039614b409f5143836201e48a147f990ca1fe2885c0fd2215450e1f9817922831f9489fc82b0f1d201e40380a6a27b1dbc05350a78796029c8538178a06b029c27a90350ed944ee8938414a27343e40f45137a1ee1d92097c0f5025d0a961e582a4a26b01ec15247d990f21f62899c84d0f6144c640e87e70ed544be046912d8f6644ae4158768a25301fc07082d121c9449e43587ec8e731ce440e5125891e140a435c86d10d5448e3ba80a6a0ab0d3c1b547ab8f56415419051218432438e8719090a23f0ed421747e9881e1f5e3f487d6a23b09dc1d2511ba0fa0da288cc1ff0865445e1a78368a22b1f343f9911390e6407a888c0df10ad1d4e1e887530fad443e26980c4a21b03743cf510b80b607241c9813ca21305b420d80e5040d43c61a790f0a20f0a9c882c0a70e821eb2881c8750f5544060a48066a1ff08642ff8268a1fb029c85d9090a1f721943d150f98f2a43de4328758a1eb05240f450f380a6029c85e8132a1e30da483883d0a1df21ec3eb50ed86d243ae83e86faa1d31eb48618322a1cf0114825476390ee1d8a04ec07f01394276367909d106943960258098a1a301ec02a821921a2438e15390e18f42437e43b87aca17742ec3d150dd83fe10da04ec0e30139436e02a90d0a1b3021425850d7834e064486ac0a7011e201e3b688750ec11e7e03f804301311d2604284cd09611d164038739814e1d243bb40098f3e1e9c39c87450eaa201400447718ee2029a004c00900d520064328800a1a71e9c4158804a1a3086413250cf854e433615e809c991b0a7c64650cb81da43262db820ea18f019c002812ea18b02341908763218721dc3de50c1810a133406250bf90ca1dea85ec77b217721943b847bf8e8a1efa004c00908d142e602590b780fe027242bc07f033a215a85ac8750ef11cf6029873ca167014c01c80d10292423603380a7211a1d52858c84d0f1942be03f809aa13f427c3cf50ad835e04ba855c8750f3d42a643b87888ffb21d43fe50a78f121d0643b876e831302040c4473d81ea029c3b6876f0ee21ce439e87410f221e243bd81eb02f615d409850a581fa04f23bec77d109a1e92851c12f00ce42863bc909f90ea1d5284ec87b10b5424e0419092a1371d143d3509983fe16f2423c879108d425e06c81e8a12b1e9c05387450ee9424e18382b6831b02040c650918432098a0c6c1030319423e19080a70f76423643a876ca1170a1c21b4857809202623a6c74d10ad42261299058a10f02040c647d58e521a3c38f47518ea21f52838d0710fad08a611382290dad421636d86f8a0d341a43eb5083869e420637e907f86d641f643487c590f21f123a5c86b0e961fb4207482190421d4e3a988670df941ee370845d0a4141e682180328fd31d4c3f4507783ca104283ac411071241ce3f487cf90f61f3a3e3c7c708221d2c3f6507190f61f0a837c34d06d541b6096838890bf217c367506b8dce1c7a3c2c1070dad1d3e3a78784a0d321ec433506790f62082832c86d0f8d0cce1a383330189418e016802f0bbd4186372812d0a451fd618382b2863f0c7c0f084148a13114c00a87f510ea1cda27fc4ff01621422165c21f05960aca82ec4db20b9417e1ba8101024140c62239030a0bb14a4413505b810a135422384b4a0b30ef482bc3d706f9415643a87baa0a7136c0e585350b3d4146396904f87b21c32826c0b101820822825c05901ca058c0395049909a1df2823c4770c17182c30986d6a08b02dc05e8032a087088411186d6a083017c26a8474a07f05941bc8120a07b03940de815b040d40ee26f80c4904f07042cf421190ea209a105c211015a082a81cc4d10a0d40de27787fd206b21d440950338dce1bac31d5031810a135425642598b761c32124c259049200ca817c3e10e1940b61ed870ca0570c2415b5029844a0aca813c6fb0bce4096434883790f220da811c4f709f60312810c6dd0df9407e36f86fca03b1bf43638368a0370c6c355501986aa0f9c1e75017844a0c1413a501586360b1a809c4e91a49) (ReplayFast.packedGroup 6 0x81c0e08f912336131c7c784911f1501b6036877b0f470a547cd477b85de1dec73c8383043201ec02a90910f4621943d782a7057e1e3677082891de51dee10c807b00aa0bbc1e582ab0f5e21943d19187086b0a5475841b5808642ba097c1b100aa0e0c097406d9dce3a6c07a81b11eda0f2c03d82ef00da063c0bc878d109a1ec415582151e860a247bd406d808603748574035886a06d47c18fbd1df23e8c6fa8eb900aa0bb403c8fcd0432034c0d78035028e052479480df00d900d601a80d3043201e417680550ef6215a04dc07f01be026a3bdc0d300aa063c0ce8f290ef61d660d780d30eb221943ca8c2b8ad607aa5c3c07f219900d6069821900f20bb402a80351e5205245c3818f10af30ac15388570f5d30ae03f82bd057e3d6c02580a0970f052407a81af00f201540bd878b10af21943ac877b80ce00ec7f94035835e034c10c807905da015406f8035028e01b60ce88570eda0af47fc82a70f5a21dc3b787bd23360c846158ff6806b03d40d780d3043201e41768055170e434415385f90f5e1eb43d9886510ee20ac3ac877b0ede1e3c8aa806700da04c4053817b1eb600d423f8459096e063c81f8ff5004200bc23b4b87857a44423bcc079170d06d621a81b51ee63db46e08ee71d3601ec1e581b101ea1de48b250c780f601fc15582a9042a0af48728f428fcb1ebc3d6886510ee1dec3b7913f02611de60698051079601ec177878b0f1a219442687590f620aac1548007057a44448808f0c82ff03d40d880d300a20f2c03d82ef0fca05fc0bc818f0efe3e443bc81491e1a037c8a047798362034c02883cb05de04bc3bc88750eaa014403d90c710561ecc8bc82aaa283051c3b6477f97c204cc3bf91a507f12f862be914f07f11f96028807b0f161e34432884d0ef61ec409782a902920af48888f0c836b10d402a82f9036a46841c18e791d563634752807903620f2c10c82ab0f5e1eb443288770eb21dbc3ef87e51d9a2f847429121881a0fd25f0c1b101be07045f0840b033a05941034be185f20fd23f2c0d3014e12dc8cd84cb1d960fd476780e3081a3af4742803b00d611fc35885b70a0d06d617c80550fca36647768ee91cf201ec10c81b522a6424476c87a310ca1ebc88882bd054d1f9617c805500f21f940d8807f1f2e3a946e791531e2a037c0ce91568edb07042d88208886b448421a91a10eda3dcc7b68dc11dce3934177807b0796034c0d8803705820aa43d687b310ee20ac3b787df0ed202340c781911e1a05948a08f9122ba102c5f0515d85de0fd28a0c05105de466c7c783f51857102c2db820a8edb0e0c8d38e78886b44846159121086a01e40d8876d1ee63db472682ef07960b041548c358f5a21dc3ef83f897c316c4105476d836201e402a82f90eda376c7cb8eab1cb20f2c10c80f5019200dc15587af0f5a219443b873f0ef61e8c3b78015026609a405384618872118428985f9096e3f1423ec05f08f91db617c805500f21db43f2c3cb04321dd615587af10ca1e8c848476d85f206c403c85531d4a373c729915301a63c5485181470fca1db40e085b117c2083c82e859f01da3ea42898fad097645c23b6c1b105f2034c85181471f36454c78a803700aa01e47d787750b7216dc3908fad0dce466c1e4876d06ce0de443a8f490f36084c162823e8eeb3ebc3ba82f900aa06c403c820b031e45048b884b70aee131c25e8c351f523eb48d780ed091a141a8a0c57d0aea029c61a876d235e21d461b8761063602323f2c0f505f201540d880790aa6102c3ba8faf038216c45f0859f0a260fdc09990bf0fc11dd607a82f900aa06c403c83f70fc21f94432882b0ef61dd4099913f8afa029a890cf831f7a3be47d18df51cca0bb403c821901a600dc16082a70f6643864158769012110d68d5843518573b9c7768e331dd2015417c80770582448221ad1ab234601e40d891a9036201e417c84351f2e3aac1e5821901ea2e1e0bf8787a2660aaa21ac2f900aa06c43c3840b1856034c21a90e11ca603d48a990a3006e3c540a38b870b620fdc3f088650eb21dec035813308fe144c382855097c3015425b84db09be42ec7d485ff1f612e1e214856717c20ef41e38b87185e41543e687f310e61c8436c86fc985706c403c8dcf1b1a0f2c8ae80f5228205fa3c3c2f9036201e46158787227e034c21a90e101ea454c8518f15028e16c4105818f02f61e2443b87df07ed44fe6e783cb17b11e1e17c81b100f2103487080f5227e373c7298f1501a6428c01b81470b62082c0c7817b0f0e21d43b0808ea27f0be402a81b100f20f2c89f50e185f2015403c8ea51c4a0f2c84882c121c20aa2615c56718562fcc8d78c2d06362c84333865f05c61b443848720a35f1a248d6c7290e4546ae8d58ee7070639e28d5c0790362469c8d4cf731eda3a6c72682ef079603d4160817f055244ce899878ca34f06c403c805505f20e0c7558d8d1d4a389406983cb043200dc16082ab0f5e1eb43d9886510ee20ac3ac876f0f7a1da4033806b014e0c8c190808d03b611fc25b86a109ca3a1476580ed0a05468e7798fcd2342468c7bd51a590561f9221ac2f900aa06c48ae84352121468e17c8055036201e47cd8eb1079603d489fd09102fe44fc3d344358f4621943f0442d886a1c2421651a19ef60e0c75848118fce20428cfc8750f0d)) (q (ReplayFast.packedGroup 6 0x6a48b3484f8352454a426c07722dd212e17990d080d70144035406780a2019a034c05100d105e603c817884c70154131409180ee0242153c07b054d05ee03c817a88d3015c234408d80ee0232251c07d0945119e02b846688db015c236446b80ae11aa0bec07902f909a602a826884cf0154133413380a604ca098c0530261128603e84a0811f01dc047409380ee024a155c07b05550aa603d82a8907321b442f47d390da1f4a3c1c86d0f0520ce43688388f6b21e43da473f90ca1cfa3cec8650f39202e43a915e8e6f21d439b47f390ea202a3f8c7f30fe11f363f987cc906320cc418484590b2212a421c8591085202642c88089077216441d474790f61d1a41fc87b10891f9e43d883e8a231f9c288482d8fce2142415c7e7105920763f3881c8ff71f9c3fd48299056213a412c84d10511e5e42687968e7721dc39d47f790ee1fda367c8630d9d207e43086ce8e8f216c3674571904a15c2288c81f0a2100563a380148e871d0c00a473f8e7e005239dc73b00291cde39b80148f67034402887b2a14b0f2c0d882f507e5423e02a9176a0bf03d402990aca0bb0de40268165024141060df91088feb020c3fa50298b62417280bc04d20bd0b2e04182ca895b021425640a180fe0282257c085095d12ce04284b284eb017413a42bb81060aea159c08305650ad604182b4856f020c15b47ad810640a215cc083057111de02f8476827b016c09e414380b6050a0a2c05b028901ce02c8072813301fc04c409f80fe027a0a0c05b028104fe02d813e830f02040c34185810206120c5c081031511e602f847888f7017c23d447580be11d23d5c15722151e7e22390408f13017480b40a78086026e0ce809a80db1cac3864035806a01b47c18fbd227e3ca477c81a71f4601e405381571f991dbe3d582a6814f03f406b805b027a05040e58ff9014e0af415f8f5b211e3f32053c21905da015415387ad10ee1dbc053815f898e14c47fa406d806a057c3c4806d1dda376c7b98f971cb20be410c80c901fa3edc3cf8f190322439415e82c302ae3d44847c379211d1e7e02d81bd02ba04f2036c2ef227e01b47738e331dd23b6403b82c10432430a036c2ef00f206c403680550f3e373c7298f1501a600dc2068191218a0af41628f490f663e6c1bc8147211f013407e805b027a050405985310a66410c12d80330ba211323d9d13900cd1e7e02a81b100f20bbc02d83cb0432056407e82ab027a05043d687b3039621dc415876f0ed21e7c06980a701a601e484782c122dd423e73984c70a6239b23cfc2ef1b4a1e7c6bb406d80f20bbc7b68dc11e1a39341e580d3032200dc160806c8f13057c01a87891dda376c7b98f9700f206c41e5805105f2086415587ad10ee1dbc7db908f1e320344053815701fa016c09e814103963f2c26385311f89423e02d81bd02ba04f400d80f3225d1e260af80350f123ba47b68dcf00f206c402a90a51e2a423c0ab8f9aa19b176c019508f81fa012402d813d028202b4206908ea14b42940ae8f9aa11f0bbc069807f0a6214b47d48faf098e433484750cf8f921ee642c87b88f13057c01a914102b2016c3c48055043244846cc8ed901fa04f40a081cb1e0202b402481ab01a601ec177807f22ae21dc3d690cea2af1dbc05384c70a623bf28a7c049215d448610c805500f60bbc02d81b107960aac3d688770ede1f7c07e813d0282072c89080d3014e453c2068f3b098e14c4799514f83624572890c1b105de44846d2478980f60bbc02d8dc11dce034c0d883cb01fa04f40a080ad03963e448a788770f121eb415590c7001e46628a7c0510ede029c26385311f15450601a913f82a64292897c0df00fe45f43c3510182ba3dea852c1bd0f4f016c852415f82be1e9a848c05b037a056c09e47a7852a3eda0afc0352122057c3d1478f85123d220afc2ef00f608643d3878f02be38cc76c82c121870a9c3d688770f7a430a0afc21905de057c72f8f210f3f0334160819121c9057e10c815f05820afc1448e4482bf057c177807b07960aac3d688770f7a1ebc432879d218638ec06690e5008a1e7a872c07b07960aac3d9882b0ed21e1c002808ca1870bbc872479f831e38ec07e812106ce0de4782803d047d1e3e861821900f6015417781b107960aac3d687b310ee20ac3b787930f1e1e7c3c3817d01e60a54177805b1e42055406b840d03da04f405381cb0aee3f9a3cfc0dd031e1e7c15e82950f5a21dc3de82ef1e42439606b840d0641438e15387ad0f6621dc41587bd0ed20c84046840b2301438616082bf1c89430e14a8ef28f0f01ec0d883cb0f0e05e2848cf6d1dce1e9c7868ff3881a035c1e582ef1fe63dea81fc07b0f2e1e4c42688770f621e248b54ff380f60a247a18215057e1eac1554857a1861eb23d3c05b037a056c852406da25e0aa201ac03500da058a21acf5b05123f320b1c2951f9901b60368eed1ee63e5c755807903620f2c17c8219070630d4155406d85de01b40b184351dd23a94729807907061dd43bdcf4905123e6a3bac0cd00aa084c162803d04c643843d34435886a0e0c10c807b00aa0bbc3ba8e330582438a3bac383043201ec02a82ef07961dd20b1c2ef1eda3b9c74d8e4d00f606c41e5805301ea033416082a90f5a1ecc43b882b0ede1ef43c780a702f2063c0c88f0d01ca058c87383210816) (ReplayFast.packedGroup 6 0x30ae2fc847d1cd91dbe06982eb00f60b0401b90e28267065406980a7006a026c790813301c63ce43d58e85035e1dbc15f828b1e091dbe10c805505d601ec1538f0d21be1a8c86b913c8afb426c6154133813600d405381950f563a140d781330182073479d804901a642dc10c805505d601ec15e82a71e1a437c350913d098e12f479991251e7104ce3d58e8501ea06bc02480d304320154175807b0ede0dfc84787a10f4a426c85490df2092448c1538133096e0af42898099031e05ec2a9857d1e761c6c2cf8f3d0b5a12fc79c476f8f563a14024807f01a62e1c3b74e9b8ad605ea3b7c1af04320154175807b10960a9c3b78f0d21be102c89e8e9b01761022872d0e5216d43fe0bc91330555439616d90e4a1d30de47c782db05b2439620e870ca1c33ce425f90d7897a3cf438d8f3aa1ab410c12d50d3a1ee01aa868cb87054d431e06982eb057e3ef2861c5b90e1939363a387c2832b39340ca80cd1aee0a5472f419585d6431c6bb82c1032a430a863c295051a0bac8708e5f032a3d52862c30f0e39430e6d9828b1bd142ee21f85e49fd310ec2344e4d81363932388c7111fd14286376871ca12b199c16f42e1807e37e216ec2e10e160b72726ce4d1b493c3617590e9054d3a6e25b8677018a0c3c79e4e4d852a3c82615c4c722451df6847877d20bd1e3e18780c4814f1e3c78680d7006a029c6e08c2b1c9a0b040c88037011a1d947bd90f700ce05243d58e9a985730ac7bd505d83de139c1934c2b8f5630ac74d4f878ea21b3a615c14901ae30ac15e8f8f031e1d64033803b1f0d1d6607a8149034e1d548cf875902f53e3e02480a09857052402880d7034e0bac03d81931856001c15387af21be43dc3de913d22b20c8c25b847f09ca1a847c780e30a0530ae0d380d7029203d403387550eb6467c3cb8c2b02f5107620e872707913ef610a80391f470a9c8b680669f23199c1714f8b807a08547a1c08d225a0a9a4b7c07b057e08543b7478f806a026c7bd8e4d0f1e3d0c06682c1037e0bac03d841b0f5605941448e9b1b82014c0d7803712de02c40768f8f1f16063c04687650ec21da487b880b0f7e01ac27283229f173e3c1448dc102ca4174105802f0a8614e42d88f8708ea3e442438f8b0a36335a4b7c03700a6033416082eb00f6081c107818f011a1d943b0876921ee202c3df806b064613942db8f8e8f1f033416082eb032b00f410a82a722921da40ca478d8366202a3bdc0672142417a1fbc72b0dda162c38e41638f9e1f0a053c2951ef500d601a80a702c63bb47cb8fbd04320bd40bfc3cb06fe1e320b1c163014e00d41fb817f1f463e6c7298f15081a3ba40c887751e9203340d882ed06fe1dec6e78037109e1ecc84a8ea5028e0af402d8395072203f402683790242068c82186d707b625bc12d477b9ca63c542068ee903221e3c3bac2ed019a00f4162909487ef00d4053817f1dd2058c72987751f460dfc3bd8dcf07ee3e6a3ddc0ed0a010fde01b80cd07ee1e843b190bb1e921eec04750bb806e03343d08763058a06560ca808c87ef06c4176837f04c6099c1098f490f7600dc066807905da015486a8037019a0fdc7c1c7570ec6023a4b7c5d10b9e25bc01943f787ee01aa3ddc18f1f051dee3bd80cd05da00f410982c504c61e8485587630f760234190818f081640f23bacfa307463a941bf80cd05da06c403c80f50eea373c01b90bb00aa098c3d2909b20921d748918133096e144c035874308fe116421c84751f511dd617682890eea3d227c1c0fd20b905fe053821905da058c01a837f02fe38cc16083f3854e1ebc87d908e82ff086417683f305560a9c1e582c11cc9058e053803506fe3e0c053803502c63ba47d181b101363c541bf8fa305da3e6c0bf82632177084c1458f4882ff10340bf4ff38b6216dc7d784bd1f590fde25b85f908fe116c7d4853108f5026e024809a82c7029c176816300aa00d41bf807b04323fcc1fb8df51df23ca4069884f034e423c75c87a12136437c89182a7057e3d6c0ac80fd009201fc8a28ff9098e3fd47e680fd00b60e541c886d72086112401950b98556437c3ef43f784320bb41bf908f0f421e9486f87e305560f2c76c840d03560fda859c6f507493fce10c82ed06fe037c7f9908f0f42437c15382bd057e42e47ad4ff386fe037c10c82ed211e1e8486f82ab054e0f2c15e82bf21723b820b1c0a7006a0dfc0b18f839f7a3bb47cb87a385ea0f2c10c878d85560fce3d783aba1f6098a1d1c3a30da60eaa0b1c1630f450aa613390d308d105fe3d287e307ed058e05382ed006a0dfc10c908f0f42437c15582a7057e058c1e5878c814f00d41bf8ee71f063db47b983cb05ea06c40538e4d058230d415440a79dce3e0c0d88f6d05ea0f2c7b9803506fe029c6e0817f1e1a10341f987df21be012415582a9001e0af48a1818f014105fe773817f1d364404773817f1d3606f40d883cb033a037c17a8207218e102c3d887e307e5029e7738f831eda3dcc7f980a71e191dfe0dc877e8fcb06dc3f2473d83661cf23b7c2eb0edd42b617a90e4a12b01dc862504780ee44aa43dc077232521e602a909490ef015485d48758196435a436c05f208d219606d918c8013015c0044863835242ca3c3c2f50f0d0a9603d82a490c303548ba485f897a454242dc2f922e1216602b90fe90a3))) (q (q (ReplayFast.packedGroup 6 0x45640ac8485027e14c47ee42d9a18e3d5402480d7216e086403d82ed00aa0af416c82a71e1a212c86f913d0cee1c42230d0f903d50b6e0d380d705b602bc05680e31fca0b84033803b1fa90b8606b807b05da01543ae42db8092069c5c3812322850a2606e8133014e09040b4849a848300d412082db1ee63bb47cb8e5900f20b8478c81a701960a246ed8f49006e1eac2308eaa851339647b982f31dda3c640c880cb0eb20a247a8475985863e2a170cf9704323bb403c82f31cb2106c1708ddb019200dc3d581651d5606bc07a8ea5031e373c16187589d4b06fc10c82f300aa082c10385b70b6202bc0588fc91f96442425e87550ee221e4035873f0bf211fc22b843908ee3f126e7c03701923d0a170c41b037e3e5c1798e5901ca0a24820816d041e3d440c782c31f16033c2db8fc885b7090401a80a705da0b6c06b82e11dd238cc10c82c1054e1ebc87b87ab1cf20a546cc80370292019a170c2e11b9e394c78a81491d493c5601b819101ae3e0c0334ee7869e0f3a6e7c2ed0432373c01b8db29b9f1eac17680d700f2069c71280f5185600ec7344c2b8292086402a80670eaa42d4855880b0e6e214486d84b70872144c2328c2a85c30b8414a8dce85c33b9c14a82e11aed3b9e10c82ed1b660a546bb4db381ae06441608f4285b7029c1768241006a0b6c7748e331db2086416080cd054e45243b48db3109a36626d9c28920823b840c78f8a85b7029c1768055048200d40998e531e2a033414a8dcf1b663a940a3841b037e01e40d790cb1ca600dc7d682db10161d5403584871f4d36ce14a8dcf019a0bb46d98ea58f563a926d9c03700ce1d5420d81bf00f201540d7880b05b63eb407681651fe6083a053cee7014e3db2120c035052a09047b98eed1f2e376c04d8db31e313d9626784749b673d2406881a71eca36cc03c846181ea11827b2c03b1f811186179821900aa019c3aa90b52156202c39b813108c2436a7a4c1491b671eac755475985163d4220ec4cf0a010fce35f86b90e19090614a803504823db47748dcf00aa0bb403c80d30f563a940d780f501363c54427837f07e63eb43ac8f4906f2012404e82d902d610723acc14900aa084c8aa803910c61d543ab873b096e42d485584390262099428984630bf211f47d443f38f563a9477481af00f20b6c0a4880b0eaa019c01d8fa685b712fc25e8fb10e363eba16cc2db05b21c32120c75901c636cc14a803521c609046cc80490f5639e40a481a9170d09063ac90e301ae36cc01a83f30f563d940a484970e0a090415f91388483086417582a710963c343d785f90d421e7431d85e105163a4401c82409ecb01240d380e3170f2e1c06b80e304320154175807b054e3c343d790df0d4243dc89e9159096e11fc28147599eca037c14a8035229645047b280df229636cc01a875907e51d763aa875b0eba202c88487970f7e102c82e4759834e031c10c80550f5643a43d580c721ca45440c7828b218e3a443ac915380ce00ec7af5151857a3e3a8a5c1331db1450e5c390e5834e035c10c805505d601ec153884b21ca1ebc86f85f91d9643dc85f913d01ea456442884b708b611fc289847b20093d9614a803521c63d948a0cd990f5639e40a490c705163b827b2d0e31b6600d41f98049034e035c10c80550f563d94874c1491d9643a489cc28b1d2143a6175807b057e00e41538f0d0f5e437c87b913d09ca01aa7b2c21900aa0a2c86381a701ae3d945c390e585d601ec1538f0d0f5e437c87b913d09ca4562871c13301363b626d9c0a71dcd126e0218073034e086402a849b008601cc5c38db2a1a300b412d4db381ae0bac03d82a721be44f47f284bb092a3f721f9c133014e00d41f980af015a03740718e0901ae069c10c805505d601ec0ca91231016426c8a487bf0f22098c153837f057a10242058f8f064e063c35181ed1c1a169c87143f382d60fca3c7c7130e190fce01a80a702660a5402480d7034e086402a82eb00f643443c78e090f56363407a804905d644e46d9837907e606845c3821905d60a9c3d790fb04c60dfc87243f38092086404c90e9057a0dfc1f95139896e086402a82eb00f60afc42582a71e1a17e43d786771c1a1c6c70584c71c0212346fc8477008210e439f478f809201fc10c805505d601ec86884b7097a12ec25f8e0b1c0238340e6805f0f1d4346891914921a144be2bc85770262452c0bd512b8b5a14a42b4859ea243069c3d787b121be42fc8588797227a05ec0f584b70aa615dc2d08e0b039a1c6c2cf8e0d0a2613240988e010a6a3632340c8290d01438e38d8e0aa18b0dfc1c9877d1b193e8e8628408832b12f425f8e0b0e363832099c0a704320bac0ca80d302663e8c8908e3a9f4704cc0ca80a7006a3e8c05780ed01a6086417590e31cbe448616082a722921da442650e3837e034c175841b0f5644243b090e305822132871c1bf00aa01ec7388e25035e10241bf908f2136448c25e84bf21c5442e03380371cbd442610c90ab2203098c1bf84089f4704cc0ca80d3014e086417580352202051c0b28e5f058200dc7d15101837e034c10c82eb0ede440472f8e73837e086402a807b08361eac1078e250b4206bc2db85b11ce239cc25e91230ee6426c4128263025a160a880c219037e1dbc8638e450516397a871ce730e3639d286bc53508f9) (ReplayFast.packedGroup 6 0x3a423cdc2f30f361d5410c9103054e0af4070889f809242da3d9c1eb01ea44ba3cec2831ebd1e6e8aa829102b736cc7aa4155825e055401a8b8702b61e4e71982f30432117c15382c31dc20a0c779415b9df2056c0d58ed90f261d548aa8ee1033a44a23c9c2f3043242ac881908f07e20aaa0adcef902b63b6477982f304321e4c3cd87550eb642ac8818797211e458c155479ba2aa0a0c770479381c20bcc0c791291dc23ef415e809e82b73bcc0708ef905e645cc73c819d02b516ee376872b0b161c820aac12f170e00d40aa80e101d616ec7328f2903220bcc3ac8f5b05063f3239ec037090e3e0c03445bb85e608641e5845f05550b4672281911e09056e0de815a82bb072c09e415b884a05741034155825e2e1c01a815b05a206c478a81551cca00dc0338755215615de847837f227d05560d88f1505e6055488842d1806a2e1c097815b05e60864168845f05560f2c732803700ce1d543ab90ab0ec6423c1bf913f1e5212460c8808e88bf1ebc87b8067007600dc73442d1806a2e1c097815b05a23f3416882f302aa444479481230626012404c818f0922117c179821922aa1d548559103211e436c15586e3079a0e24839840e89231ecc14180391eb50b46179821907963964155818f0f5e44a487b915522a5056e179821905a23ae41e58e590556063c3d790f722aa019c748803702b50b46179879321460e0c7e680f505a2117e1418f5a85a30bcc8518383043201ec02a803922aa1d5485a90ab10161cdc09890db096e10e4289845f0bf211f47fa415ba25238920aac2bd05a23ef47ad412f970e00d4097815b02a9065626584bd1e061adc77f415b82b602b407380eb01de36947048491034e0c04179807b00aa15dc204837f20be41240ca87728aef10646f4415b8526056c248cd8d072637a20adcde9083203d418082f3043201ec02a815b1b4a124489082a7057a0d248628409039a382c39e84cb097a383435b8e088923056c0c98da4847f1e6c11f439383920c0420c8393081110d6331828f8d1219720bcc1a7035e3a120b6c2f3043201ec02a877121f644020adc1bf083e0c04204837f0ef904be5c382f3043200d409780e701c203ac6cc8df51b4a35dc78a83cb032205e487f412f806a04bc0aacd99051e3bca097cb87043200d40ad816d025e05546fa878702f305e400281b58ec2023a0aac2f30eb20a141478f54825f0bcc10c818f03223694794804507960aac3d790bf0f3a04bc74280fd02aa0a140908f0506ce00f4161823e82db0bcc10c8491036a37d41e5914d055636343d7816d227d06d61798759086a0bcc10c83cb0f0e0aac07987af21f606d424d909089230bcc10c818f092237d41e582ab0f5e1ec485f87e3025e3ba46c681bd02a6081a248c89f05e608641e582ab0f5e1ec487d87e3036a3ba481e41b5851e4684847415b970e0bcc10c807b00aa00d40da815b1e2a12446fa8d771b4a0f2c8a6807f207e0aac6c681eb0f62437c02d85a1216244f40be84b70aa615dc70581cb20a60314700830309923832248c2930069056e0da8b8705e6086401a815b1bea35dc1e5914d055636343d881bd02a61f8c0ce8ee9040d056e0da8b8705e608640ad8e6507961e1c8a682ab01e638943d7909102db43ec24d415b82da06740ad416d970e06740b641b5806a2e1c179821909223c540da8df51aee36941e585bb05560b5416b87af0f6242fc3f1812f1b1a1c3439583f503be37a40ab8a12836b06d41478e5e913f0a3c7e641b5831e06d2248c491031e2e1c179821900f601540ad8df51aee0f2c0d8807f05561ebc86f90bf227a04bc25b8d8d00b646720adcb8705e6086403d8055006a016450c8e65079606c415587af21be42fc89e812f096e38940de815b113e031250cc2f30432443415e82a70f5e42fc19a903d051e3f340978eb08f2706c40d78eb88923063c5c382f3043200d4181816d092237d46bb83cb0b760aac16b87af0cba42fc50c812f1b1a055c6f444919e2a0c0c179821900f6015478c87931cca39d41e5804505561ebc86f90bf227a04bc2648e251cda055424880729e330c0c179821900aa1e4c7a18e708f27063c3c94f158362069c79445bb831e027a0b6c03505e6086402a8f4902da00d418180bf041a16ec2d9872282db02fc1038035060601ec0b68f430f2637d478c8e0c8f270ca4886416d806a3fdc7048e711e2a0f2c81e816d05ae0e8c8d087929e930cac2128e5f221a37a27a1c07b1cca39d478cc3cb036212fc8824f159c1244347384f0d819200dc0334eed81861402774c40b084a42941bf913f23413aae396871e9d4b07342044e5982f21d540338005000e1e1a0bcc3cb05ea467c8818179001e0aaa6d9c0e100960b4485b4179879606c40bc4b87806a0a447bd47938cba2f9a3aec301039a465a099c1cd0265090621d8466806b090401a8fb68e2303f40a2457d827e00bc23a449b86fe423a1d0c7630f250b8621d873a806b090401a8f9a85b30e841cc86d68513136c86b4133861e40ea053c5cf0cbd00d61208ef3014e08641768035048204cc6d9803f1fa900d61208ef30482397c09981a701ae01ec05382ed00aa090401a82891bd20b640a381491d62072407e813d027e45141bf85311fce0b6e847857d1fb90b660d382db01ae3ac40e480fd05b202bc0718fe505c2)) (q (ReplayFast.packedGroup 6 0xaf4847837f028214cc1558f030bfe1a12155c0bf01de1adc1a484270e4106d6298848d02820e547b2416d81fa451478082f300aa01ec09f85311dfa131c891909b02d905e677981491cf21eac77c81ab028e03f48a28f0105e6015403d84bd0b4e448c3b9909b104a423c1bf81410a26160a0b6c0fd093604f20afc1a507262e1c179805500f604bc0a38035036a057c0b6855d01fa1eac0e4813d027e3f9c790837f0a6206b416d416d828e451c26881cd060205e415581491d6210640b6871b1d9e13248958ec4855707343bc84d1039a1c6c79e84c922563cca0afc035025e2e1c1c981a5079a057c1488fcc82bf051c0da815f039e03f478a821900aa2864155837f028214c429985770eb2132c26390088eb3401c26490108aef030407786b70f3a1c820afcf1505e6015403d81470aee03f409e813f06fe43f4155815f1ff10aae1798219079630d415545779e2a03bc10c80550eb2286425b857702923b3426584c71d9e3b1435b91248aef0f2c179821900aa01ec7428e0b1e750f360d28035025e2e1c1e683928a6b177486643cd828e451c78a87590a6a36320dac3cd036a07242aec7930a6b05241488eb0836b0f34179805500f6051c29a81b501fa1eac09f8fe71e423f9428981ad097a169c3b988250aae15fa0dac30102f206d40a48eb11cea15720dac301036a15da29ac147228e0f3418081790a6a1de40a4855d1d611de618085779e42157620c816c8a6b43840a4871b1e090f36179821900aa01ec0a38f150a6a15dc09180fd03961de47fb8f291ff212f42d391230ee6426c8a4882505560f3484790db06fe1b8c1c481410fa2144c298857f1fea15742fe885c8ef3086402a814714321e8c1bf81410a621c5638a84bd098e401238ad00f0976401a2bbc53501823c54179821900aa1d640e783cb14320aac3d790f721f636340a48ecb09763b14294857700763af22bbc2f321b601ac2fc847f08f514d678a82f30432015403d8147062614d407e813d027e0dfc28986f50aee1e8c7fb8f291ff212f42d38fcd2246202c3b983910a62426c8a48813104a1b5c7fa8269055615fc2df848510b218041e6855d107213d442a86a68aef051c8a245359e2a0bcc10c805500f61d641e58a190a6a39d407a814907061de43bf8f3a8a6b0864179875907960aac8a487691e2a015450c84b70a6a102c6c6814903b63b2c782878709760c0c0028ec50a521c542bb80e1011e38922bbc05f018a00ac03f847d1c4a1f542bb4d8d84320bcc1e582ab0f621f8c742838307f11d6679481491d7114d6179821907960aac3d887e307e906d679c84bd1e75069601a81a505223bca0d2c03501d62e1c0978147036a14d46c68035025e2e1c29a81b505223b840d281bd03823f34179821900aa01ec1e591a11fce37d47584577a15a0af41a4453585e6086420f8da4836b00d40978b87072603ac1798219028e14d420f81bf040e06740cf81b501d6051c20f81bf041e1cac103818f0602397c3868dcf0b62102415e86ef06921abc38e41b5837e107c18082f301d6051c103818f033a39cc8848037036914d607581471dd215dc29a81a5037a07043ac8fcc8a6b051c103818f1f9a086402a81b114321e1c07980f51fca396475884bd027e14d47f3457785e6086402a807b0aee06940de81c10eb23fdc7fc84bd2246452415382bd2222399414182c31eb51d66179821900aa0f2c50c82ab0f5e43ec7368e748aef03ac1798207031e06746cc82f304320f2c3c382ab01ea1ebc87d85771c4a1d641418e909e0b3b2c25f8ece9dd30bcc10c8da5884a36947e64df581ea37d2770c0eb028e43226ccc2831b3139d676584bd1d9939b61c1908e9cd3011471d4e599f9a3f947ee84bb143139160c887589c7712740394e0d86020d22705c0f5070637d63bf87789b671bbc38e4da5879642e47744d999cca1d647ad439587220e54211c4490dad0966888819d05ae0b5412c8423041536360df90c89aef01ec17a90a698570f7c1be4a1980f60bd41e591048f670a447cd412f825e0e4c06480350f660a4472f4a1382de083a3d9c12f0726034401a809b0f251e7639585048f3710940b2825904151e4e1488f20884710ac211870c8efb1ca43864393806a0a4c1488de885a30a4c6f442898d221c72097c12f1f360a4401a41958a6205020bbc21322aa427c131415b86b60df20aac49500e504be5c38035025e05540ad879302b63bcc070830105e610641418ee122aa05dc3aa81a5221105de18082f300f601547de9155057a1d541a4880b221206540e68f0082b70b440d981a705e6086403d805502b60e4c0bc8e3b1e7600dc03387552156440c86d82ab0bf205dc39b871b08723cf42ff82891e650e4e0ad877d05a2069418082f3083e0e4a0adc77d05a2056c0d381a506020bcc8aa87552212107c790477d85a2069418082f3083244243aa915500ce00ec3ce445f832207a2168c79b08be0b42248c4bd10150b46168910b0eae1d8c72f8f21006e124222fc79b05a20c04179841f037e0e4e884875522150b46180841907261df4141821905e6117c1538a1900f6015450987550eb6202c8848797039a3c141688e910f663d9a50cc2f300f600e41618e251c7603d46154a13a2aa019c01b8e448efb0e4c20c830105e606fc884840905061d541bf91550efa) (q (ReplayFast.packedGroup 6 0xb7203ac075111e253c72388c10ada1f52447c56b0fab3ec44a5407580ea151448289a280eb241403a89c91f6215ac4dd429d8dd61f5214dc3e50e3d02261628e4e80eb235403a808905360f6c05b80b300fe020c0408fb10a7a068c470859f1cc63bdc7cf83cb05823f4420f8fba8537022403a88d51f6214f446480b7016602044d2859f1dbd022604280810ae6159c03a88d501120a7414d8909010a020404180350abe02cc05480810a7a15344d488c9121e22a214ec0b30152020c040829b0a7a153447089a9119222a4104829f02ea0774769429b8a7a2692044c3db0e5e02220b9c7db07a102262b986e70111022e04280810acd01d603a83db0a261cbc05b80b30dce3ec42cf80898e3a009c014870d023a1ab41b286d70c9217bc33740758a2602dc0598fb10b3e247c46a8fc5015200ac04085490a9a11d41048895115a04b473b8075119e15d446540758366021403f8075010605d40b988e3111e26cc2bc81dd1cfa38547428e8305360a74044808b08821d02456c8ad0aea22c244ac0811dee3e5444a88ac9f2b04b475a4edf82ea3bda76ac6b10a0d242605a80290c5209d2482c9051212231c721cfb1121538c671882c31dbd24c61018436924b19c4391428f8cc60a3a484ce4712521b7c723811d21062422482c56f124a3ec4482856b119524167d8811d0ad64024482492d80fe02047d7490f8412077476a48ed90d2235e3e2905491ab0f1c4d189311c8623b446b83bd20122352476c33511d9242e2b6899091db0f6403f808305c60b74333866d04620ef447686fd10d220dc3e29117121e3f2c48548ed8d8a1b7c476892d1ed3445c2f38edd90761f22721c3c71c86268a72bc3d900fe020c19e8fcc9ca30d3488a836c92630f1c4d189311c87390c48b4e4787b601fc0408edc9c870ef44788e2f869a41fc80f4e2b8f8a0daa498c3c713463f147fc83db1f5a07fc4988929124b3ec42b5892492630ef41ed8fad084a106c498807f010638ac717827f1c860b1470d83831c8d390e74f83831ed138be03f80831f2a0b147284829898a1a0e3418829224538ae1de91130f9a445c47f4931857a021403f8019010600a414f8e2b0796395c4988e429c570a7c15e80850032020c0148e2f1c5624c612d80a71262403c487503b804e00640905011a0ca445a807d115222d402688a90549caf0b0c15f8e569e9f21a43e291169c5f01fc04082c3057e38ba721ce4305823d3a803c0850102161c2b34edd83fe068a76dc6e520d938ae03f8083010238ac76d82c11db93fe60138019078a0ef40904ff7866a0b727fac72d0e41182630486d69f930f747e44ff38cce41427e6c66b05c51f7642287dc851f0214041828e9f97170c2f34fc984960b927e2c0b3004e051429f813c9f831b7c7dec3891f6f1bf43a8c75110e53ec604280810ad13ebe1ed81f90345058e0b183889f5b01fc04081a29ceb0f6473a4fa98d121b0a7d3c74508cd3e6e36286c90a413e5e115822d0dad3e2e03d82eb22453e0e04e83e1215d1cde02a82130e6d3dce2ff846a9edb01f4261880a9ecf012407082c9216d3d7e0e281849eb703ac0e080c49eab137423d4f518d823d2626785029e87087c1594f3d81ea06bc029913d0ee243cc39d90fb08c609a279dc86b20393ce62e190269e6717b4794d0250df53c660df8539041d17ae2e185ea9e2b1a9c782c74d10dd3c0e3d9901e9e0312b43304eff89ba1c7230ac52908921c7430a84769dfb00dc0474ef98abe1282779c107210d3ba623f85009dc31cec3ab4ed980a642f2767c72b0e39215e2eb86f30dad0c86175832110ae44d2050c5f70cda0282766c5310386040c0a24ecb8a523b1626d847a9cbf135472f4ebd838a0c1c2044eb985ae038485b4e91a0ca1fb273cc5c10bcd39d619a84369ce7092c1be4e718e5e1c32736c0ff03093996331870c9cbf111c23b4e598f9a0da2719c6f50a6d389637a83a69c171cc43864df587ae1c326e7c7db20ca41526d2c5cf0cb136660ff84309b1b1ccc1a18436986b1ccc3864b878ba61744019433f80fa01ec322432d865a0cfa50cc1f30b7921663498691018a07cc27e85bc904b1a4c06247b3a24e10420f9c1fd03e603123d1c30f0d3d1e761a783d48f37087c15a479380fa01ec323478790d621223bfc335085d1de626884fd0189191e2e186468eb3136434f46858dda1c92006c055100a200484d8771001a09922c8c07d098a202a2bbc07f01be03122aec3cb07f1126e3b187fe884f11a420cd18500d50f360e080ed23290e862ea8658872b00ec2418469230a01a21c9c3030d6e0b6e269869e85ab02042c68587018a00840c342ab8b22158a12cc1c3020606120dac08d074207aa0d2c107030905fe07f81bb032e06120bcc0cf007e0242053c665014d04be2b18188806b00d409787b282bf1d54035412f825e00d45c3815f018e0e4c06880d501921e4c0bc817f028e096472f417f82fe0694719417f884a0bcc10c81a5036a38943d5913f02fe39920dac14701ea16dc107820b037e063c3c38e64834b44440ce82d705aa1e6a0bcce711fca051c2129111033a0b5c16a90c3041505b626e844c82bf2e1c179821900aa01ec0978147006a0e4c0d2815f1db205247798e7901fa1eac8a28ef91e0206ac0bc8eff02da06d477e84c72246426c8a48829054e) (ReplayFast.packedGroup 6 0x375421d84c90bfe035c006846c885313ac212847f017a02ac02e8059028e05ac6f58dbb0a0e3b542148dee8147109409484eb014619de2d5882f0f06054443580590dfe22ec0b581671b3d180602e80591b79028e23f80bd0156109428080a2885317fc31388d0814701642758e0f1bd604a40b58dfb0876010421480a305223772051c05b00b2363c0d4805d1b86084c06b80a301ed10a602c807700f221f46bc8d9b03ba066443f40f785da013c89e9123207e1cec84d86010bfa03dc07c82630e8e42b443386f91175028e02e80591b860bb402d8d8f0172013c01080a308b613041328e090f421cec07a8d9b0ac2421a212c4eb08fe017402d905f02d641cc2148483084a03448368f891d7e084c0a4915510fa1d5414890ab1f860bb4431845b04c914ae03c8874884b41b40b580b9015601747968f8914260824212819d1f86102c0c787751cd510a6094816b0aa2144c05e80b90156017c02e86770852141c7c68f350522284c104819d1f8e102c0c787751cdd10a6094816b0aa2017c836900b1e6a14ac5098c350852106c356871e8cef00e409480bb00be017402d8021002e008c068867710a21b041f983770242063c0d0888707c2066c1bf82b311663a6477281490ef522ce02f805b009e22cc7118ea9208e3a8a459c0d10292213c3bd8eea90a3034402f805b1d8e052445d91550dfe1d54317862710ce42d445988b510a2170436d80f701f21d1a33bc0d1025202f4055805f00ba016c2838f8d1d8e084c0a488bb22aa21f445b86ff0eaa0a4443790ab1f8e1d34176886304ca19dc352507388fe417c275907309060a2c02f906d1ec541ce23f84eb20e641b47b050738516417a61aca1320e630d2468c8b5022615bc46850b98f8a0dba509c0b90156284a82fc05f08fe13ac83690499fbe3c9e2418fd68d07068404c44eb80be016434183b302d613aa6f8c6cd0d8e1482275c4eb08fe04a42a844eb9be2121c34184e309d6017c02d85131e4e051c77d8ebb1ee705247954efb817202ac02f805d00b60824107819708363aec7c28ff110b63bea793c53f114937c60b58df09e37017402f80591b7e0bec17c8e070e3637ca6f8c05f0d06016402e8dbf00b6362c27184eb08fe04a405c80ab0aa2144c2d48da30412083c20d8df310b6065c6cb491b8c760a4414585f91bae36bc109903e91db45ec25046838902121427184eb09d211fc05e80b900b200846f28dfd11da167c2898683210e3652341c05900b6362402e8dbd009e01e40d7885b1be21c6c6ff82fb0bfe1a0a476c0591bfa04a40b585930aa1189605e80250c49228622084a0910f0ddc1ed811307911f1e2e085e48e8b23b437f45ed847217b2312c663095d109e17d82ed1bde1acc6ea4129817202ac02c90490c4a1c14094854d041e109c24286e989023792213c54d0e0a417437443b3a14e379a094c1290c72153445041298e0a189402e805b028e04a41d983a307ca152449d895720be23d43e39054825318e405c86250156051c10787052092017c02e805b00b2013c443905f12363c7c7838d9f1cfe3c9425d838301aa04a40968f1b0e363c9c17d87451ee5004e0098007084d25f61dd8549123524ce2a488a08c4b1894824854d0dd124be1ec833d086d1ba631c86350dd22282312c70520821c148248625125e1214243805f1fa524be2a489768c4b152429e8625123642f44be46258a7a1c14824805f00b242e427490c5217a24cc312892f08ba379a85ec12d2179431631a89aea17b1c1402d80591b0d42e649389a700b601640968d86a15b04a40928740a14f12142438fd2a14b1d543fe8466a147126c047504f8cda1c32374c8af09d222da1d9c6e90766413a1cac43b072939367268368a13f22b473c50918fee114a83ac1491e4941ce05c80ab041e0f6c104506d817a02ac280505f930a22840f28956a0931c1431c853d0a9a02f405c80ab00be016c02c86290c6a141c7598fdf1bd6414c8248fd7041e120c820897d025a246a82ec05f00b601647578de702923c7a829c8b511421174453504f80ba016c1ad83a8a093016c02c8eb31bd605247914ed5817a02ac76a504180ba016c1ff83a2801b0bb4006503f85da21e2004c00904c940f60d781b120e94076839841082c314c40b0813ea01f084c17d8264a01313bc7fcd0d3102d010e02180dd00e53fde25c8ff58942114c3fc880e9fa3411423b4fcd89ba11da144c72905113ebe377871e9f2b0bc406687709dbf06e417e83f89da7014c0db91229d0b112c36b482d820200741ae812082a7054c09f47a98ac240c233fc1991cd90c762ff807d0c7e086443c826510961ea418e882d0cfd39f60f287b38f661bfa731c19b1cd939664d486d69c9f0f844ddc1a301fe421a4d4c4d90ca2112c25749a5907e1f0a4a9c869106e17924a8c68f129f1bac38e494b8dea1b5a48fc735209d245e2e185e4921f1bbc1ff8ff49213158c72f8536920b241441d85e70d8a1b2c87649058f9221bc80e48e38e161c1c88c48e18e16233e44f81a2919719cc2e38640919336ec7bb84831ef123067b58f7b0c7e3e02454c91700ea0f6403f8083115208c419a824b049e0b8c47889510cce0d344a988b18b86179c456ce59107922a603a807f01063fda447c88f00e9225603f80830cda095c172488f80fe020c19a87d58496))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac00b80230d76198c33586ad0c4a3efc15a90b720023fec7d28e67043211b631f876e88af001402f8fd302d62292214c57303a209a639585bc81ef017c7fe8705097a03540b5805b1d7611fc2a885131df6218c2d38149115d028e23f906d000a017c02d8ebb0b6e3cac0a484e11fa605ac2448705101222ec032c86f0dfd018e05e80ab0a0e1c142a8805f00b61c1429b80a307e61bd41bb83c8800b1214241800708fe02f4055805b00c6115c00288a720a6146c8c18ebe800b11fc0038483090a115c03180f70e0a154426380bd0156017402d8065000a3afc74b85030d7e1ac42db80a307e618047618e8106ee388417d85ff035a09a41e4400580ca018c22b847f01ee1c142a884850906001c263805d036e146c0a4888d13620a2c14884291f123d847e18213000910a605e80ab00ba013c28186b10b6e3c242148f3081ef1214241847f017a02ac02f805b20923ab407b8501029216dc78e4457828e05ac07bc063090a120c003847f017a02ac02f805d00b641247568f770a061d0c3608fb280c7001c2b9805f00b6003a002c00508ae40fa007c6ed0a6d001617680d3009e00143b8814700c6200407b846d001e097c87947398e7213ca455c21304c5216e14f901890a31b4c29b4743898e013c0db851b111a001606982ed10163b643aa800500cd1a0e010801707ba0f84090416582ca008400b8377033e0482300c0ab002e3e0c04e85af8cd61c32222c0ab002e1a0a1c2c0bb00b2008c15e82b3070a35ac15f8d6c875743ac837438585820b146d542d5935e258c18d88de801b0b0c6e44007801a11fc02c8851000e16b42db8ded1b52016416a82911bbd0b5602d80591b2206a40b580bd0156035c16a850301471ae405142d580b201746e282ed0e0a05ac02f8e05017a02ac00b850307e61ac41bb8f831c260f246bd84c90bfe09a61bf807710ed001e428805904d2001c70784811bf9001e006885104d211fc2d885af05aa12042a380590c02379425d83850006001c3a1805b00b2013c01080171b1236843868705035203641bb844502420bcc443877106fe0eaa3a1c003097602ac02d8059002e36246d08705035203642fd8dcb063a246c33685f5216e36bc01e8d72863b0bcc02c831c870b016c02c83851b1236840d480d90e0a1cfe25d8059009e17ec6e5807b05e6202c3b0873f12360c7635686250d7637fc6fc831d1bad1cfe0558059002e19b42fa90b71b5e35cc16180908bf702ec02c80230bf60ad433186650c9e246c03e8df88bf719b433582cf123601dc6b943858e1a1c141c2844581760164010801700460ddc09083e10566372a1c2c44505220e12222c4bb01b61dec10c82f300f6016c02c8021002e04843868d890336221c6ca837f1e790e1602c8dd685ab214402c800d1bd614e438285b11b4e0b5408e89a1131e23ec36e83818df221a446b894085ab02ec05c80ab00b2005c16a90af1b3635e40c888c484d3214402f80591c060e0445a885100b2017c6f38705001a38142d88da301b216bc0b5805d1b7e016c6c580b900423c6c6fb8269070a224c45d89b9122204b428589370dde421c4aa8d9720aa0d3c3e487c3108a43bc8338f9b20f6272c2fd8671097e1c7c22283e504320f3a2fdc05f00b2381c38d86951be627341e58642870b1b7437c886910ce1f1483385210a16240c82a894884d3016402f8e0501723c6c06c805b1b1606a402e8dbf1bce02ec055804f023a0de416a8db11b2e0104109807901ea0e1436e86f910de219c42190670a421434285873f0e8622ac3b8909b025a12fc134848b9f36180a1c2c8bb11a604b40ed8937075e25d21c0c85100b2017c6f38705001a0e0429c89b0870322d4428805900be379c0068e050b62368c06c816b00ba36fc02d8d8b009e216c1c2838107061be46f9886910de1f14404848b0a7222344538f1b0e361c6470384bf0bf6217421f88d106f236c40208213215923464809055128d17ee02f805d0b7e17ec30f89aa90b7016402f85b11b46036402d8d8b0352216c6f9805900be016c6c580b90042162c78d871b111a381c25f908721e603d46cb485b80b2017c2d88da301b216bc02e8dbf00b6362c05d80b90042008c1f2858b12423ebc4a390871b2e216c1e584b91b9a380445bc655057522d6428805900be00342c38e0490a3003423f805f00b6214424384830a72151c2a288b520163b1c2d88f35029222ec45386dd0df2219c83385210a16161c45548b580be016c2d685b70b6a3f847648f37029222ec45386dd0df221a443387c520ce37c444e870d06ee0dac44d489d817a02ac43fc6b90a0521460068547001a2144452487d913621e6841889c90eb3c8c2428f1e90c73cac2428f2c90a3017c02d8851090a3ffc75d85b11ee5214642890031d7e16c40a48f2c90a316b42db8ec102923cba417c6e91bd51dee1bb870c801b00344c9477590d219de3e2906e89d70fcc2814445835221e210ec21d04361d1a221c5fd084910a62ff82fb0ee220042368011088a110c87983850702109637c874710cd00362d0842509d6003402c805f0b4211fc8368e028147008400b87330e1a37d41ed8120801b00342758425014611fc02c906d051636d2006c429025213ac212867708fe02f4055805d00b601646f58dbb1b0e141c0d485510a263b543608de51bde) (ReplayFast.packedGroup 6 0x234a4abc00512ad0b3616682c9052d26c6060813c90a744ec37e483f907e214a4d7c72b129d0cb619686c293571384352499b8e5a1c724c9c5c70db610924b1c6eb0c3d1b0633886c092a703b42834951a2361bfa4a4c8690dfd028e0518414928f42e44344941827238ca497ce910829248639885bc923702fc10749038f3a41c488b490188ba180a47ac5c310b9237e19e85b491b71f6480c4305800a23d2112c225060a0aea469c6e70e41234606a90088c2b14bc30a41b5819606d245ac1b11aed22ce02a9046914f10f47fb489d80ee3e522aec2f50ab9219625f8864885300f4214400780aa001a44bc0cf011d22560778f508e7b033c39e42a585ea0a9242fc0d910bd148625c8520911b071c167488b8e6624ba0a9c1bd02a52136064884c8e2b1cb438a487f8cca3692165c307059520be1ee889490431ca44a848098e4e41aa3d6c3050f591dbe313863708ed1d0e2ff80088e7f01e403d879c8e2b0ffc7d746c187ca3eba35fc6ed1d551a0e3c386fc80271aac78286fe8013004c00446258b261592300c72b0e4117ee0e38e6c8b73176401945b58e661b0a290c43d094112263078fcc88db36cc204446187c21cc42d7445783f20f6c3968430888b1b6c2e089530df5109e3d08262863b1e8413242d58b0e16f2167c561030d09a62a3820682cb3fbc7f3863f1f3d03de0db851b0261028e89386fe80cf0c6c20a40638dba2084290400f8ec60232006c5b50e19001e03d82190e75001623f80bd01560034280800500be0164003882f1bcd001e00680070ae611fc02f805b02d61c1400740259b42369c2408da2801b001400380bb00be016c02c804f00461684031800d004a019c6fb8da31b1616dc07b81b71c06026c25e8d7500ee00fc06782911bb20bb439c887b0d460af41608e071b9a193415a406788fe016c02c84c700ce36246d081b70b6e03dc6fd809b0a8a35cc03b80cf0e7e17ec01e8dcb1b5e0c742fa891a80cf016405185b700ce0a446ce406780b2016c05185b71afa146c0b585b508fe019c386828b08c20592033c5730e16019a051c481098e168402c804f08ae369c0db851b013635e41488ddd059e01dc17680cd0eed0096006800500be01646f38de51b3e12042db8dea801b018c2d08005000e11fc02f8059035a00346f38de5098e12046f5802504d235c416a84450342028a134c0bd01560164027807701961ddc2138502804b016402f8de700b6361c28d84c7059d00360318005000e11fc05d805f00b2013c011800d1bee05ac38282691aea00fc01283770d0611b4148818f110e3764159837f208e3732012c26903a215cc012805900be16f438387350e620a2c148899b12be0b9c6ec831b11b509a60b581d10ae6118413482d58b6a0b5438644618d06111216ac707017a02ac3008502801b001c2b981d1000a0b5438385bd00c6003423f802488af016c02c8d89070b12046c742d5800a001c031800d00d90b3e415858280cf02f4055870709d616f2006c0bb00b601640278023001a36240b5837708da1c141458683031e06844438d7f05220acc6b4837f008236148238d82801b0a2c28d857303a21c242de80ab002e3e0c0b28291017601640118dad1ade05ac3418067056600320b2c38500ce0f84051c3dd08d9019e29c88de80c70014003847f00be017402d80591b7e36ec6c08dbd0a3605ac2408dc3004a1a0c1458539088a0a4446f83851b71009605e80ab09d50016003857308fe02f4055805f00ba016c00280a3090e00947bc8e991f1a05ac03185b71e160524275816b00ba017c341828b088a0a4444b8f411c960b147b84025814600ec00280070172017c02d802502ca0b3c2d085b70b6a0b5406881ad08ae3abc386846108da0f74731844500ce3bc40c88e5c88db008400b85470241118602d805f1d5e03440c7806688af16d438280bb0042005c011816b0e1a0ddc3418121088a0a440c7819b110e0acc1bf88b285ab02ec02f804f0042005c0118f1f02d61c1438683770d0604842228291031e221c71c8f1705660dfc8238f12859f02f40b280ab1dd1059601280a3090e0014003857308fe017c02d8fdf02d61c14007826901ef059486140678292118403340258146121c002847f00be03dc0128213113a0a2c7b140f78146121c23f80bd0156017c43f9048804b1c140b5800708fe02f40558291004a21fc383857300be016c2de800f801e1542012c0a3090e001423f805f05aa3f1c051848700b6001402f847f05aa3b1c0038573017a009406982ed01ee0b3c2fc82652136222c76984c309961c54806864b095d10a6162809085ab16dc83640f7817602e4055805f002e008c35c86630cd61ab431280f6859f02f405d80b90156017c0128017004618ec332866d0a0612bc34f80f7856a42dc802900d1f5611b473740a3800a001c23f80ab00be017402d8fd31d763e140b581b701463ff406a84bd0e0a03dc2148f2b02ca16e438684570d7e0a442448fbf05da0b3c1318265070617e47f8863b083619b478c82d48d7f017c02e86bf1f09115e003800500be3f4c05180f71ffa10a479585b902ca1c3425e80d500b63aec0db805d1f0a115c09682911f7e0bb416782630d7f084c1458f5c859f017c02e8f8505da013c87d909b0ee23e2c03b8fa51cce0b3c888448980be01747c280bb0172)) (q (ReplayFast.packedGroup 6 0x16c1d4834b0e8d360610b89690bfe017402d85151b020e8c75a871b1d6d36068a489c70dba1be443487c50762399c4834969a292271c36e86f910ce419c4378843000a261402f805b1d5e149414884970c6e1b247548ec713861a8c30148cd8dde249a10bc05d00b63a5410b9149138e1b741dc83c1124e3edc483421780b601748a489c70dba144c2a8847f1d2a017402d88af00be3a6402c8d81017202ac74b843b0076085c48383bd023a25a410788cd03b639ea10bc8af00b6016402e8d812292271c44880b90156013c7db8927076a25a41078e7b128e42040f0821706a63b86770806a9f6f0d347db838aa29300142a48984a2871ca47d7514186aa0f9c1c3513b9f2e0aea2aec1b10ab941261eb9048a1331cd484c4429819a10a244ac48f1129234e39388d2a27303f40a948598e522162414c07d105140f60d3903c8fcb014c3f25135890e00ec034512f82b24382497c92f20a944ae19d832b01890b5639582d491a71b9c38e830f11a544a602280729ce70f7473951278dd61a7438f439387261c8a890c6710d49446e1ee870ca233163c2de5115840a4432889c31b082520963488824a2230c0c7ad510d88061004062510b8e56100438f830311c544261028432a20b196c3d6861ea2070a7c77343a78daa1b441d351018c361b5a155c5630ad20aac0e380c4a1ff044c76a491b815e246a87ec1bb210d43ce1ad8856858f0a7c16349a5934a190a875c2bf081d3e4e62f856b18b93d1e88b82bf1dcd02267c980891e8d060e0c1856485ff0bfc181865aa1d30bfc15950e5853e0f3a7b0c0ad1ec1438e0e1813e912f00fc44b50e18386040c09e50df838a421a86dc4dd0a6d435e18382ba9f8f0ea41d281c9027d3a4674891169f870d6c4a54ddd9bba3f0c2418fc690eb21d46cf50cd83064334794cf290ad143362b18565095e060c82250c983021592863c6f31f761b5a346c65f0d1a0aca862c35d06be00ca7ddc3611f75430e29986d69f770d8c0194f2589a21402427cf7f1bda3eec75a884f1e4942f637a90b986c61b5a856c7c51cc504de09b83a2a0fb0d9436b50738e36072c1d15071827638ca836c1010dad41ae05880c1041d417e1b183a4a0b702540d14ebf83e6031404a8e4e9d77199c48f4d899d7e36242428eba943f32445f6812d143d2fe65fc8a29025a32ca829cb451b4e2ff2320c5c30c8112d626c84b4a0930ef46c650478e6a19bc6fa503f847224121becffb06f924063398900a04f44c42795025878e10da806c80d1029402e2c68722a0131cac42c871c936312c44d850058de21b5c2dcc5d70b71400e6aa80329b6b15cc391406580ca179a456c7331b6917ae45685eaa0030c6c80d85a908293ffe0f2812d1cfd3ff637685509ff7091412880328d07127c3414ff7878a36327f8d13109dd3fbe3f9876080cb20ec032423f8e6e084c11f4fe7857e3e6a419c8331f353efe7df86fe884b1b7c2124fbfa04a3f2a7d5c49f0c8d3e9634983331cd60312411c36b1046148a726c34d1c993e2e39388d31f16167a25ac085096920e61a686e510713e7e18d8f1a9f37170c32148b1847222c27cac7ef081d3e3683b8e9106d51e063e287809f171c9c40484df11a53e2626b859e9f0b20ac00a4f8383ca27b27b9c42308f93dc6337870c9e131b747844f6389d2004a3f7c74d0fdd3d8606085009ebb030c1848f518e5a1afc2cf87229e831bac38f4f3d86361a9a798c707086d3ca626b84ae9e37079420a4f1986361d2a78bc34d0dbe0e1a784c5c70ce636fa2e9c5d3048e17da4bbc00512ed3c162748ba89df7135c26c8da09dd7171c33986429dd31b7c36e8b84850710c414184329dcb2ee42b58bb69db3137c4134ed5815202cc1078fac9d9302c42cf4ec38dbe1b745f849b1a0b643644d885369d8315ac51d4eab8ad63042751c31b081d3a0622680329ce31c1c38f477d8cd21df2737c2870bed39ae0fd84329ccf1b341b54e6386960da2725c5d30b9a3f42710c4dd08e9384e319855090471f144114da18e4e36826b9cd7306dd383e09e85369a433484703c56b1a2d2bc6703856f15e1381e6a9856d15f13816690856f15c1380e2b78b049c0308e45b74dff8ad6344a6fecd1b0ad634926fdc1130aa135563798bcb8bb21b5a579caf31aaa15b457d4af38ad615bc5794a8390d64212540ca81150615b45e54a818ad615bc5404ca3994637e62b58ca0956f2adc2b58ab8917b15bc45e4df78b8e36fa6f9c6f10dad379622e812d1d5d377e572856f1a49373668e856f15b9372e651856f156537165dc856f14f9237e33588de8e971d2c37d4dc39e52245a578c56b15e110961a684249b7f117437e886f1086180a6dec5c10db6409a6dcc34d0dc61d1a6dac343085d36ce76e836e9b631bcc1d44daf817e081a6d3c2391ca136961a185b4868b0d148c74da18dce1c726cec2391b370d341b4404b809642ba341c6830c8d365e18982de8897112c2ef4d958ce20f948d64d91899a13643614d8f899a12ba6c2c44709aa12ba6c1c24f05bd35fe358871c9af71bb436b4d79a0aa0dac1a68be29aef077c0ed8a4e9aeb1bc430f4be78dfe21a43e2905506d60d345f34947928e1bf26b9d07d0dfd35a62748f22986b077c4f14a13876a0e8a424c3d91ce120ce4248833122d273607f812093970f9c78149b98e4e) (ReplayFast.packedGroup 6 0x1bea4d0c3a320be45124c7c5290f3d2606836803292fb21a410b886692eb1cb41ec83ff0efd257e2b485fb0ac5255e207829b8ce20a6a4aac6950e29253607282089277137c88849398dda1674390435186a20daa49bcb13172e0a7c5eb49338b4e07b23b9c05101a60bac3b949238e16068a48ec30507fe3ebc2168201104924666d0875d1011244607f856491f70ec40ad46878d0e0e823a1c4c90e8523ce064806a91df1a7c26f872091d30c2415d48bd899e11ea3f4d01907ce1fa245dc72d221a1c82452c6cd0a49226e854817a912700b40904885806e0232441c0f502612206836812090fb03d40bd487987b6068a435cf9705651d4636f86f90ea20e1a418cf970fe911a622084c108d1207e01b80688fdb1b7c36e8bfe8fc302b406085028f830d541e84783838e06120a1c1cb02851aa603d80791c590c8610a82bf0641001e17980068d171fec3b545a595ee27840f28abc8af7040c87144d581ca083a23ec4d5088e11f2011c66500450c7602980550715001e003831c8af30b7428fc043052d14762c385648a33055c28ac0fd028113c60e48142888707e41ed8ff6884312e42784109821200ca1fac6ed0e3a164c1c4c4d709590e066c8868b0cb10c160fa83fd085908761eb821c845b12ac2b1421d875e056a0f3c3d9067a1ccc21941298b26158a05ec1bb030902ee06d918a817301448b440ab980215ac601405d903a1f0202dc4c10882119a027c2b7056608b432c40398842105c38640238b9e196a00bc6a90fd50026344865a800b263c0048017000a152418240058a3e04b43938381025215cc39083e502be15d43728005069a0e243e887d90a9226042b28171119a24ea00bc01711760024372887c804319ac82840178012005c010891102be04b4810886720ce0e0437287cf007215cc83086cd1f820f9443880230e161d3c396814b03a210cc148843080731cb439083e511de0d541c440238e5a1c341ed88bc80432684004834d002e1cb4096838120423f04434886707ca1f1483387210ae6399c8304017825a0dfc002815f017202ac02e805b00b2083c1e4894d1cfe361c74a834d03ca075c0f18ead12ea00ec7e085ab05f20fd486987e0801300140af80b90156017402d8059001215cc0948017041e229401088e911060f2448c893720ba079481086dd1cfe367c78381e7128e3c7409380388043229400485730252057c00b838112be23ec02e805b1342408443488730f8a1fc483b83e5075a0d2c1b54017923a0ed482040098702057c0108023043a15d4004899b121e248c1b28e590ac5002610e815f0b4a057c1c0821d114a02ac05c820f009e00244ab89390a9216ac4ba4009843a02ac05c820f10d6057c1c088a5009e15d42bd800500be016401080170012147428d81271b4641740908f2b007625f405d80d310a624bc4aa40bb831e017c02c8da30176008c03587550eae467c855876302f6423c76b8f1303320acc71c82bd0119002610e80ab0172083c02f805b1d06145428c815f114a21ac2bc800920ee1fb43c1814a8013016402d80ab0172083c6be805f1d0639fc0028381017a01741f282f913721c841e48729075a0d2c221800901aa141474344438bfa207c3a7814a809f15e4002805f00ba016c02c88e911e60794477886b009e3a0c6be88310a321454208841507ca0fa406989b9075a0024488834b0885013e0f288810af215ec002805f00b2013c28d8da31062104420a83e901a63cac3b8803b21a521ae02f805d00b639ec28d8f0a90630c143f6886b2042152448845ab8dba420a28fc00512650876094821d1176226c36e887885c30fa4207421d825200140af80b90156017c02e805b00b2013c17085ab126e224c4878975041e25540f2892f1d1236a47888f371e5e41540698517024e147c01d843b0f86087477045ab85c2408436e891d10d21f140af8005017202ac02f805d00b2243c1079083127222140f281e706d60dbc6d48f111e6e3cbc1a98039887600e2170c15f025202e4055805f00ba016c02c804f1222220447490210dba243c433887110e623cc10788ef10621fc40f2885308223a242d58da91e223cdc17780d307d6145c09384bb1e5e44f410e803b05c126161ed892683cf21cc3f888711062079c2d580db08290986130860492d33ad483a8dec929b016c4798fff11d1249e3998e64920f195425746a98fb223321c0c6a9070223ea462c56f11890e0636c8380919b0d3c1e848af89da00e2448c0d103d243e403446a98dce26820afc005130a057c29d89a682bf057c6c089c08bd31b5436883a882bf057c4939149138e1b7400289850c6626f435485e9120d1cde1a787468d53017402d83b106b61bbc1d445e9a292271c37d88690b82219c4a682178f8a0d3c733874682bf057c09688af000a152c4c2415f800a26142a588cd02be0d544a6415f9b0227044b48463042e17fc2fe88cd04be452445789c70dba1be4438874f10de1d344348837000a261442e850f029a17a40af80d30d5218dc4e1415f800a2614448804f02bd17a600289851122013c74b815f80723b8401d85e90c6626f201cc0390e6e057a74bc0d501b2053a6c0c0050c562612466c005130a233431589c0919b249c8a489c70dba1be44348867042e23344b485fd1b023a5c1d8890710ba0d3c4a64e9780ba))) (q (q (ReplayFast.packedGroup 6 0xe02866c02d21993d7605f8f5c9143130445050f581de43d2888c4bb2221455e1ce9156a3331ca48cc415582d205528afc0ef22bd25d61da8974903f032440f48f3806e23ca004c66300110c161db8304a3371cac8dd44998932466a0ddc19703752f5e3768bd68d0f198c34346a980ee1aa20c6c1c303193e963998fa48d1b198c34652098dba36fa866c01b21993d762008f5c9c9717447254d5586c235527c4c5611f1141e60269078a40f05743428140910706bc441520583ea10b2806c4c30b4e14848068860910b0b044425203861219543cd42a985f60aa21d9c3b31fbd480608d810d0b7130d661a81dd03ca2afa61acc35145147fe335902ea3fb0f9c8f751fb9df61a7a8fcc3b5239547de096918ca3eb0f6c1a091f383f610da8e5c72d239547c63478714a3df0d5476d4f159e2a1bea8f3c48123cd47b61398a12825704ac0938740a3d70f6c03651e9a282212c80c51e78b82180a8f2c58f0b1a0ccc38d8825040a10b26c1c66d07b20cd46c1517587b21ccc8ba51e38db625f484250f589a643d28f0c7a10ec610a2154c4c90bfe0aa28efc5952191477634a83a10cc2199c3d651db8dde3f1a8ecc7351be9441e03d91069c3716dc3dd4087810e385c70d45cd8b9a37ca8ebc0eb041d475665b84228f0304b43c04db39b6639e28e9cf071d2a05246dd51d1852e473e1858274800f086400351cd87fe44728e5ce8b0e41472610091c4a2a319948a851c786aa2172345c03f08a61a2c0474511847220dc3e285110bcd186e0298051029d185e139861b0c2e08a41b251c5868210da8e1c49709fd3a0608d8e80a38306a40f546b58d6a1abc38641438a5a050a8dfd1810bbe418c00e81208d9f170437086cea37b44347fc8824a3771bac2c690ed8d361c7274fc6db21d9122e37090670fce122a745c72d086210bc49d871e810f021c70b8e8b058a3a7a8dcc087058202228dbc42308e93a961858ea49b5f02bc6d751b581be027a8d9c6890e2946c637587209f473e8c390515783920c2c20441578a32055c3d5893902793be62618ef8a14b455c25d90a4a35701240d151a9815202cc10650f3853e3baa1dcc3b904de0fec09b46438c861f741e748498cce2122801c35b21e6400a12bcb8704ae45b20ddc0ff0376061a3c0c14b0f0241ba8d3c7311cc9468e37687290e3d1f5e33186670691104e1f390190fae104a8d0c589219146766ea8fb9090e3eca8cdc1691e6d238633588e0a3331a2438f519787ce076c7815195809a08728c9c1db0f65463e07e813ea31b1bfc0a5874f10e1462e30b83a8a30f0f7412588faa30b444c688511d87ae0d6c10e83af223a10ba8c1c3ff0b75444e29c91828fdf0c6c88987ef0d4d460e36e8d04a30300bc00f8120a2fb1c1c385842e9f13071c7c4517b838e421a8bcc27d085945de14f845d1f31366639a83db1b3145d619e842ea2e717542e7863aa2e319ac281436d869e08e41b650cfa19e0da28b7c6730d4945b633685f6a2d719c401151698cce19628b3c6d50da20e928b2c4bd0372202a8a9c0d722a5458e1ed843282ab01140aa515f86061adc1a4449181b212422c1c5a70b0541d601d848720e945763078f549fef00ec2438ff6a2af121483a515580be03140158476a2a70bc43b84fe9897612047f4439b877210b2035c0c700d5089e113839b04e945462e785f6a29b183c244869f0c76112433285f6a21f125c28151018cce0b9a7b6c1ad1ed922de077910e8c3b0c2445b457d8a6215f230cc6190c3a1b5a30bc6172201194e38b86530dad40d60d69034891f123c7b2514ba08211e28a4c60f1d95443e181910ea27b007c0395135903a13ba888c481048143e62238488a1eb1adc28350e381aa02e20a2c1c90289436e25c843d0945434e08286d6a06b12f481a43238d460c8a855c18f030942860d582ef1015427603d82f50ee1072e0e5813ea0eb035403550699b9e2332306c3e10fe918263068608a0c3044c736505d8ada344a820c52f0dad3a362e086069c3b034487a4e179c2e0b0c15f8e1c9c2f385c1608e8c9fff3eec7124ff98e5224e27fbc0d51ff21082144c58d05113b8677082e49f9300442334fb7996e1b5a7c8c23917413cde07491289e5f170c726c6df1c991fa614f831b0fd13cae80f906920313c4e03f80831f91390e72188c29e2301fc0408878932b3ec44c8c9950ad62642770c01900523b82785c07f01063e42770c33904b53b5e01b918511e53ab61ec807482c71b9409681629b5b142c6dc4d6f816e02cc7d885450a7a167a6b6c4090e3d35ae6b68dad1ad60afc6b74dad85820b0c6d64ea9866a01d274cc0b5016601d42044dc7853e02226dbcdb70c7e371a3bfc3d90efd36ae1da88d49adb35b46d582c51b9132de018802f06c92f2e3758bca98ef1c1473f4aa78dba370a552caa718ee15bc5524aa78ada15ac5534ab7956e15bc2b68cb69d2f020c04280a69d130b9407090ae9d0f0f7412582de9d07164c8504e7ba26e213272cce5700e938b626c85629b53166c365d0db0e39086e109821b06d114463658368802b144400a4da3a13a17926cbc2ed04c936462e08db89b0309d414b4d7d81aa44d2600c2031fed2f5e2cd8288962714dc29d8fcc95ef0d3c4e3c29f07a9270e33385d50cb527061de88ac937b0f9c80c840f0532365a4d3c5c312fa) (ReplayFast.packedGroup 6 0x286406280e922be0a5a324c6d70c9219ba362c72b251a4a44945461792f2199c39585390a8e4a34086811d25161bbc38e8405251244ec948861723b61b541b086c509b2137474046c59432031445b809505ba08c494786c50b8631545df90831a01185e30b863aa5231bbc1c686d7240218ea947c06518b23da45d94d0399361ecc681528d816649ee05f927aa51740cc7d147ef8f661fbc5a9430f8e561c5c187927b1f454a266298cfb023a2ebc1a7853919ce4a1e36e9080a2131cb42c7833322122092854c5970e450cce1a3872d06651ade35b91aca0172f5c8544333866620948055191868246428d1c56f15a9001600291a2a0f3001483c4243800a090a08bc005022d477600291dca403001490051e5800a47928e5c00523950d1600283449d0300147404257800a095a50cc005143116e600285b8a00b00148025003800a400a854c0052151430600290c0916f001445b4fff800a3ffa863c005218d2e1e0028b86a32300148c8491d800a247245dc005117524660028918a2570014895510d800a443288ac005222904260028108904b0014412493b800a24ea155c0050555431600290c49f7700147dd4ebf800a3afa7d2c0051f493fee0028ffa9eb700147ad4577800a15da0f9c00503e521660028858879b00141e64133800a04ca3aec0050eb90cce00283328493001412440c5800a0312811c005204500ce00280329083211c42052858bb635ea941c7051d614a063cf861ea4ff1ca473246bd800a0f6c2c39007213201b435e84fd09f244344714ebd8d121ca48d7871d0da21bbc2b28ebd0011485e3769216a01300143778601080e402293ec6890b0e3b3c93491af0dde002475e851c8acf0a7c321412f825e159a93dc00501821f8450c51cd8dde473281ec355244a0f9c7e0903d082203d40c9817b233e15c293cc0050dd6466c45d52778da61b541ae91990fea00228f8ccf523e2300a931c2bb11d20c1c38f51f98e524932602d187180944163cf9104a39b00141ff91f88ef300143bc4e4f8dde47323bcc1ff1c9e02b4060858f11750cb614f90148513001439482890ef20cb221ac43524c6002293ac3d7075d47ce00291cb0806468c89591f2875f001437783aea4e7439c21b5271800a1cb48cd891f03fe416c8d58923221a3ae421949ab800a1bac39589af23361804338830f13562862745c0050e16468c1a08e8aa4df175434a8660a4db1bac34a8e71246149ae2b68cd8845b00141168032a4d3161c36885630ca23b3a933ca7b04722b32932c6d70a6b001429a4ecf8b0e3b3a1bec00506f91f4e3e985ff070d3e5679e831b1f29498e2ed8388a2d70a648b552618d2a253a92fc3c5085949761ff8456a25b199c38650d38baa1a5432d8707129d0a9601e82c3042a023489682a492ef434c09f49018b8e2402462c43b08a5057e39a820308610016002854312ed00160af8005023a2312002c9770a96001292dc1190aa1437639a83db21b949662418f34904704b41a68822a4af19cc79e52558aa612b2929c66d07c201b2928c66d205d156633889ae802b156400a50eb87ce43ac80c524f8db619cc78a4f418e563d02002c53b0a8600127acc50b0a453d4e7a985ff1eb14936335911aa497175434a8962a0b707ec82d436d907a1f341b651c98b2e15928dec4d709b2266a8d1d10d239544c61e291c889e3196432f830910d5034e0f0885301a605420a1c14309e226e233ac67509ca1a927fcc4071ff142a68de910d2345394e0e6894e9c83390473080db1ca9390606680cf1f711f7e15f8e408abb266c20441b1897213bc898809080f701ec03b807d1ca505f60d8855d07961f7c854817ca4931cac893400f801e1ffa923c4bf0d4613d2190c6db0ce642143c38dbd1e2a21bc190874d01b61a92922c4fd0d85490e05680af0b0e11b439142a784320bcc15352418b5a13fa91fc7ad21260e92483cae30ade348a24dc4d9120d05e6888849b02f11e3603c878c93033d3c37c4787a10a1e1c775405980b201144c0523d80f60bac3b8523b81de141a745c73522fa445421b43af921e0ffc1d78e8aa473093c8b652378462445a91ac6ef2467161c300522f82e21472916c4d9095d489e2029126845f17741174a81950214e49134a8195021d1491652238ade48ba715caf50ada353a3f5c56d15b51b1e20a88530fd61b1c7154a818a72488c1f083dd150148c634a83a0802f005c208522f8ad62b62916d22307c214e4552522b89b212b2650c07f05b92ace559856d19412a362b68a8c8487090c1268032a453317c2b78aa0a44f14f41f08ddea4470f84911522587ce1f02911c7090b263a0c90e921aa443164c31286ed0e42487e0e28fa2986b09f411282dc85eb0be417a8f6a95f330d46628af903b6294a565c9db15620794565521d9352158a90dc5930c4a1bb43908d7b243307140d252179212485629682590ac9484e2c98e830c4a1bb42b182590a6e242434a8d84a4231a24741520f8da644ea905c59b1dfd051608281449c431a54780405f80be152c29f84751c42136c905801d23b948362e18216a3bb1b4c4cd91dd0e49482e02f853f0a9611d405b8116a3bb030406180b71f76102208bc10b022e00ca8ddc5d523b9055e07e81569cd70f6c7354e8d8db63a3270ec1a91c391dce03d8772817712fc05d43818cc6)) (q (ReplayFast.packedGroup 6 0x76c14f831b082524f614f864691a72a7c2b68c4e815705b405587ef8a8a1e1656283798ade336a055c16d06f202ac29f87850fda1bf443488730fb21fc4562856d0ade3134647903d17f91e168d18cf681570de40b68e430aa20f2408f810f06e2401405583d18b26485a055c0ab1bfa1b7c37e8869154a2adc3ec835507ce3c0c1e8819315950de62a383c902da390c1b8903306f11c9619483370189194e56a856d19e50de608f810f0a8a1b5c2dc863a8603316464e83e718190836026825a82df05b4180816d06f205bc2a385b102da36bc106872b03a20f940df846d0ce2340c3f78c8e86f315342a2820a82df05b40b7830182ce082a134c6eb0d2a1c920b7c5b102de0836819860082df05b42a38daf0b6214e4395816f037e11b41068409013644e438b80b101d609a489d869f05ba405c8c54269a4c218ea0b7c16d02de082c6d7872b0b6209a430091b10e461bbc1e4911b0cce1a7c103c0b10182081a134c16d02de082c04d85b10e5636bc0df846d041a102438b80eb071a1b5c2df826922760b7411883791aaa0c02134c66724c2194c88d82dd04622ea449e8d7319f50836134820c8d8b166c06242d79c3e3a3c1618ea082db05b416b83db0d8a3eb408d810d0dce1cb429e870d0a8a234c43c8e83086e10c420090df0f0a3e2438d859723e619bc43588e38a6a19823c2c6e70e5a36843c288e30676192c3374e8382da0f1c16b48d385ae1b1408d816d07b61cb43868eb920491b16469857302da0b5c373853d03f604742a683db1ade28bc1e391cb000a0ffc2cb8cd719b22ff45d4850b0d89234e0b682d70e5a026c0fd811d021a0f6c3868da11372107c469866f0d2e3882469c90f11a61b9c424913b05ba08c482183650dae16fc66e8c4d1ed22ea23c2c6e70e5a368445d8efb0d2e1a6c47190630f09238e47187209c430ffc74c910c99eb163c47bc69f0e45145e376859b21d90b5e0b683db0e5a1c3428b82d70cde043408e811b19ea388432486ed07b61cb44c888f70a6a068c6bd81fb03e23a0c390871f0b361a640624e8387fe443465b859b0d2e4772710c6ed0236047408683db0e5a1c3403f8199013642dc75c85350c4a02bc0589163086e35ec43583ff0f5632dc7808e210e362c4a6d4c3db23991926094864b1d050b5e28b81131ffa044c08e816d07b61cb438686670a2e0b5c7d88cf50b2604a4741890f0c9248b267ac1130a2e1542454c7211db21c7a16bc113023a145c0b682d70aa20cd445448f7a1be24e484348a9821a05b439688a910f2235686f9162915305b44ba816d03e207ec086811307b61cb43d38cf50b3623548f988a9131a1d1447b48d582da07c40fd810d07b61cb4386866711aa03147ae82dd046241e41808cb71af616fc6aad28f19f61d145d74cf58e5a14dc9058615208222ec014836485af145c0b683db0e5a1c3403f809b012a0b5c21984371bf61eac6d4910c91c7158c86f451782da145c81988e299bf421c43c48e3823a0f6c396870d0cde043408d8d5519be163c723853507b61cb4386910b03fe21ac36b8cf5196e3bcc1ff88e29aab161c767864b0ac533d6723853503fe337c2c6858f1e023bcc38d88e390f23ae44714cdf83fe4264300809d21be21e250cc63b23360ef4745477988023afa28bc16d0e5a0f6c38687792066145a3bcce4707fe243c471858d0b1e44aa28bc11d07b61cb438686671c8e07fc28b87790b0e0b54767856309a626a44c4cfb7095d145e72383db033249c431d44259cce10920b6c16d0a9a323c671816d19ba26246268a19069e145c66f8a2f168a079411c8e9100cd337e5a58239213e18a467a483f853e19cc775883f1e79286608e8ba88a2f05b4314811d19ba26240b687270a7a2ea48178667189a286467f8a2f0ae60d3c66d81e519be338466b85c10ce61b8482a87c30f96122c3a3874f0a2e052a67fcda111a647ec2b14a1999b615ac66c49898a8a05b2411c40524911b1637288228c2f0f9c0f2901d23dd05b60b686c5131a262487f811d11ee0f8430b46c582261b124bfcbdb1656369c5c646c582da04744bf85510b261b124c5c7ed0df1005e0b883e5002d25fe089816d023a1b140c18551023618ec802834b19ca1bfc43487c506d62ea24adcfbf177d24f64ad890518b233fc1a7909e861f0c3c5d946c597523e4c3a28dfc8c93046c0868cb7084637ec29b9005250a1e9c05f80c103921a7c392430198a631647df8c5482db1cac08e85390c920c040b685870b1e1634944863b2066492438f8ebf0d2a14e436285c319c1192649e898d12fe16ac47b4301a51205b42c7858d0b0e0c042028ebf0e361c6408e864892b72ecc6de8bb08d8b2ea4947823916562d4c2d58b468c9314e431d827324021b5c30f883106961e7c3308ba906d61f34670887311621bfc5a9430182da1c6408d858f0a8e04741e48ea5081202bc1808073021a18ec90082970dae32dc83c4617a07e2362187c23916a505b6395816d236218ea0b6c72b02da067c2de90330e3a0c3c26980a90a050c3e395816d033e16f40cd85650e3a134c187811b021a18ec30792610b72355486c8e8082db1cac386928d07ca4a2c377871d0ce2185c0b6895b13163e5446c416d8e561c3430b928d0236047494586ef0e3a101436286490daa0d841cb8fbb04b6286426c816c9433) (q (ReplayFast.packedGroup 6 0x243c26f871492ff0edc92e496f821e00ca4a8c20512630ed4481c341085923662b68c7891a72aec2b68cb88b0b16142b19099094a12a46c748c38d3a1a6c062486d809a4352429c2ef22c9212e07e83a88fdf42e47e347ed840a47122d5c3c50b551dfe1eb89c08d6b080c92f468f82e21592343c3350bcf1cd40ff91628b571cd449843a18636212a187d281074102ae211886c802f02ac31a801682c7167c7d1401799ca337400b80ab0e52058c187837f0dde0ffc4ba911d0b561a1c2b78c51169647c45d6836d8b8208e41b685e68d0f02ac39480170dde25d41ff911d053a46cc5688a6b159e499c341c6db1e710c3e055801719ba1a0c010830e8d07058c08e87848b5702ac38a83ff0e520f6c35a911e82c7337400b80ab02c63134341877f0d0e243c4a885aa8d0f02ac3f787ed06aa1a1c429835504720da474f87c321de230c375868f053a3b3c1f2910319e1230e67e8cef245e2bda429cbbf10a62eaa343c0210a721a1c5d4835504723a7c4618cee8d0f198c34486eb0baa441434348c38b0e14748d7817107ca43c23f6c5390fda2e0411c89808fdf14e43f6802121062c2a3bfc0ab002e1dfc4bc85aa8eff33740b18c4d0d0602ac00b80210a721fbc461877f0ada29ec563926715a2142c797477f989a02ac66e853902c61a0c00b80210fde230c1aa856d0156198c3448a7b158e499c2858e4d1d3e16fc3bf8ace918715b454747ef8ada29aa341c0ab002e1a0c46980210e52393c1eb91a70fde14e43f688c3053e0d541eb86f910d21f641e783e51381230e1eb91a719c1214e14f85870a3a158c0b8849f07aa1f763ee86468fdf14e43f68b4916a22c6c2c3851d0ac605c424f86f910d21f6442387c11b2a1902360c67123591a0e2b68ac48b57243c38a83b523c9058e05580170042337408e8163061f414c5d4416387b6391c1ff890f22121c5200bcce519ba005c0b180ab061e31345d483790a7e189c5a78ce904723d3c8104435a4d62b12187c0ab061e1ca48ff878486f317048f1430f8a8e005e00b8a2e82c7058c187837882c7005c08c8162861f10d40558729249a151c00b853914621b7451a89e9141a15b41878a33146e161c2b1829f0d0510d62a3801702c704744ed4017802e063c3c28ce50a7202ac3948435249a058a21ac017061e14e466e8cd7204221a4423926b189a2d146708587053e3eac2b1430f815649f49354163989a2ea42d58cd6802f058c3c281630156047466e801719c90c0614f8f9a802f05bc39491ff002e40fc5d440178dda2ce45858b4b165607942b58017169105be0a38550802f164c31280170e41058e29c87ef02c62b54563902110ce21a436e8a7b159a02ac54f86270d81058e0b7837f19ba02ac2308539061e2d4c5d9830119da36741a68162861f05bc36f837f19ba02ac23081470a72407c4bf886910ce1f643e79067061e0f4c59c8da717350f4e8fe9019168e0a7c675430f86aa0dfc29c80ab0d12198c93e84350da2196c14c901907aa324450f8523192505be66e80ab08c214e44bc816f0dde402421a858707a62d4c1878bb318b234046799117053e1f2448188450ab6191a1e9c0ab08c214e44298539015625e446187292012161c670829f07a621a48108cd687a71f644238f9b0c8e19c47d783e51dce0f4c2ad8baa918740fc5c64853961623645a38b511656402436e90210b860d3c2c388670e8e142c5a4416f97022c6c5ed816f04723d3a3f7c539023a2b545588ac7204221a443387d9108e1f3c3f78a8f23fa2a7a3f7c0ab0e5249343778a6b159a02ac3948a9f086a2b4414f8f9b0c8e19c47d78ecf07ca2b242ad83d2886b1ca4344927d02db466438e8831086902ae0b680ab0f091e060ee87808157151405543af87ae243c6b783ae8157338c4c180ab19ca1b7c1d58ba8815705b43c280ab0e5a37d44c1837f19ba102c29c88530fde49ac28e858702e2158c24f898b10d221bc3ec88470e9a230c8d887230ce2192c32086a70d4a315467e80db06aa0f544b78dbc918705c41f287c118991fbe055872d1bea05b446187ee93073374055816d0f0a260c487858724d6260c4698ad514f625d481f8a6a9307234c5c08c0d159614e43f6908317b5234e1eb88d3130615bc5658987075d260e469856d07ae2ff448783af12a3161c4c148d387ae230c1d78a8e90a72634055872d1bea1fbe8198a188eff48c437591048af30f143bf455791de1c7a0b7cc0d20422ffa055c0ab02da1fba055c5570a8e05bc055441192ee0e8a0b7cc8f0ada28bc8198c02815705b429c854702de1cac0558a9f15aa2b4c55889db158e408436e886910de219c43987d90e9a1f3c3f891fd151e1044535918714f60d3c4a882310af209cc360cacf0b82085a2bcc6ef0af20f944d086008af3103c7738313053215e2208c31b1e7a1b04207416f98a633ec67c8c95159a339c51a90210dba076c469887310a61fc418d8411169a0f9c60240ab81560eec0b7855782da1e120b7c0ab0dde05b40b785470aae326c5588c9d0dfe15b44378c930e9a0b5476784e12241234e67d8ce70b562eba2abc6ef02da234c37785570ada28bc601cc0307ca18042c38cd89807076c3d98ce48aaf2b5437f88690f8a0ec482a8a7a8a47142c2ab852291a72a7c62c8a0d2326234c1f2923295972a3c2b78c028827) (ReplayFast.packedGroup 6 0xd42300c6ff10d21f141d4c5c308490d4637b85510c4e09942ac8623002e1bfc434886f10e620dc3e2874d0fe20ea46b98e2f0e8a35e41a88a8b17be2fa45ec8a031226245411e89170cea0c7c0ed9193089e1b1c8c682ef02550ea6375860104ca2e3c1d48355170515665f38bbe87531bfc43487c506d60d7e53e856d176d099608c826506be18ac194c335077a092c1ee811d023e1f5461a8225215e037c7988e8685770b9c172832905750d7e13288c71ce60d7c1ae86d50da618ac8c3824b07ba047408f83a90a72255c3ea83370652453c90782e50e0e48842ac89b10c1e11344c8896e87530994463811f023a39cc3698627230e18ac4ab87d506260cdc19483a88ab31c7c729840887531bdc37f886f0e9a1544300919b07522b8c06286a70b1e15624abd187049630d413882250c2209f48a78e87015a1c1c6b647d59ce6092c14b804300e61f54057920e918f231c087853906e2047c8028957132125966c285369217348448b8af4918f09948c3862b0dd6043c37b85510c020dc408e811f0dae0ea42dc48b992be12bc0608e6d14611906628851c8753242c46342658c46189c08c86411b2a19041ad86f3076209cc1d283a9039209948c786f306b60ec413983a507ca2f2c29c88b912e639f44e2489983260f52320cd770c8209944b28ceb0df621a43ec86eb0c02288c2b6889914e5288e6af8cbf185a31ec5d68b70930f16e436b49658c82099467586f910ce1f3c43487d912ca15bc08e8a7292cb29546a08cc7175e30da4abcfb1200923663a0850f0a491f7655f85d78ade331228bc5d70bb225ba132c7dd0a8e1bac132851706b60ec4469c273075203f48ed47dd8c56145c08c8b808a2f09941ad85170c120fda28bc26506b626545e542659aee09921d0c56b0ade2bba132c1190a2e18ac3758b810c02099444c83a1151a2fca1d0c72b074215b45328a930ea240821d0c72b22262c843a886f884cb1bac31585171702180400b872b0bf222641d086df0df221a442388670fba234c2e18f391b861e4c22882650ada2ad454e850b238d099636f8caf1896288c4b28355238e143c13246018e56161c28e921f0c0122661ef8c5287430e8455f856d19790e8636f86f910e61fc443387cf10d21f641d0875116651f7636f86f910ce1f3c43487d9149e1d44533856d16611d4643987f110de1d3418d89571e791a1646c8aa88a2f14fc32086eb077a223c1eb91cb0e5a145c7108341086e07ec61983e51822261c312834b0daa0d741af896f08e633f430f825d089a2a94578849f0ea22a54591829f0fba0f3a320c11d0a721bac3208af10c4a164c90a8c330a6e183c34246418a72226429c8bcb0daa0d7c6d38dcd0c822f6a591ca650ade2c8a320c4730a721bac36f86f910d2219c42387cf089a127c32086710c3e097463f85370b262adc8a08aa49b4f0d744b74c7fa2ae481a45fcc7f0ad631e244ccfb1117e2adc5528bad07ce239473e8898979737cc5e585d712dd229609688a51db50e8636f8a4f1e560f9c8a083a1081d04261e090c5021136561de86f306b609cc1ff83a4930f1bac82c86d704a2261a6bbc3d71aab19bc681c72d0e1924a6570856d1a2d22fe45f856f1251293e5d6922507ce272c0c98a6f23de27422e5c5cb149d1afe35f859b221933060ff80ff10f12bd66ff8d1c949f293c2b789de8b9704b42e58af5157607940a545cb8ade33046bb814a84cb1f3c0968edb0716084c17c82650f421cec2e5850d0e8d33f68e584030e36383a50cc72b0dd6161c28e81811f45271e0568a1886fb0d544e34109821200b41be4c838e0e1c2416f4bafa3fa320a581c02f095d2abe375919b175d29ce54c8b0314e62b0442d8aae95bb417456e4cfb8b0e158a67cc35507a92b6e2b58ada87270e4c2194cef87b20cd42d547a389a2134c2ae45bb8b761e8c1fb4ced8dba1b7c60f4ceb8dba1b7c6114b9197221f3443986fd17c71b7c36d8c3a9723445c6cd8be2961f31bc5978d9d17bd23865df8b9f17222c3c42d8b848d5f1ca4056840303e223848b181c70d5e46b2674c71b2211308636d8c2097672ecc5ed4c33838a39b25edcbdb152116260fb85888acf0d542b34c218dba1b7c6104a97952e15bc6194ce78efa005a564cac905bd2d4e3688b5299bb037c1714cdb9b0a04a2571cae30ada3462628c58718a132465df8b15174e2eb45cc4c538cde01b2628d2190c0130461de8c058dd6466c745806c980719bc816404b81c6012a5ffc56d18212f6e2b78c12976739446e24a95952a15bc6184bafa396001488a91c4975b0a7c7954b8d82ce05ac21840638a16018a5c0c6f70aa12d4e2c3921d1d9d2d4637783ad04de155a5a7c59312120b6439049098b2624225a6c4050d26450a5a5c58b0b7929462b78a50968f151c6fd4b0b84a623ea569c33521b9247e336891e95a309541238032959f081c2de45898b1216f2566c56d1a292b2e2e790bc826b0edc1fe8135074516962d281db03be294253dca7b1a3d2b2602582e2849309242e88fc2958f1bbc203858f0e412a3e2b78a8494f715bc56f4a358ade2ba2519c01b216d28c62b284d712bd287e8df8880943307c41ed8181141b46ac85b887893b7013c32e49c1a31e0ea20e7c13b039d268620280c4931b0124173498b95020b924b7c11f12dd261e08785b89307)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c428f8a5b0ae316042a843ef8ab21bdc1a880d3082a04741e48c210df2219c3e7886f108615c48fe83ee8ae315c468645818cda01b22b8c5c70df221bc3a688430ce645bc28f86030462093c2408f331a1115661a88c210df2034c08e8775177915563958550882b034c1f6c35118421be443487c5023a2c5a190cb9f174a24045d342bf940224044fd414f90d21f144338e671b71034e1a8814f01a6308437c886f108630645fe8c0f182e24043178c1a81a71bdc2a882bf029e034c1a88c210df20c841f68c8f06a2308431786f910de210c6558ca71202327a1f6c86f0e9a18bc1f68415168a495c671441590d2219c3e7886f10861f6452783ed07df319c4808c5a87db29040ed83ee86430afc069835118421be443487d906422ac4535885b153d0afe37b855115c2168415f83ed19310fbe43987f11a62019c5ae4321857e0d4461086f910ce419c3e7886f10860c8455e8ab513b2171c480845d1b7e04b456088a50a4e19c41c1c3e50ae646b2190c0d3029e0afc1a88c210df20c8431786f90f0e21ba190c8690fb229c442d8aaa857f0d4461086f910ce419c3e78383064232cc5148bf9057d0c861a88c210df2219c19085a107db0d4461086f910e61fc443487d90ada40f463243839a92297466791fd19150c8683387cf13c62bfc575812d057f11742938525114a15cc36483e5241219c42ac414f8dee053c2a8415195b62b620a7c351029e30640a88bef18322a4460b8017140a171c8c983e5181e2ffc90485870d81054661086f910de210c00b8a9518421be443788430e9a21a441b8a92829f034c1a8814f02a20afc1908c2114421be443487d9188e0d5459d8c9f053e22648fb42bf802e308437c886910e21d3c43987f106420afc1c18a3f0b8e465c8c983e50e6231bc2aa86848707308437c886910ce1f3c438874f10e61fc419082bf108e1f6441b8fcb0bca15b45278a0f0f26171c0ed9193082a186c1f783ed07060f943988b2f16621556904858712490afe69386a1108e20dc7e58b5d1482076c8c984150c360fbc1f68319057e191c4148f9a86431cc461086f910ce419c3e7832115622aec55e8ab513b2170c22e812d1b7e2294293867107ca36d2190cc2115be005c4ee86f910ce419c3e785c70b422b5c22e812d2412229429385250cf60fbc2aa8581042215c20a8c5a118421be4437874d108621a441b8017064205446538a8d122e19d44f38a2a8ceb171c37c886720ce1f3c437874d108621a442388371f96245c3c985e508a2279c4b88cb5168615b422e812d1b7e08cc45285270a4a19ec0dc85810a1e3e120a8c01718421be443387cf10de1d3443487d9149e054433a88ed13da495c52d48ed8df221bc3a6884310d220dc48b89e7148919d661086f910d215b400b88730fe221c43a7886f0e9a210c423883703b6464c20a861b07de0fb433a8d2b10e61fc443788431202019c5b346759f96245c3c985e513ce2cd41c1c319057e191c7cd84c511d9054661086f910ce1f3c43487d9149e21cc3f888710e9e21bc3a68837142e076c0a88b7900ce359a0a8c91723ee05445b486751a950c8661086f910d2211c1c18a6915762af456090f306410e0e61086f910de0e0c3c3c7870e9a210c33989011e7a29ba3c3c6f910d21f6453945598e561c8a1c1c6f910e61fc4433906710de1d345388b0115d2278457e901b1e7a0c6c0968aa7090219c4207852707ca1cac6da414f99522b84521919703b647dc63840d381a618bc2ac8351029e2e0c610908317b9053e37b80d3002e15641e4835118421be443387cf0f0e24d40a782311e722e445ca8bc7174647f44fe414f9c5e1be419c88710e9e21bc42189d30b8e277c12e829700c2010c16e8299173a3cac4f981db23260e0c0a749df8c0e11745da49d3974a2b1c4ff4935926a18044ef8ae7157647f4554493594fe29e44e991fd14ed1e1e37c88690f8a2c5a2acc0d30dee154433583dd1c15034e37b8b2307922bc4127835118421be4438874f10ce419c43788430ab21e1c60b85c70a3e302c5fd8b8b1532308c504893508ba36fc8c9908303b642046f8867b1dbe19f40a580d3234a3b4a3c3c6f910d21f143c3906f174e2a24500919717311e1e12786f910de210c28f8e2f1665147e2e387870ce6493c14c860506260b7412e851e96672e944ff8ac7150d2c8e5788257821e047c12b4b17a0de2efa578c6f706a218ea563d197172d2a7672885e308492a5661f8c3b187a240460f4a93922e306c4f38c16951b33344808cb093cf19cc8f3916e923b0edc48e461593ce1852545c72b16951926383864894cf1cc49224a6587b2416a52ac0db248d221606488848b0712f42c1482f81b220ba320c6d30c81288e0e2818894331cb47274a038e5248424f3c6ed2415271601790cc93231cac563414587320512095c053025525ce1ed8fa489bb13748a6491d8e6624724abc485214924ce18991b8922b035c8504491835a12422c1c1ad0b051d0e17d8742905f06b44994257905e095a480c6e112010d463158350922740fc2e18b1f162e231e36e82168fab279c42d89f286a3189c1a887451c5e2f72363d1fd172919d6243901a86a3099437b8b830aa209941a886ff10ce419c437874d13f23ba45e088ff176a28644d5812d176e15cc7ac45e5889e17142f243518c56) (ReplayFast.packedGroup 6 0x38bc00a81131b890afe37582a38c821b5a131c587135d09862a3801484bf170c6d141d99e52159207dc5871355034e08d810d170d005607d801517b603ec00a80d3025205367558c1281f714e4069401581a614e400a814d03b22be44e580fa83c310ec4ab41d981a6005429c81291a41053600a8ca881f72ab42b78c80802b005436f80fb0df221bc3a681d904ca0784069814d0a7614e4483878514f6495c8b781e389d22d6200ac01504ae07620a6c1e1029a034a0f0c11d03b3005431186df0df221a43e280d30a7614e40f0906f1dc9075e274916e82531bb44e291df0252164c09e896481f718bc00ac0d30a72034c0eb826503b204746e686df1b8614ec79c8041203e21a442387930b8620dc289801703c21794552901f10ce1f3c43487d90dbe0d549128f2b0546471c18e80fb00290786376890921c218920ecc0d3023a05320ebc0d303ae076451f80d303ae076436f86f910d21f1429c81e103ca272c63041e1a0de2f4a0ecc6df0df221a43e28837122e2a7429c89f9177207944e58b8e829f1674362414d8a72372a069c14d0c66034a0a6c14f029a034c2a18bda83ab2ffc548414f823a053460a814d06a2305c0a6814f06f22f720a7cb83029b034c319814d023a053c0ea81d7994a18045ce41d5829e0afc0a680d306a2308437c88671996333c2e0896d19662fe4662847f0f9e1bdc08e851507922efc1a68db90c6e125c24e8e9f0716143c2868cd31d6622bc6c3414f83ae0afc0a680d306a2308408e81d908fe1be4438874f10de210c4348847106e07842e382610706053c0ea89fd17a607948fb41d59f96245c3c9804103aa27e20f0c5810c022ef20ecc6f907de171c0a78bb483af0fb40a641d3946a34f20a6c0d30c66034c1a88c2104be07640f08c9f194a1be443788430706098423f88710e9e21a442388371f96245c3c980410a86075c0e986f910de210c1c1826110e21d3c0a641d783ae27620f0c1d904be034c1a88c210df221c43a781e303c20afc2e541e198421be443788430706098423f88710e9e21a442388371f96245c3c980410a8607540f089dc83c7150c1908ad683b3034c0ec8abf0a86175a0ecc0d304c60afc57c89cb06322ab20e9c56f1449053609691f7029a074c0ec80b883af04b455c91f7029a078c0eb80b883c315bc51e41d5825a47dc0a681d503c202e21c1c5c70cf6119430143218ade341a130c5c70cfa098218cd1f70ade294a15fc54301a5098e575856f0a8634fa12fc35101a6342c12f8abd144e47dc0ee85431985097e1a88d0b01a6150c2d291f7047729444f040d381a60d4461086f910de1d3442186f704be08ec5f68c071812005c08e83c904c62c6c92b862f1815098e1f0824f0efa147c605423b84be034c1a88c210df221bc42186c1057e0c8411d826317e224043178bfa84c70d44069825f0d820afc190823b0c5e097c15f832106a2308437c886f10861d3406986c10476098c18c890118350c6658f92570c5e308a131c6f707c215c211dcc210df20e0c11d8263163240fc5fb42638b8e308437c886f10860f4c22e860710d21f1443392090cf619f410d82630f4a426c3f1891312562c94904845d0df2219c83388690f8a399c10b907b0a4a3b4c76f83190e950f4e60f903f163d08ee2e3886f108621a441b8b8511d6239c5c48b0908ba48247e585e5046608ec303867d16fe098c3d0873b0a1e0d6442e43838dee308437c886f0e9a210c4348837070611842a8438398422a4c54a432184be306215fc25f06a2305a12fc0d306a2308437c8869108e0afc12f811d06422e6c64c8b39192e180464a862f193643cc622432186a2034c15f825f023a308437c86850642005c1e9862f10de1d341c143d390ce1f3c43487d9175a0f4c4f443839656495c62b432198421be443387cf10d21f6451b83d318a9097e15f80d306a2308437c825f0aaa047433a8415070618bc2e386f910de210c0a78320870715542e38c211b7e117437c886f1086219c2ac83830b8e30840a786f8870719c483387cf13ea04b445283830a4d156619086011519105643488470fb22cf43648cb1189218bc8798cb484bf097c31786c1082a156415f835118421be443487c50d8e41bc437884312023242363cc210df221bc3a688690fb21b1c3bac6731e7a2d52363cb6b10b631ca12fc6c1082a15642e382bf06a2308437c88670f9e21bc42188690f8a1dd422e92090c0e19ec33e805504be1e1c83786c713f91e1e37c886720ce21a442387d9106e245c3c985e50c021f5422891f7025a07540f088d88eeb21a43ec87c50d922d9c5e3885b161d1b2630088e08d83047406945819c5e2f5215fc0d306a2308437c886f10861bdc1f082bf0d82326464b811d07921b2433585808d93005c64d824f0a3d1b0615f80d307c20d4461086f919c2339c1f088730fe221bc42188690fb2308437b8017049e19b408e89bd07921a1428f8c568d0b1dd45d842bf81a6186c15f46759c5e2e9215fc35118421be4437884301a60afc2aa811d1c5e0c822aacc210df2219c83387cf0dee28a45fc8cb3199e117445285250a4e0f9436485731b7e19c42aa8722857f034c15f861b8e5247fa2c0c6f71c1615421f7cbc90c02351215fc6f706a2308437c886910de210c0698415023a0f241f087c50ab20fbc15f8d9b0c02)) (q (ReplayFast.packedGroup 6 0xd41c984730a2e369c6f94393877a094427f862307090ca6826830b8e5a10da138c11904a20ef4138835d06ea0a5c1858327a39e1a1413a430b84a209c41de811f111e431401a84ff0c4611cc1c24271821e047c44780352112401431d4251868604641eb8733077a10bc21b81bf041202a493a803507ae1ccc1de842f0dda09441148627239d094601a83bd07ae1ccc2178437037e1bb410480a9209a1eec3178297002e410c4b783af06ea108a11dc9b1005e12ca0e9c3f709a616ea0b2c5d51be500d608e83bd00690286096808680f744341c9403582320f5c01a83ed068203941e783bf0aa100d61eb8035124e01ea04cc7d5147901ee01a807b22e602648a8863b07ae415c1ae821d111e25bc36981190aa2476433380a1052e43a43d2844d0c96187a050c3cf0e6a09f413881f7086d026603d811904a6191c31d83d7048a0944447896f005e046412985510fba0dd4321838480f700d41eb86290c6201ec10e90570daa0d742a291c30fa6212487483850f3e1df203dc6310c52046414383bf0a8a470c826847b070901763cf8f5510fd00d6050803520ae1b4c0e9821d00ea0f5c1e7809900ba1364002405d8142074c01a821d00ea0f5c82b835d12de0f3c02e8297065e01ec04c81650da612c44cd41658e6a16240adc4a50189026602e8035052e0cbc050905723b21aec0e98545043a01d41ae896f0daa1b4c226866f09ba188c762899a80f7017401a82970142476435d854502b622f431183b3002d0176050803520ae0f5c1ae86d3043a1cd413e8437085e159c0fb85b1061618442ae403584a6005c3f180a1209216dc3c987e306862864122877f03a601d412883d701420f3c04c90490b6e09e470586ad0b6225bc21c82b90d42168420585630376388425b8e41233a017401a807b05da0c9c3de880d094501ee7bb8f7d1fee36ea02ed19d1c8201ec02e88c102ca08ec02882ed090e1ce40d98eee81b736242e5832880bb123c2eb86c70c7e036c193805d09e518fe31f8dda8fc7074c0508253208d191e31d82790c8d1f7639a85b721150e161d7801686530e146c540a18232154431a80a083a7046419440a18232154437b840b03a60282342c68508591f562748a448173438c05c80c91cc109c613880c5094e46ea3e9c72f0c52159a3d2c79f0c1e19823c9c79f075d1e1e28184d3218202dc471477d9eaa19823a4c79f0c1e21fa374c65b0cba021429a43bf87ae0efc39784368dc7081441246c9a0ae0d742b346c785e60bec6e946c59e7e39241618f6a8d833ed47d984831ba9184e30991b68d0b02bc05f82088ceb19bc006464786b61bcc1d283fd06b61bcc4e046438c26108c82291b68c7f378431f8dc88bdf375c2408dd88baf36dc6e045cb890e120c7634567a3a210ba247ce111c1218fc6e843ed823e01ca1e7c7350fd90ece92d873507ae0ecc14992728767496c39a8df50766056c45e848f099e184c0158e8a82b71cd41eb85b70b5a10dc218828720ae056c36a835d2432223c4b785650e9211321d9d25b0e6a37d408c8329075e19bc84486230da63b147aa899a875f0ecc2e58f271bd508ee7f68fe50c7e3e72109c21323c2365a0e9c5450c020f3c08c83bf075e14541eb872f0dce18a4194888f0cf6472c2008c33212608ec1f681d30ce619d47d0856714de0a7c55145678ace15bc6364567853e15bc5b243ed8dce472c84984010c521cbc1f68567025a175c34f871b209a134c21b829312d221d428d81491bcd175e7f18fa108ba2f9414f8b268acf3abc73b8eb708ba1a7c38d8efb2392134c75a92831d66157c2748d5087db18a433983ed025a2a5a1f6c6710dce472c3978ea10c7e3ac477d85ef221a0d042eb423b87ae1b9c1df83af111e472c1f286290cf604641948631079e159c1f685c30476191c4eb89d1053e190c1aa89d48c8f0f5c37383bf075e223c8e58401023218a439786470ceb1a7c77d904d086e0a1c08f9057218a1b5422646479fc61174528423b8ce608ea1e7c119077e0ebc28a86e707ae18a43188329111e472c1f290930c8e19ec33a8c2318e6351c6a58b6b06aa170c371829f0c860f3c7cc87d30fb519d6342812d1d423abc22e86748d0b2fa46209177165119ee7628f551b4119d66468b7a8c8f292c5048a1b13de297c1aa829f0b8e11743218f990ce23b146d04567949227ac5038a110b8e19cc2b343ed87da27b452c8a15108243ca300c631002d17be91d8953086d172e85386e88143172c05045e586061a7a2e5c549160a150c2f740a18232172c2f283bd139e0284300821d232a043c80191d90bea18ea050c32916fa29844e783d718861cb430085391a9a1454036812d01422abc31d45ef8ade3592050c5f50bde415c1ae82b9023e028416b46019c0635922f2c5451c09175e75b8eb30d463a9a2e5ccd50a8a1f7228fc51f1a0916e668a856b1a3d16965668ade8b3b05442c0c56f0ada34420ebc1d71202341a2b8ca6d0ada2d5a2accc5d0ada2a822aac6dd2226147e2b68ad6882b264437785871d9e04bc26c84af0a3a00bc0c243ef8dde3b3a1f6ca5b120229621e9c8570b72431a1a8c6471f3610f42628ff484c31b746fb401584c20052190c30d0e3d0c661188904802b0c6400a811317b50b96041807f05c90c76335808300fe3b8417143198632046400a431984c2) (ReplayFast.packedGroup 6 0xf74036824b023e10ac157896f08e20a6425b4099813228ba08cc073075d019608c806504a609141d88b0b0c5e1c2c2e985f70c66174408f810f12de392c82280a912f201cc1eb424580ca01c4252801480cb0194313824485632644412424587120ac408e86bb0a7209141188add1c0a1a0c2dc42458b9609141c482b1023a01941ad8f8f0d7614e44a58ff917ae1bbc91f844b0bbe00a41a2444b8d7614e45eb802b068b0d142b885591b8e38121c4c2450b960d6c158811906f6097408e810f0efa0e242a180170aaa2b7437c886f1086147c2d2845d1d190e2608c80650dee175a1bdc6ef23b6418c3f743318e1209f436142b180ca0a3c122835b023e043c3ac424580e2005403282450e520dec7324245823201940388015051e198c34485cb24ee30ac08f810f0dd214d43d6865904ca1eb433187290d1218dc158833121d200c412242b18d863cdc14b42658cc61a24147811f021e14d432c86e90e5201c42388ebd095225bc2cc82b1068a031436180e9052d09163948389095a46b4060846c83271bbc202826f074901960c9835b00ca1bcc13285d50dad01960c986ef023a0d6c323877f0462091403286d70896257a3bfc6470b96064c1ad811d021e04643be88fb00e21c243778ae3156615c43a886fe8efb1bbc35d86d712be476c136844a8c8f064c323877d04620474377835b00cb1b5c2df806515b9191e3be823103261bbc08e835b0dae191c2df80651b991df60c986ef023a0d6c03888fb023e043c38587390eb2020c37486710dfe21bc3a6857115c63cf455947598dde499239ccfb124c91b262e086048c8f191c91a89910b0e0fbc2028759025d191e377835b24d21b5a0c9c64703250c1e37586950baa26bc7a086c907ee163c30f84090c561e7c183926e8d93175434a86eb0f5a434c32d8ea51ce1064e08e859d023a064a346c8310e3d064e03880150dee1a340c9854b0c75064e038801503261a362388fb10dd617546d386d6832701c40c945cb80e20ec400a85cb0d1a1b1e1bb91a68d1b01c41d880150b961bdc0b6868d00e20e0633187290d12190c368863705221b0c1c08f610a02167c057846d23591a361e08a030baf18dc2a845cb823a0ec403880150d1a0f042eb81930dd617541b886d68b7718942c9921904d1064e00a86bb1b96308437e85530c7a21cc3f888670f9e21a43ec890717b616ec4e592250326172a35dc53b07a1175e00a85d70dd61a542ea827f0c3e40c4918926d24de1c1c729840905621fd22ebc6bb0bae2ada35dc6db0b711a361d8864780e2047429c80150dee191c334d269057e150c31d46619cda05fc3f082d48c8f1cac00a86470dd61a542ea92611e82163c2048ea5060e187c818926e8c8f308455985d78ae22b8c2ac85d703a905b639486890dda280c0b646438e521a240b6463f86aa0f9c7e045d787ce3c622e5c6df13960d5479583e7244a45047e08f19034e03d40bd9133054d16ee5968c5f1f3e283a0edc1db0b76079457d45bb945a076c5614025804a1656431848724b115760cc914e8a2f150c57944f38a86377a26ed1a1018912de6e58bdb1e562a920efc1df13c9094653a856d16e5087672f82510062087225acecb117a2b3c23d43cf884641147b943499b3e0f3c78e411586920454186829689671e1c1d744a584a6454210ec5db04390d26181834888df12ac226442b9d120b7a1f6d01319c907767d8847112dd076e0ee81db1991077e52b81df14590f5e28183ae801b00341d743cf89063c7a1dec9e50ade295a194c53d1bbd0aae1f6804301ce02bc11d425188ee3f3472f80c313b50876331868d0cb104561a48d80821313fc1d740718e5a393c1948115079e042401a80710e5a0f5c319821d04963dc210ec72d07ae094419a8f70822b0874084803507ae094c125872d0c6e3dc2084c88f0e5a0f5c1de842b022a44c4084846f0da639cc2528031055512963968b8c88df176c018800508de1a5c253916888df472c00287f508dd10ae08e842a85571c5c3fa82ab221910ae215821d048a00d4447863912de11c4579442b843a10ac1298245111e25bc23886eb0db208c437c8869106e2b7473c85b888e312ac4af446f8d2e0aae25382aa8857223c10e824512de176c1ba86d6879f18dc01a43bf95ca0ece2b68d1a872706dc77b43298a8600d2128c3d711f600d41de862b04a10aae2ed866082b7477c0ad82aa864f10ac43c430b960e15b46b1421d806a18dc1de83d720ae1b4c1ae821d111e0c9c01a806f0c660c2c39691cb0802001421b8329033a37d411d87f5076619ba185c11d077a415c1ae832f066a0acc1eb86d30daa0874447832700b200d403791cb0806001490c846f076628c422684b506150c9e01a83bd20ae08741ae8393052e18ac08e83268727047c1c943b38daa1b4c34b899b09ae19821c9c341077a415c36a86d3043a223c1eb8035218a001423791bd08990c2e26b899a806b0ef401a42718cd217da11dc2dd05ce199c89d4035806a0f5c873830b006a0114073816900e500d608e823b0a7200d2128c3d70d9108ee50c823b0a7a00d211dc271050e00d411d82710682223c1de83d720ae047c36990c508e2001211dc3bd04e20e4c128803502320d04197888f050e18ec82b811f0da61b548a890c5089a08ec2529215018a165429b4393911e))) (q (q (ReplayFast.packedGroup 6 0xf760389151082a18bc279854307b913ce35d84b58a7216720ebc1d714f512ce2858736894b0e6429b447383f210da225c72d0895104e8a8807108261cb41ff86ef0e2a0c0c1a1862311dd11c651983bc88df07fc1ed8a0c88971bbc2ab44138c46104a21ac03308e614da1eec3dd15c5104e209915100e218bc39683ff0dde1c542ab917d061a459c2fb442ba0be072c1d14413876a01c21dec1ff1982337a0c9c3b50da21b541ff81930aad0e6e101839a87570ffc37791ca81f71f840c2407180e201945c1874517b901c607d807100ca1b7c1d58ee480e301c48a880fb0dee044c319837d825215420e9c3db1a0503ee03892531c5e01c431786df0df221bc3a69151002a07fc72383bd03a603ec4339067108621a43ec8065177e151c2a18b0d08262e3c5da89f906fa04b4291441380ca2f145d589010c462f3a0e9c58b151626ac0e943bd8dbe1be4434862f00ca19dc5e040fb80e2454400a8e4703fe18bc36f86f910de1d34434806505aa13841de80fb0a3a05c4717886f0e9a21a43ec8bbf22de2e5c49b8cf8877b1f643e2906f162a2efc5cc829f245e0ef2204c0d322d90f5e07382e686171bb418543338e6a0ccc88c858f0d6d0ca619485ad09f21ac427e910d23590ca639a85b50782446419443c183ee1b8a0a8d181117101c63178071120e01c437f83c122a221bc421874d08122b840a886230c662b7c1eb81d715891026437874d10860f048a885810c4618cc1eb8e050ade1e140eb8d1e80e310248a883c10c4601c457144098a86188c29c915107820f74038c0710a390f7621a89290b4a3c2428f43d78e5a484a0fac1f504020dea1e7ce7b1e190f0e7178bda8783454400a43bd8f3a0f541aa8b8a87630f948a143298d660ca21d2c6ef017e101c2ab43a18dde25dc062840516a10e0634a802286f73a5c1904375815a3b221b9ce5f1f9a19721aec4d309a21c8a194c6b101e22092187c5d5061d09a6869883104d10c8634c869701890c2e7cb9262857f1cb4200912685571b7c1aa8fbc84cb2d4c15f4257840e0052129c6210e9101c63968e6d0bf601c2087c72d017e03042018cf481430e847154071817e030420188f680cb019429e830b00cb0284314811d00ca377c2a3807101421bcc1ad810f11a509461d28db10392463a038c11d00e1081e3958695138649847a082ad04a101c6032810f00e239cc32083be80e3047403280710142189c103411f9f0e47f2087c37101420194375810f023e268c4c342078e561bac18382070b0e147490f91b0840f2acc57181d50ae215643f48d3483bb117475741cf818a053c20381ce838b02a403940a1823a02820b1ce6d0ac902860b180a100ca0ca20b1c539014104662378032814302842a3854d0855045632f86590d323d0a050c115023202841ad86ef11723a144af40a18232045405081630c6218d431c87270dce3ec445c895f00623bec742825306e60dd4386866f0556071414b416382c610aa0e2c7250bca166438e416382320454038820705aa161c2a185650cc239b40e286b12359046608a80a103ba04641ad83810c6218d431c867b06f6470c1408384823301c40ee80a1023e095c31886350c721c9c373867b2386005c0b1811883bb01942a283be822b09941ae81dd04ca0d6c1ae86d3014201c419086350c721c9c2a2825306ea047c1b9870d0cce058c0398115052e38344044163815a02c40b1432184ca0dcc190806504ca129493b84f30c7509961d880a100ca11c47d884a5021e047c7fd87390eb214d437383d700121e2413243b1814239cc032810f023e12941d886ef03261d648ed86430052020c05480b3079e268c31c82810966005a1d8c11f021e028473983810dce151436b853501663a647c5438180ca0efa1bbc14f0d950c86032866707b9095e0328dfc84a709d48e78320840f161c103851d0ac6055e58180bc8143047405091f9078601946ef854302ad09462c7840882af02841e182570c75028608e80a107620e04317863700ca094c1e1837106ee0a54148828b078201c47c786ed002e1ca40ab85391212082c6bd846d04a20ef46b580870e52052430a83f30b290e061d880a10c6e1ca40ab806507860ddc148828b078201c408e855107e6291c6568f8f07020ece28e817f05a90e0612881d50ab20f9c687812d23de385c46d87d0814302841e1830b80ca047406dc5391bbd02861bb825307820f0c032811d01420c2c31980da86171544330851c814301941e18253023a01c41d885191f1e0ddc1e0828b05220a5405080db8cde0e02050c6330aa21cac22584b504a20c2c0508ad5193a340462c841318190286128830b01b60ecc05040db856e02bc0618daf195a140c18d80db004a37740a485ee896f14e46fe40a1953629d40508aec895b1ca46bf892088db40ac849871e8897287453189f1141628b43f48a6084a7047412943dd80da37f2129c25307ba199c03683c3085701946ef4253823a0ddc93f84a504a601941e183d78cd2377a129c11d04a50e060368dde84a70f0c1298643094a0e0431d43898c9a1a321c0c3c30701094e08e86ed04a601941e183890e56377a1c4c06507861dec33285170c750e0603284f2868b196c32e85db0959094e03886c70701019608e80648497166486442458d2e1962032c065230e01c400a86671e26) (ReplayFast.packedGroup 6 0x19948f543ab8ad633cc37a86650b9e454456584f109562b421c4c3db075509961328707071109463798250876343bc33883b11dcd17be2b78e9a8ae30f641d543fd87fa04ec1d143a7874e0e8c2b8865e8b4b04ec0e08e3288e71c541ff847312620c822b8c27d22f909b6487898307fe1c54413826d0b3d15b6383870b086d15564c1859f121d11ce2cc890e84db45e4839422f86c209b48218f97045d046608d810d0a6a04621c4c2730dde0994925862b0cce1e7c1c443ed87da34da238c6ef0c850ac62cb80c483271cd48c1871507fe260c4c889510562064c062444587fe260c4c891910d690ee61dc83ff13061cb449c91910a4603120c1c2af0305110e0418ca0887f00b41b0826d1f8d089616f8225052d08b689b88f281f3019407c4183830608b21d4c4930c3d0dde37683768727410c83c83651d090e1e19a823e86170c2c1c98e76861706bc0d98eb4829b165c34d894e81f303e412b814d03a6199c37f88690f8a0c2c82a86ff10d21f141d48c6486171f1482a8bdc847f0f6c1e28472829b1bfc43480f90a221f1482a8b2c81f31bfc434883704ae074c0a683350cce2efc2e18fcb122e2e0c36f80410462074c33382bd11fa219c3e788690e5a0f6c5c78355238e10fc08989f9061610cc1f282ab070e03e411f430b83a2026c8fb82dd06162ed20a6c25703a605342f0866f08e22e0c08989f911fe074c37f88670f9e1cb45c78ee5138e19245da91ef07ca111422144719706044c37f88670f9e27e429c8bb5171e47bc1f28d990522179a222c34103ce0c8485444438e5a0f6c21981d123ed10460e3927a86fb11bc2389086829b18dc12b83db0c36249c20884430dee0df4313814d0dbe1be44348ee50a222d741bc8b2c8823095c221834307b6179c35e83e50c3614e493f862707821be44348867106e1f3c2088445069a14445af85c30ae22172222cb8f13f247bc5da441198323f2c58e823917050f0e540927e84af019412b8dc50bde03c41188dbd17790c6602690d10241095e18c80f1874203c46e6806501e20e8456e825701e20e845dd8e2f18290a26394828884af1bbc12b42a38e560a8a194c68907ed0c3e13985de8547264437783210e3a3ebc2c689a08513198c7d440f180ca03c46e2874524510996377828881e30f0c07883290dde14e412b82650aaa0a8c37d856d10d20c3c43343c381e20f0c333832908221bbc29c82570ab20de41448acc88232a84377825706f22b7c2ea8695246209cc818896287870ca4377825708210ca6377825706bd0c3e5708a7d241a2a820f9c7310dde2644344828f03e50a8e20a9113134e24a2144c69504e618ac18742658ab248a412bcb53054507ce5a682890e3903c60f98bdb0dbe03c46e580651b8a005431e8905207e1bec43488670fb216943e7844523d248a20f9c3c301e20ca42fd86df0df61cac375826503e603c412b45fb84ca07522d2c7c50bc6085c733885d069a2f722b8cb570a162d52208d03f0ae10f0e078801500ca49f4313835f0ab20de42d240f181e20e846e685fb082225d407883c28c8301946e245fb81e210442fd903f16b117ee2b7903f14d910460328dc501e3151c2fd80f107fe1bbc487918303960ca62a1832883270ffc377890f03961c541da869904de064c20841cb876a09cc8f6905f039517ee07883b506860ffc48785b1085916ce34a83f689bb01941af40f1874216cc26e80f08b6703c42d985fb1d7614e413289290aaa170c37d897d0ab117ee81f82650ae117be132835e8b6701941af826501e10f0629c8c2086530e8437b863a83cf0d041978ea9018903c62a183a10dee18ec31383430e6a03c472b83d903ce0f043588ce90b79079e72b866b0e6a237c53384f9221a1c8c2d981e681e318dc07883430e6a1ab43588e0b1d5a0f042de871b085a0a547c7832881e30d0c0788c010d6a1c2c2da40f18742005c1a180650e6a17bc2c685ad0b6236943858e590866363488682951f1e03c22f7c3f70e6a46b42da86b90b7a106c873918108f20eba2daca670b6a13e471043318e160cc20adc02b02b50e0e37083828b2b14fc2ca45ed8ad61faa2c4c7350b110a2633582888ba7043474045cb80ca43522dfc0d92069166e34889728b2b15345a3422d811608b22c0c72b2485148e100842c8a3f1bb42cd899a8a331a7c26c84df0ac50e26918838924dd13761328adc894b1a547a044139c8e161426e43dd9dba17b21d0c62300e10b6e1d7897883e72acc2b8875115c5075e252894a80e318cc0eb915103e6019437b80710dfe265443487c501a617dc38382db1f2616e46908ee5069e399c4c942db8dde2d3c6fd41f38a8601c40eb91510c5e07cc39589910a72151c16d80b5015e030c06983a121b211ec28c42db882645440eb872b24a218bc038853900ca1bfc377851f10ce21a42ab83e50f66074416d808100fe0f7449185f70b7e148c3a888dc8a472f0410b8c668a3f21a44238cab1952311c59d90f3194d0b6e377853901a607cc16d8ec509620fbc28cc36106c63a021f7c6ef0dad0b6e395871d05b616f20f9cfb107de48d42c385190ac6101426c81f28a330fbc91a82d5080a0b6a0d8c0cf0361145e254856287bb1b7436d89ac83af454403283dd03ae05442ce41d78c5e0f7437f886f0e9a210c8a884f31c0a241c0eb854b0f09)) (q (ReplayFast.packedGroup 6 0x9ec7c082c7018e038c72480e91b7601ac3ad87970eaa01440568f6d05a207a40c781911cda3b8a168c0ef1ede01ac0748dbb01c6392418a83ce858f06b40d58f7f01e71c6c7ba40cd9ef21d6c3cb8755216a01ac13d8f8101d236ec02880ed1e0e038c72480ef1ede031c05680cd098219847bd82c70a2614b474a888302623b8c079888d0e36063c8c48f74858f16b438d8f891eea3b8c206845e819b1d543fe90f700ee24540668f751ed60b1c289871b1efe03dc74a8159231d0b1e233805b0872126c7bd406b81d236ec0718e49006e03b4056814723a6463c28985310a5a3de433082c700d61d543fe82411eed0b1e07480ed23a602b40a3918f0a62232213dc0e91b76038c724803701da031c1688f7f058e232413d806905ef051c8a391d284f70b1c7bc84c905a23dfc0778f6f05e203a46dd805101c6392403b80ed1e0e031c3aa827b1016069c77142c785a23dfc0778f6f05e203a46dd805101c6392401b80ed1e0e14a424682c70f3e3dec262852b1dc609ec78642d181de3dbc178867101d236ec02880e31c9200dc03b80ed1e0e031c05684cb035a227440090f7092e0aa4464908d058f03a407680b1015a051c2be91d2855336ec40f814723a6463c2898531074e3de213dc7570ec61d540778f6f05e203a46dd805101c6392401b807701da3c1c063827b122a202c7ba81a91d2a040e081808f031e3d7a13dc4c9098a3de43d48f7a84db36ec7be84871eed07d63d391d281470b1c80887b68027004c2d480a28307101c10740978cce0f841739095012e060a0e6cfbb2165071e357859a82670ed473a4111887a3be47f7808e81ab030428084610fc1029600e8892809f05a406a83c506860d04027847f075e13440528d992475013e1e283410686013c26880a51b321412052c75d1c8e07d2027c0a5009e07e41e282931b3d029602783c5014a0a4c6f380d5925a04ca052c0d5009e0f140a3818f0816071c0888469014a200c4028797213609b484b81ab0526378a088c2931bde17fc13e8dba814b07341e280d5038e11040278147031e102c2348803100a1e5c84d80a504da425c0d482930222361a136cdeb1fda09ec1428f7d201e3d5a052c14706fe029484b8deb1fda09ec1548f7c814b0dfc05281a904ce0a4c6c3839d1b75071e38d8456826707e41e283db066a0d0426d81c723210446296871081ab013c13683c505a1013e1d5804f0a5a25fc388404f83f20cd41a08111009e034406480d5216e38f2027c1f90756051c0c7834122b21d5c3b1846b08e6013c0408199232204cc1dc84db1dfa38e43a1827d1c69013e239846b028e45643ab87630eaa09b40fc818f066a0cbc26b89230e361b9c17b804f07f90bde77e8e28809f0ee402881af0b220bdc0278efd1c6d1b9e0fc83c51e41135e0888335068242da239c14722b21d6c3cb83c5031e102c0f48e1d034e39dc0a391590eb61e5c0c7840b1c3a11ac3ab876307560d040408199232204cc26d8efd1c4e388c3a1827d1c3111ae1e2845687fb3bf470a43b99dfa38fa1d5c1f9078a0f6c19a8341038f07340e38431022242dc193426d83f20f141ed83350682021426b9191039a071c218889f064d07d605b8504824725d433285cf1d2e01940fa86770dea2b2c09184f083eb0eac74b815f076a1c5413681f508e50eae74b83b50771048e74b86330c46397c8a88ad1094e09e40328e970cee0ed41ff83fd23220e8c1da815f0c62019474b86770c5e454411884ff0b9e048c16c828d075e10b40e883ab231a35cc4fb43ab9d2e0eac67b43a7848211ac7ed85ff1eed0e6e39a84170b79057e1ff83b50a720e9c0af839b0e16111404180850cbe09f48b343a7876a019433b8083004e0214059813f074d1b8e14380f08d971bb44cd46c78d6e394235dc29f134a415235cc24f07411ade11883a08d67178400b46ad8742005a354d19b1322208c06241c5803207121c6c38d07911a6e0a48d7c8d230bb4455460d920a256a2f4c0f9002916c66f48ded0abe364a2cfc62f009a087c032825a89cb40dc7f440cd819a48f2271c4b910c103de85a87fd0a36131c7e480f6885700ec0348d7d01a23c3a203c1bf038226e2202c5b1017a1592185d06b12a50bce0578eec85af11ec23c80b12279078e72e8d710906396a084d18108f1015602a86290aa1015600b86910d3615440c786ef087e005c348837f0c6a1c9c33d842b080e101408d810d231e00cc2f4844d1df60314063810900863cdc8738293051a01542a9811924c633fc16e86ad1f12078c36282d70112423c71887a1035e03d444d4055831e0dfc86f859f03460c2c1f0860d0d521ab40f186c50112015484782f321f61dc427184e51a451ab61bf8f7d1f723f5c7308f9d007e22ca084c109002d1a6e37785510d2e19ec0268045052e0ebc87a891888571bbc21589b88d2f46040908fbb10951a4634886350aa11a4613982810c76005c33d810883c7078c5b0468d96823e0c5ba4677871218cc1c486470c6215421c4c3890a8619da1c4c677076a1bbc4ba83890c7221b4341c0f11bbd19de1da86ef07fe243c215827d076a1bbc1ff890f085609bc0e5898308f6005c1c48193085a07041e6894d075d19a6016801b04b519867bc84c71efd09de13b82e28cbb3374564464d84860b72324c28d0bed191e2a381928bf7) (q (ReplayFast.packedGroup 6 0x1f40358f7d018e36ec116842b00761cf43aa875b112239248cf879701c207ac7b785a1081a0dd47ba8553028a05ec07a8e9483db063c7bb800302c201bc78382a90da601f40358f7d018e02bc0f68dbb045a0144215873d21ee392407080cd012a3dbc43587a91ed63dec25c923c83db063c0f4cf77000605840378f0705521b54369807d00d63df406380ad01ce03747b78e49007e225c0d887670ed21dac3cb87bf103a02ec7c0871b1eea103417781ed03d20c940a384e712ee09b443d42a9835606a47ba827b828a3a52116c06f02c2000c36a86d3015a051c4bb91d280df02b405780b10aee39240728dbb01523d6c7b7800300de0af416282c11e7e3dac11082b283c3154c0f041b180061b4c05782bd058206c20f0c5211ef505860f081610a523de20b0cf7701ba392401f806b1efa144c88887ff101a1d8c0b041e18a263ddc0358f7d1b7614a47bc803b03c106c64358f6a831336ec03e915a82c3037472480e51e0e031c056808f02c2063c0c88553015706247714003800602ac7bc81b11c9208b40358f7d01ce3dbc03e82a91f0202ec40a876304f50aa602b806b1efa12ec07980e51e0e039c7b78077122a1d8413d422d836239240558f791b7601ac7be84bb00fa031c47980370eae1d7c3b1881d011e15bc2774161818e02b404788a102c106c600180ab01ba037c17b80cd1eed040e1f2840d122a10b44ac40cd81be3c1c0708f6f01ba36ec0358f7d1ef212ec02b807d018e02c4057803b072a01a42fc87550ebe43dc3f9881d019a1a843518f810e361a7c7ba863d0356427486d8f6b0caa3dea066c06b1efa1ff4888851301be3c1c0708f6f0976015c03e80c7084213d47bd85a11f123b8c03c81a7122a454c7ba871b1f0102ae00180b10a52124c3098ec4800702c4001800b1ef2124c055860b08f502ae249852f0155002e7bf800b1ef602b405780b100d63df42d38f070aee39240728dbb01d63dbc25e80cd057a0b141608f3f1ed6480c3cd8f810c7a0bc435188650d02206a066c0ad015e02c40358f7d0b4e3c1c2bb8e4901ca36ec037c07d045a2132005c06b1efa169c78380eb1ede02b405780b10aee39240728dbb097a01f4220800b109a1d943b088010fe6016c2ba84a0801701f405782bd058a0b0479f8f6b0f3618f425182d1101d000e7bf80031ef201bc724800b1e0e03946dd803700d63df425e807d11a1002e03b805700d63df425e807d018e002c24882ce801703340358f7d097a01f40818dbb01ce3dbc1758f6b0016205c40a8801101a1d8c0d88f7b0882016c77c84a10a363b8c2a9818d1d2906c62148f3f043e1872081c06b1efa12f403e80c70206205c277410380c2074403e806b1efa02b440090f7103e051c8e9918f0a2644447bb40cd9f0203347b780e71b7603ac783805700fa01ac7be80ad020606c442f8817102643dc108881f0b06051c8e98513231d06c60358f7d097a01f4063867909ca3dda081cf07035a01dc0358f7d097a01f406380ad09221dc43aa88010551033603b805700d63df425e807d018e0bc43518a550b7e20544098f070ec6202c8b2878d01ca06dc7ba8ee31b763a5401b810280df03746dd806b1efa3dfc03e8f77097a00ec46840039efe000c0d88f7b088e01bc72480e1019901be7bf800303623dec223806f1b76039c066cf6f05e20bac0668f8080df06c47bd806f1ede03ac163406f80fa01bc40b82d1a1ee23ca163c06b1efa12f403e80c7058e44d43af42c780c201f405682c6836301ac7be84bd00fa02b40058817102a43dc406876303623dbc07080eb01ce39246dd82c7903e051c8e98531231d06c60358f7d05de3dd40d88e491eee148444b85530abe063c5118ee2836303746dd806b1efa41d47bb400b80fa01ac7be80c709dd000e0358f7d1efe002c72480dd01c2037c6dd8f6f000601bc7bd84e31eed000e6dd80511e0e01ac7be84bd00fa031c40980030f1a051c8e98ee30a6215ea001c051102e204c87b8491000601a2037c07d00d63df452a8f810c1e26a46bd847c801701ac7be8f7f097a01f4063807700163a5402981b705a1002e0358f7d1efe12f403e800b1e0e03946dd803711a1002e03b806b1efa3dfc25e807d015e0b1c289839d0fe612440288001001636ec0738f6f00de3dec0d884a3057a0b14160863d1e7e1e6c7b5406f80a236ec037879e873b01f40358f7d018e0b3a163cf7f035a01dc0358f7d097a01f406382c705a3202c167c81309dd0b1e03e80511b7601bc298897a84db014c74a416181da3dea03ec2c708fe01ac7be807d22ba144c294826d1efe039c06e80e51ede3924783827b0ec208442c1407d9f023ddc03e8f7f00d63df425f80c7090e36ec07380dd01ca3dbc7248f070d4609ec2d3902680fb01ac7be84bf058e11fc06380b1015a263c2948f771ef611d4243807d005e007c6dd904b01ce03740b08f071ede392474a827b05e2014c0d48806858f01ac7be8f7909023dda13dc429051a3cfa066c49b1ed501ae07180e91c9236ec0358f0d04f63e0407480b1015e1d543f980cd08fe0b1c7bf88c90d62183c2448e5f0d3e10e47bd863d0986128a163c5ad0d62470a076c18f03223b8c07f82ce819b09ec7c080ed1e0e0b1c066848d073a3dec16891491efd0e760768f0704f63e0416380cd091a43e2168c0ed1e0e) (ReplayFast.packedGroup 6 0x3e0449d8f7e8007051c0018dbb008a003e0008e3a800707440a3806123a603f417b8f7f0006003c2988195027e15ec12880c11dc611f423d8f771ef612342af900d1ef9003e001806103a20bdc8e980fd01a2051c7bc800f1dc6017c0088f77119210ec0328121009239240c8868a802307240c780bf01663dfc0d680fd01a200448ed8140802301844648f771eea3b8c3308f7901fa0144289853300d63924024801124ca44ea02fc06103a20bdc3308f7923a603f40688147027e144c7bb88c900761064120405b82223dea007c06103a20bdc33080031efe06b48e980fd01a2051c00081c30aba3924855857b0a2643840e18f7901fa018401b805f1ef6003c03e90a300b5003e28986f501023de4037804d0492172c7bb88c9057a003c120405f8af6438437a81c3010203f4742907900be01be615818480bf01dc2bd851303860144000807d1eee09043ff88010ec61dc444b82e921823df2001c06103a20bdc7bf81ad23a603f40688051028e000436986d50006392403b803700f20dfc1cc836106b63dd47bb807d00fe3de4330806f00be3b8c040818d04b2070c2bd8563031e056c8608513011a41e47be86c502f1017e01b8f7f035a03440c8811100be3dea037c0bf05d225dc3b885131002090202fcf75006e3dfc028806f011a3dac17a805e811b01dc159861d057a3e0404682fd100d01fe07e8531027e15ec0598ee3032204447bd844708fa1e7c83c83a91e7e18741528f6a80fb3ddc01b806108fe232424385310f3e3df47b2857b1ef64604771818f022101e60018e4900c2074417b91d301fa051c28a81950a263de433088c900df3ddc035c43b1dae119a01ec75f11e5000e03081d105ee3dfc0d691d301fa034402881470002012400181c903863b8c01e8515032a42bc3308f790a2601e47ba804900fe063c008822b006610e4464846710021dc41778f671edd00467bc8f6b116a427400888011192119a01ec1c31dc601e40e48f75017e012403f8f7f035a03f41bf836106b63eec09d81210872063c2b2803d1ed60bd41e5805f18d6157c7bd84471ef219844648fa680bf0f2c03c8be102f900f616682b28007012403f86d50da60bdc8e980fd028e07d44bb839906c20d6c0e685130a623dd433f812108723de43308ee30ba601e44648467100242743b88f6b05fa18747c04001815202b400186d30122000472480dd007a063c02f814703ea0d6c024869680bf000472480dd1b7601440708f6f00be3dfc0488f07035a01ac7be85a7019a12f4001807d018e02b48ad87550eb61d7c3cb881d1de607bc42f8ee3062e1e3201ec0011c9203746dd809100d601f401e879521ee01bc2158f7680df000c0008e4901ba36ec0708f6f00d63df402f8f7f097a024478381ad007a1e5c3b98f6b045601bc08280ad015e051c0fa835b00920acc04a8120807b0004724806f01c23dbc06e805f1efe024478381ad00d63df42d38003018e02b441781eb081a051c7ba839903e9000602f8f7f01223c1c0358f7d0b4e12f403e80c700ee13bc40a881310321d8c3cb80ab105e023c000803d006e124479f8dbb050a3dbc18a80928157024478380cd015a063c0c880aa8123033402f8f7f03763b8c0d980030122088405680af016215dc724807701ca36ec01b80eb1ede01ac7be805f1efe12f403e88f301721d5c17587631ed60acc15e884c812302b405780b10aee39240728dbb006e03ac7b7807d018e3cfc47982c50eae1d8c04840cd80be154c2b2800b031e000c05681a4801701ac7be805f1efe000c03e80c7019a392403b80ed1e0e03940758dbb1ede014401b80e700163de407981011d2a041c43e8ee30362040c0468f7510a61d82083c2d10f15040e001819724310406082853102a503ce02f800b1ef23dfc00181b3036e06e47718e951eea0e6476640e7818e01ac7be807d00be3dfc25e80cd01ce3922076c0cd1c9201ac7be805f1efe12f403e80c70b4e039e7bb80df9fe2225a066c06b1efa017c7bf84bd000601f406380ad01ba038406f8dbb1ede3c1c02885a7035a01bc0668f75085a1034177882f0f22084408191650f1a15fc4b58ee30a26153c2bd40cd820a06b40a283990a2604f42bf814710561e640f5406f80d63df402f8f7f01be3c1c2d380dd018e3a548e991c10f2a43dc0c4405f800601f40358f7d018e05840378f0705523ddc0f48dbb045a10ac01d87550eae1d6c8cf87630f2e041c771805f112e22440f58e490b4203841ba8f6f0aa610340bd8f7501ea09ea02fcf7700fa01ac03781e9045a36ec215875f103a1d6c3cb800302c23c1c1548f7d018e03b472480e11ede017c1ba85a114aa07bc7c0840d01e5017e0768e4900de012400181011eee07a411680cd00fa01ac6dd842b0eaa1fcc0738f7d0152154c2908f7b088e431402f8120820f3ddc03e806b00de07a41168dbb08561d543f980e700063df40568107030e22340f040ed9eee01f4035806f03d208b46dd842b0eaa1fcc0738f0700063df4056819101da3b8c7bd8107030e154c29041e981ce01bc7838003015a037472481e90322069477140e79eee01bc783807d00d63df40c781ed1dc609b407380dd1ede392401f88970ed6207405d8f810e363dd4216840d05de2574647852b097612547bc426d83da3b8c0c78f77000605840378f070552))))) (q (q (q (ReplayFast.packedGroup 6 0x1c340348543010e00bc16a85870ac613348d0900710b245fc28c4087805a1604275406985aa133401685871d7a192c2c0910e805f00bc0cb851c805f161c4888404805b401c2c3872b005a00bc0ff81f7222a081409780c50e461a640ab851c805f00bc0348587015a058a017c587005e00b4710806500d20b542a185470a0646bc0a8406985aa161c39580690bce1c8c18180ef082501a635e83db05aa00b40178587121e1cac1f28e21080213ec07780e3006a43740d187ab02d605c40348da104c60fdc3868093056e19d414583a1178641a459b808718ea28740968bea8127199431d406999f600b42c382d5005e388427d803516a6243c38b81d30dae192c055402d805e161c06180b1018200b416a84cd00d204ba016c72b029a03040178587121e07fc09784cd09b21c8c032840500720e6c20d841f005a006c05c904b012502e624e802d0127159c00d802d0bea096a017c5870126158c01784cd09520b54032820302a100be3958093200e0f64896802e8127147439583d9209e161c80386bd213206040498401204640cc2c38563200e426428e8181012610044878585204600d45a98ebb131102ae65b84ae805f161c395851d0ac60f64257802f030a02f4056858924f201ea049c72b0bce0d7489540918a92150c6fe408f8602358203fc3d9225900f62a58549148e152c03f803d1489023611880f080ff18b42a58a3f0a96019431389f914820de4507403d8a96150c51e854b007a18cc03286ff10d21f144fc9117120a285201ec231007a152c1d08a3e807b152c01e8a410a9601944fc83790a96283a01ec0650dd601fc2ea86950752097401e86dd0df2219c3e7854b011a0f9438f872d04e628145109141141d02362a589f90dd601fc2ea86950752097401e86dd0df2219c3e78f1704e6281203fc53b0a9628e42a586dd0df221a443788670f8a1f6442388430e9a18ac03f806513f215ac35286a709ce13b42d1808d067e228c5208ec11dd6232c2e3848b05d6127c45086050ad2203c4088a0f02e243ec3bb834f119a0fc43488368811b152c521407f8a9618ac5218673148101f62b2804d139901e639081450dad01be43487c506de0d7a035c5d10bed003e0d191ab01c6003a034c41306f9018602480ff0332048202fc4630b92180a02dc031003e096a028c667048900ee0df894c806f152c2ca40118d7e1b2a007d1710139000e032812080033ddc000800f00b636ec0348e49006e0324001805f1efa16dc2d68f071efe00ec7bd84c3087a0144771801100c2203a008c0ff1ef6004425085530315018687b8f0c80a30644088403b801e00ec030805080bf018401d8001001e016c6dd805f097a12e47bf898f1ef501a60008011229d00ee000800f00b636ec7bc803b1efa12ec02f8f7680773ddc00785b71e0e16b47bf800100b636ec06886611ef2000c241803b00d21d543fe80f704823a5428980fd02b214544c8813e80c3150c007405f801e16840018d7d22c22182008c00f0b42000c000818f002239240ce81991e0e3b8c0d38f7700be3df406c81eb0f2a43dc6be805b1b75017e7bb80111c92067478381991dc6069c0d0800f031e16840018001093236ec01d80d103d61e5487b806908fe23241f98f48802300447bb40518a721e7a008c011019e03247be84991b7500460c7800f0b42000402f8e9500a212640aa80111efa3de423f84bb01bd014601f818f0b42000c0008dbb0e7a3df42db8f07035247040da879521ee207c46484cf224a22540288f6e80bf003c0c785a10006000407e8159228a3dfc02d8dbb0e7a3df42db8f07035a07ac3ca90f7103e232403e84cf07be0fcc892405b8a860042023c4df018900460b49128801f00440078f7d1eee011c001805b0a7e05a46dd803b1afa1d5c3fb88c508a63de421e879f1ef5016e0078f7d1eee011c0018001225236ec01d8d7d0eae1fdc3598454808f000424084871ef205546dd40118022000c01ec54b0a7628e2008cf77001e3df40018513002211fc2498f79087612746dd803b007a35f2008cf77001e3df4001800100223de40aa879f1b763dec243803b1afa10f401e40119eee003c7be8481087600440ac816702d23a547838dbb00761a6c01ed0910ead00460018a2e801f000424b841d09fe14047928f7909a63dfc24c88c917ae335c28d8da11d2a05642a840038022392401e8dbb001e3df40018f07028e00042db804704121db40de8f7f1d2a016c23f848d1ef219847bb851b00d5016e0018f070002051c0078f7d0b6e011c7b0820880a30af416082c51ed6167c79f4047831e000c783800f1efa16dc0cb819f1dc63ddc1f984970022392401e8dbb006e03240078f7d000240e42838f7f099a016a01ec00f09323df2007c00f0023000c04d8f06801f3ddc72480cf028e0004007847f0902121c7bc8dbb051a01cc1498f3f003e3dbc162842909121da47c087bf05e20c8a007ce49007e003c023803d002202147bd843d08a500466dd803f00063c1c008907511a21d5c3b1856f112d00f60078dbb1c921fec01e4047801e36ec7b78e4905a21d944078817109a10a405d82bd05823cfc7c08f6b043e480c18482b51ef618f486d400f9c92003c00f80471e7e00fc24e82931ede10a43b2876b0ff2207405d8f81091223147bc400f828e003a008c4bf097a) (ReplayFast.packedGroup 6 0x12e6cc800b08060df2017c9f920aa283a012c0f71771007e00f8a81009614fc29c80250cce074c76a8003005e1bb4032811b021a018409e9079055e262a00fca81009614fc29c80250cce074c001802f00ca046c312810d003e04f2025c53b004a14f41e1917300961bb4032853f1101012e012800300ca007400d836502ca13ca017c065005d009629e853b0006012c00a872d004a484c25a80258006012c00a853f025201cc001804b002a1cb4928861b0a7e04a40e9853b05a601c4788802480e317a400a81fb03e2265c038801480e71cb4928861b0a760cd4221802503f607c4038c011118618ea025c00301b614fc09484b6804b1cb45409163086e1eac3969163021a0094532910d01860dda024c66b067a19744454025a1fa235200fc6670bba0abc0a240038a7601c4001801f0a7a186c31d401f800614fc038801f022e252c03291be80070094126801f10ae1bd4012853f00e214f45408539009241e4001811d02763b52024c01f10ae14e408b80ff021a0122012c53f0a760092024c1d90b39009605e80490cd601c400f853909fe012c4a587070a7a1bd45408017244e01cc30483af0e2a0a44221823b2402026c078812f004901ce022807300860cdc11d40bd809219ac038853d0c75020e21182290c32177a025c01f0092252c38386148093045c540804b003a0122025c071003e045c37a894b0106012c114830e8097020c0258a8105ca00cc08685390a7a1a0a025c04b003e252c04180710a7a176423b8bd70c75012e02586f5003e0eb4540878f0a6d020e00f894b00962a0437a84490a6e1c3404187130759020e00f804b0dea252c22485370062045c0329181150209bc17282bb012a053a025ca810106046c09f80bd052204e4041811b15020b94038853d003e045c37a82df07a6012c89d40bd82722a0417280710a7a007c08b83d30c760ce411240838a7248542ce4071803e17341278071150219b4172853d0812036a024c0490575007e36a92390a7a14ec08b835b003e14e41a58cdb02ad007e1b183610daa045c37a801f07220e3c148828b10a2110c041866b0c76187c47482dd009200cc22685930961020e37a838f06c21b5408b8a8105be44ec4748d7500972d3431d401f8a7e14e41b1835b0daa045c37a8a81003e19ac19c8083008608940218a81063a090c226838505e6012a041c3390cd60b8c5a6913a803f14e41b086d5022e1bd427f863b04e6187c4748105003e0d8408b86d50dea18ec139861f11d214fc041836306b62a040908fad0346174c0a0856109b2477c05e872505c61c1c390401f8a7e0d8c1ad81170032007c126864d05260ebc08d81510199041629c84ff0a7e010c1c240cd81e2194a041c0830a72045c00f811b11721672041c53902a614fc48d810502a6055433580830a7e41ac08b815906c60d8436a86f50e3a1c8434f82d9019905661b0808302a614fc105906b0daa045c2c990d92052174a0aac153020a40bc29f820a82a7020c1da857081072a04041853902a6360c540853902a614f41ad813b866a110c11889a3132e241447f41058a721c1c828853f02b21c1c08b8a81041605540ce8105017e04ec0df920f04ee0e8a082c20f23ae02bc082415586c21c1c08b8a8102a905663838361022e2a04145815581360aea0a9d0ff2351045e032811706c20d8c0a98159010a00cc29c84ab0a7a05540a9811706c601941b08159010a00cc223853f0242199c81784ab0282129c29c86d502c2196c1568a8102c6056c173416395020b240d183270b4a475a0b0c0850cce2a0432a909513160bfc0adc09b012a073a0acc153022e0d841b186670daa197c0418033089a14e4032834b0a7a14a42b181579bfa1bfc43487c506d63b920aac231020e37f20a9c117023612d429d85bb07a1051632d922b0cbd05061b1917b20e2421a09fc04307ae01ca08bc94b0bb6177403286f5027e045c29d853d067245ca09ec0331daa048208bca811e16045c932811b027904fe540853b225a0504389894b0bb605943338941027e0dca0a0c1390dea389413f83ac827f252c32b810d12be12d209ec6671e16460483c898d024104be0ed81de82232ee488b8c5e820f35cc7724105a41e0b8a081c1f122c5011e0e08046820347bc46b87d081f70f746ce406f80de1bfa07bd05518bd03ce145915081db101c86540eb9d660c2c63b40e79d3a17fc76340e5880e1352070cfcb177d037e1f0912c81bb01941e440d58776019429e854900a9017e370805e8177030405d40cf835e21f2066c6f1086901ee396807a817b1bd40eb40bb81861e8a05cc663043902ae35b91168097012c07180d52181024e37d886910de1ed4043c74d00f340548b58f3c80ef071c0e94069853e415435d83b10f8500be65b9284805b0c0414d90e4801700bc311800b005e161c39591b10dd600b490f851c8017161c395802f24c2098c34e8991200e0ecc20a818f2046005c5a986a901c603a42db8069018e0dfc2a2806523621bac2fc802d0aa6151c29c85630dae01e489d879f071a0e5c1a4800b0d82078c42782ed00ee06b413388770f42131c3b18de7110a3e62034c0eb01de0b52017c587005e0b544888069005a021c75e854301f61592043c069005e0b542c3856300ca363c2a3918080d300bc16a85870e56158c28e84cd0336)) (q (ReplayFast.packedGroup 6 0x2e220a6c90f01f2042c0058dcc82170e8437b810b00161cb42fa85f1205a486c709410b9f6201941d0803702d6059c085895f029a100c1ff90610aca1c641c9414d850e10b20a2cd9b222e2f720a1d1ef178d05066448c851196321a061c7c5222e371205fc0bf018610043498f5081df1b7429340d9835612fc06c83f9234a03ba053c8e5006226fa011c231028221543db82bd00f2008c10f86ef0b9e3a5c12a80a7015f3eec36b40a782461bbc2e786651d2e13c415984ab015e0a8c65140238462050442a80230ce21a942708f3d014e0e0409186331cbe0a2c14683af191d05068328f3a81ef03dc213407d80fa1422095c07d025504ee03e8740825f01f43f240f780fa1cea077c07d224503ae69a8b63053e31a206acf05178102c67008bce81231c6c256408f8c6a153451d81470026346423f87050a8a14f404880b101aa050c314867b01d6023c6578bf31bca32ea075cd39184a37946a8408f9a32004c23f87050a7a151404880b101aa051c0a186290cf613a40f280eb01de023c68240ef9fbe0c2c78f40d5828e004c2f0847f00ca0152058c147002611fc05480b712ce26cc0c1850703ca35a2048c545028e1784048890f1ade0352048c7050a7a346468281470a7a050c2a2801308fe02446128629025a19ec0ee8d508123051c29e8143012204b47554091802613a42a2847f01dd023e096845d1851004e0098d190c6e18bc00b407797a22dc481f8d5a8027023c04886b9011e024400b85430025012605780b11d7d004e6898f93002e01240828013230a1bec4348867003e0de46a88265241a354a009c10501ee005c03b8905047a08c402486ff1bf221a4009801f06f220dc42383130b72320c13282991c0e0d444854077920a08c407886ff10d2219c00f883701be341448586dd00ed03de35c8d1312ea03e2048c0f7012233ca051d0cf2029023e04780a282530c6c09d8f14822f150c03940a381ee041405181170c662dcc6ae8c7d04720d3c0944117820a028c3198117207e344a08bc11716d9028e07b810519e6005c5a48c93189e0c6c0978231014633c409fc0930277004c8c2412f81ee1ab4679408f820a03dc66c8633011e35744da812f1b522bbc09f8193027504fe4da8da915de111409dc56f1a9d04be7178c26811f023c07c8c2f069a2dcc11c8129a13e18ac699408f8e2a19c40948b7318fa08e41a79117213e1f24699884512aa023a094d03f022f2cc4315837916dd04160328bb681ef152466c40ef89fe3aca074c08912660b0c7a640e18e5a0cac19d869f018a166439140db8b2e38b439140cd8e4622dc2de40bd817a026c8be9205104a3d441ae86c2817b080c199842c81370d1c29140978e5a0afc0a680c48107426439a81ff22c603bc2a1835d0a0501fe32d82cb0e4501f603288fd1286373c39f40778bc6085a039c03101f217a431e8073163a2d6436f86fb10d2219c3ec87cf0dbe2cec5968f2b228248944e5863f054e069c07a87b1216217ba039c2570dee012400f8dfa809303e40248257023a2e747178bee80e304b431f40498a7601242e0908510d21f14038807317ba01942128b8e80e7421443387cf10d2170436d85e90c7a095c0c7803100e601941bc8b8280e71f641f39019244a45048e382ab054e142c89980ce809314ec02480719a0e303c62d854b07ce39f451c4049809218ac63140498bd200c436e86fb10ce1f3c43487d90c7a47a43158c168073025c15680950b320ac2018d03f0072019437f886910de21cc41b87d9108e1d343f88641006240045e08627171e2ef473c90eb006e2e0c4fc86ef1e3639f41f29143233219c403840318062011e0328b9c80631bfc07c903f00ca01245e087150ce200c4434886f106e211c3a686a700e225540238dbd121a36a45434047846203e438a80650ce240fc4348837108e01245e0886f0e9a1a9c038869906260ffc487872d01e2458c7358995008d01c65df8fe701c1012607c903f0e2a19c41ff8065006246cc5df86ff10d2211c1808a7711e201da01cc065207e2ee2018c18f04ad00a61a18029051200e431b814709fa44a41a180290cc6189c01c8637028e1ac427c804900620a5c70d85ad1b1a10b4165807d068901260af87890cb617748e78e1b085900e601c804880c30fec3424049806218d46ef4039806200a431a8039024618dc399807f02de1bd4117820d01e100e60a38343005200c431b862f0072189c399807f009202bc052820d1b0101260a386350c6e39648058550807344a4074828880632614014c14700c201c4313862f0e6600a40398417009247d43178637002e01cc20b8e590c4e0d0c399803907e619ac041856700620ebc80584788107016c10682230442452c1d7404986861ccc052856721ae012410640738c4e18dc3178343115a45d41ed80a5041a0a5c13a80c3061a386c19840298c4e18dc31783430e6600a48ba917d205a02948c091bf041a0a5c137903b0cee1bd429c894b209a089c3b78537079a0e12014c62f00e600e4335820d0052088c110894b0ced01ce1a18297072e0e7c20b86370c5e0fcc36b8083070901c603086270c5e0d0c39981471b1a39d421683db014a46fc1068297239e0e7c1cb86d680c3189c31b862f06861ccc0a380611b1a15b421683db237e3cdc02288810e2e1b0a030c63721cd) (ReplayFast.packedGroup 6 0x170c68286dd042e317203bc02300ee01e40498b571a36029c37f88730fe221bc3a6903f197235647519257025240041f28d570ce23d046a7409380f2024c6b98d1a81271adc68d40799a3601e411883a100ee346c05380230dfe21cc3f8886f0e9a01945d08bbf1622028475192571e7a0f945e786711e8101e603b8d1b014e008c37f88690f6a01945d08bbf16220cb45c9407780ee01945e840779a360d9c03b86b71a361bfc43487c50125008e68c8065176e346c011903f002611fc046807916ad022618385b304c901e61f08667003e01b46fd40239a36008c03280a7011a32e45e6801318f201e41f0866700da2bd203ccb6d063601e461386df07ce1d2a03cc6ef1ec602246a7402380ca029c68d86b900f232fc5d08b3f017a08c40118e5117e501e668d83a11a3601e437f88690f8a01945e882310127445c63d40798126346c2e786b900f202f411880bf16421bfc3778869215a1b5a05fcd1b063604fa05ec3a11a3501e635c806516221bfc434886f0f6a1d3435b80788127346c35c80650dbe0e8411880bd0126394458840bd9a361b1c5e840a7800a346a046c0bd077e137405385a1230a02344a340bd8a8a029e9118d1081432c440188bcc813b03c4118806504ae39445dd409b80ca19da043c7c90f72021a00bc601002e339437f88690f8a026c1d092371899026e0328ba8812f0bb407b409184aa0e8201cc3e1212a00e4880408b9322002c02482a28113001400591130df61cac81f87511971020e83387cf069a36b4096838b0bfa1492037c7c31b35016e0028014809f039c7684025811203a43ef8e54800b009435c805b004a0e8402780052086020a002c025000a016c1d0823100ca0d7c72881d480b70094037862307fe18bc027872d00b602d4323406f800a167402780250742091c03783ff010701940e985f320da41f2037c0250742091c1ed804f000a1cb4390871f050607c40fd88a906f612c403788c303a614ec2f98ecb0ba501be6d58287085d013e0378083004a0e84027862f0dd600141ed85fb00da013408789bb013a3ae484c87190bcd01be03780248107009402781ff00df00141d0823100ca01ba03dc6650c9101863328e6e809f00940028065074208c40834025809e03e4012800515e9009601283db000a1cb472381ff00c2020c03d90990b1a44ac3bc843280f7009402780610106391c002872d0b5a012403d8721017622ea03dc0251c8e01842d68083000a1cb40ff804924f20f6c06f846100f613dc819408388061a1a030c02503fe391c39680610806040c2c783330105018601281ff009e03e41ed80050e5a019403083e5077a0df40719131151633b437c886910ce1f143e78d79005e2e240a18b9480c307fc723872d0bce03842c680cc809f1bfc437874d0e2a19c401283ff07b600143968975076a4734456842f1b32029c18986a70ad626da012c04f004a00140af859c804b001404b808b0136025c0488025000a1cb41d285550a82024404d89830e2a179439686ef07fe155c04b83b500c1026e31b8024812f150c01240918c56009202dc15f0aad013e0028090804b0094375804f00b60ffc48787150c22284c29681ca80b7001407c80a101f20194027802501e20c641ec828b132e3012027c04f01f200142a380a0809f009400283ff0e2a0edc3088135026e155437186b4804b001437b863b0686013c1e2805b017e025c4c183ff0e2a0c1448e8555004a1ac409b915505020b6a04bc00501f222fc032800506860f1407c8be30e5a396405e83e5012e02344c0409797122f345428b9506aa05d43a9404f809e019437b863b005227e450786ff10d21f140469116812303e456e408b81f2028202dc3430b5633bc10186b50e1616d438b8090809f0a2c0784025878a026a002c04f011616642cb810b001601940788fb123220094002805b0cd2025c06d83210e2a03e46e640db878a0804216871920f1025e027808b00ca042c07885971f62009400286690f06016c0ec4005878a1cb41ec857922621c640024025809e022c2c9810b001601941c480f919da1bf443487c5004a35e4547404f809e022c2c9800b0dee175c04b80db07b6042c6aa409781160f6c7d891cd0b32165c0f3872d012e458c21b84010e32443404a828b0475025e1ed872d0b5e0f6c7d8808b0b3207ec04b859301b6042c8e680f919da1be4434884702fe15a424f8d2b1a52232c693404f81161cb4027823e81b70f6c06d872d2259036e045859701b60f6c2cc85930e5a38840708fb1064203148c8870d0282025c327847d062209ac08c414182fe15a2070c3db22c610c46d5919081b7022c2c9810b0e5a01940fd834122c60ffc07c8ced0dfa21a43e28d791775022e032890f01f2042c06d814d0a2e03840fd80ad01161cb49308be32322458c1f28c610aca05c40a786fc81c3145c045872d221a1c8c125832081b71a3c0a981510216243c07c800b02aa1b6437586f910d2373442387d90e5a022c2b285630042127c0a088cd07ca036c070817f22c505560a9890f0e5a1c841f280f9021641a46304153921e03e4085806517750546085872d029a300c0a6810b121e03e4032856300ea15940c0882117c605444d484d90b3612bc38b8fb682a3042c487856502e2019407c872d0e460f9437c8c61029f21a43ec88cd0f82))) (q (q (ReplayFast.packedGroup 6 0x170c48b86dd10ba0104286850f1bf611fc02e8350809341fc37f4031807200dc1ad834b0012007c009856b00620144058804918c9014637f88690012017c0468bb48093002400f803706b600e4009856b006202c41bc8d2f1332024a018c0130dfe219c690803118be023c6834039806e0d6c00483e1003e199c0368039002615ac0188c5f06f2099468f403980120f84333806d21fe00dc1ad86d50dfe21a43e28837003e092c02482650e4a00e41188e79008d01262548050806f1bfc43487c500120f84024807900fa019437786d70bb6177401b811b021a04f203ecc6500ca41545df4079809200241f0806500be2414118807900fa31941bc800b012634ba03ec04900120f84032805f120a08c40458079815202d44cc82e50fae110a02fcbbf11fe022a024c6ff10de210c434883710ce00241f0801f00f2170c7e589170082047403e80b1171e23fc47c8bb500161b7400980490a161aa43a38bbd06ae0d6402f40b180f21bfc43488371f96245c02085c310de210c3e288670012007c11a8e670e8a24fc62d894500161b7402487470d520d4c631805f920219cc02f407da1fe1bfc434886f0e9a211c37b86ef017a01f401880b11bf602e45de407d90ce21a4463807c817b21bc3a68869108e3e4c2a980b11bf6318c05cc47f22de229c465407d90d21f1482a8c5a80bf017c03e40b1a4021b5a03cc0790012319c30d825680f3095c0048079069e007c30d92871a1901e600480b100ca01e2058c00900ca2f04005861b06bd01e65dc8bc10ade186c53e4049815a0122023cc63222e2ef2018c56b177100260028008805b158c009400980ca011c0168031001201e437f903f10de21cc5e0874d0fe23cf4751867107ca029e3958fae808f029c0234079805a01e401840a7a07e00b2050c5650025027618b82e08107171485d8736805b00b400580130a72019437f886910ce020c5868b5f01422d54047c5c30dba12ca041c02d0dfe21a40448065161a02841bc8082805b027437f88690f8a019482a8b0c8013095c4a48065001223fc28888dc8013019405380090c4e023c37787290dfe219c8338949108e1f6441b808306f21f1c6de8b0d177e23e40208031046600b449e853920121b341ac843d176a15cc83d807c814f01944a480a1965a14445c7409d80622cb2004c28f0cc6023c0b686890dde2d34238862713b621ac23e80090bba0462047c5e1005f045c017408d8dba142c47a40798bc2150c0174077923e150c00f83350bce0f9456983c703fe1cd4099806500f2102c03b8a4700ff343c6348c1d02022f0a03cc735070d01ce0328bbb1a5a1d1463040719fb23f542af8eee801f1c2c00740638016004a02ec21500f9016e1a788b0801b0014039802f00ca003402d805d0cca0f8c036405d80e200341188065176500360898005005e016c2e7807100c6019437b801701ba003427f810d051a0ebc02e904104420d92006c02f0a72016c02e86f701ba19942e780710462018c0328017051a00341d786ff0e121384920886910de1f143a6807f06de19c43528bc080e71ae4017405d84a60172038c3a1005d018e317802f80ca018c039854700c601cc002801504ae1cac06f853900ee01e437f862710d2219c1e087c501061704017808d171e2e0c0388bb4811b144410b8b2c81072d7481f8bbc80f3018c37b800500e6005412b872b01be022431d407780ca001403180730a723b0c12b80150e56037c37c88690f8a2fbc5ce8d9d1675018e002806500c62fdc7178ba280c7305400286f7002a18f400b809d0dbe063c03b807918c20f9c04186fd1e5618fc4e5886910ce21cc02981a90fb21f3c3f887c12282103c07a82ed04320a9c06b87af0f62441c85f90b1019e15440a38131025e11640314083803e14fc3468f0280f3027408986df00ca1bf443488730fb21fc403c89f91ca243ac50740798dbe001403b86fd002a01e415e816d1a3a21cc3f88f9f1a55013602685ca80f31bdc2a8807780ca14e42a38077178e27e40388b9480ef1b7c0028539013a005439580df0a8e1bf443387cf0016004c1a6807713da2d9c2858edb01060f942528b7880ef14e4002809d002a1cac06f85471ca21b7c37e88730fe221a43ec88670016004c8758a3f18de022428580831909008e1d780168027004c0478d130c62004e0468d1b0046004c032862f0c3601dc03c86db01422f344da8c2716da1bfc5a6886910de219c3e2884320ce11c46ac85c715ea26442a38539201216345268d3b0ae6031422e826120f60e0c28680c70c0e37c4077867d04360da411b812a814301945db8d1b011a008c30d903f16ad01e604680231a36186c03280790c4e2dbc81f8bce80f302340118d1b0c3618bc03280a7179a32e45b68d570dfe0a74434887307ca1f143ec87f1081e3d1c63c407780ee01e404680231a36186c0328627016239445e74079811a008c68d80a706fe0054344861b002611fc2fc80b900ee01cc32185470da2037400482990f12167c0008f5300f21f6c050901918b9028604680230c3601940538f91167d01e65418d1a80ef008c68d86df0c5e01945e6908318f1008e68d80770d7204140118d171a3634640118077011a007c00980a7002a1bfc437884300f226d469d89011aae2bd4049c99100921aa203ccd1b00ee007c37f886910ce) (ReplayFast.packedGroup 6 0x4403980b51be6024a001c021000614f429d8539011d000e00185390a760362001c0650a72004429e801f00e6000c003806100ba03ec02f4007802214f4004853f014e265400f80730a76000c06780cd00c2023404880b5021a046c7ab83db012600a4802827f0de23a4c1b28f45024a3e5c0038f4a8023008429e853b0a72023c27f8009021a04740088003003601f42f8828d15a202bc65b904080370a2c008c53d0016454429e853f014e007c29c8011023a0242008c539021a046c29e853b0042047400f801b000601d45c384ff011e17dc38380110dda11b405440118bee1c1c010801f000601d431186ed1af611b465b86ed0a7a024c29d853f04fe0a5404784ff001a029c0088b1300fe01a2008c51f07ea004423b848f03f6013c0a48f2d01aa3cd200dc01d0e1601ac04f853f01fa14ec29e800321c21e9c0ae80c10a72028492a80210035027e00e80030a7a221c0044029800644fc07e90e10f4e0484056801f119d0076001913f01fa14ec29e85390a7e454489791450f4e028405680c1003a1b54138916d119e031400d882d06e20d9200ec0031f8a430c06980098a7a002a001c53d0a7e000c04f80650dea00741da8009207609e434b40098052000c04f800900d60ed400e8065024240ec09c83ff1ffd002604f853900521c2c004401d813e0f6c29c802900130ed41ff872d001210ba001c53b0052027c09180bb0a72000c00e82b9013e13fc04783b5015302a47ce40bb8c5e00a2057cfd71bd603547ef409f8a72000c29f80a700ca0242014c0650a7a000c29f80a7005214e4048c05f00ba00bc023804b03ca24bc18d804d80420122014c53f014e01cc37a80030a7214ec1da802909fe023c026808d1ead022e37780ae80df02fc009401b89fe023c06d8fe4801f151c002c06f0116151400d85e707ca43741da8065014e003c3768004801f100c84c8e470802408c1ed806d03fe02ec00780ff01c901de2a280770015022e2a2808b076a006c03280a70b16002c2f383e50009022e00d854521ba002a00dc0e106820cd41a1873501ce027c75c80910036022a073c54506820d0c39a800b01223304045c0e50a86022a072c0c300c5038e8f5800a81c347ac03740dd9cc23ee41628f5681b73fac2af8ef481b3008427f401788b6005a06bc481002d0356241801681a3121400b40cf889e005a066c451002d032e27480168193117400b40c58aa64362061c553210d004e2b48012817f12ac00940bd81963912059c54501c9024603b846e80530194014408b81661042005c08b00160242010c635004218bc03980650c4e02e604980b5805e01741b6805e81631c1478f40698b26004a010c0210e5247fc0454021816215143178073004200342e1800b0026019402e805f0a7201440178069005e142c11c85c300c21b9439b87c3028902c6230806f8016151404840218a8a18bc039806f004207cc10380930b821ca406f80650652002c009805d00a2012c01c80610a1600bc1a6883902ea0f9c0b9406f8652002c00985450c5e01cc032805d00a211c402f850b00c208e432185450dd6024c6c8806e81571b9408f408d80ba08e402f407f8aa60232002c00500fd02a600280ea814f00145234093800a34ca048c005077d023e00283ec811b00146fe408b800a377a03ec005134501ee00289c880f300146a14067800a3322030c0051839017e0028b6280bb00145e14051800a343a025c005195901260028d36808f00146924041800a267a01cc00515c900de0028b768063001461c402f800a31a200ad1f5009500360028d3480130d0c1978123001218842254009800a0ed41bf833506860fb427f8fcf0c460a4c13e8287001237ac0008f570aa20be40a3817701a203247918e6103f246d2004c12306860cbc37a872d0aad0016004800d00160014018400d8dfe21a43e2800500ca00341af80ab0ab100360058009800a03c411886ff10d20194017400580a2003437f88690f8a005c0028065002a1bbc00486b907423a5c2e78665012218bc11886d7022a0d2c7dd836900f601842238bc101e61b04586831b17390026028800d0dde005437f8005001200e4005872b01be11c401b8ca50ea22d6a01cc05100721bdc6fd4039802a014400686ef003e14e437b816d0082164c134863a802b012400a86b907420194118862f00a21bfc437874d10d21f14002800b02220dbc06a8bc1173a406c5864015807218bc01c861b002900e60048047132e014400686b9000a1bfc43487c500ca25844ce88dd11fe22240558038808f004c02e80d300a200342b5805f07de0e8411886b900a21bfc43487c5000a0194731853917822efc0238b9c80bf0e8411886ff10d21f140328110808f1bfc437874d1086005c311804712021dd2023c6ff10d21f14032804680bb014400686ff10de210c00b8005001200dc57a8ca51a521cac29c86ef1a121d444808b5b0126349a028c6330093002437b8072802b004c00280150dfe21a442387d90012019457a8c6116b62eec6948af7069e439414f855b07ca191433880a68083002457a403986fe1bfc43788730e9a1fc479e901b00ce3a8c17e80d8806f0024695403180122b72017c0c32451002600282570bc200bc37f8869106e00dc1a5835b00721bdc004801f0c1a211c0188553001601245df88f9176a)) (q (ReplayFast.packedGroup 5 0x3417d801c8037006c04c401d9e463bd47308f57017a3e7200dcb1d161a2d645aa878114d900660028545001617b200ac63100090046002854d001e0a4c382800b0a8a1cbc21b803b085d003e00285490a8a18d427f80050c521c140058549006a153400181090045002e002872f0e0a15348fa8e69001500367ed8fed01ae3f8a005c0050c6a15242a284ff0015001e00380708017001400580030a921c143148701006a008c8ea84788017001438087050c6a18a42a4854d0a8a000c04d843f0032009c01580b71e223f444a982da800f16c406a8006801318a4002c00300a20014089800a800b002c00280a700121cb4017802100ca0f6c024805d069e41543e487c30f961d343e7874f001a01840968edb02960f940e885a908660c4c355400d80fa4734004c0050b420024001856f1bf600e2004c02f00ca01741a7863300e6002c004909f00290026319807300ca0234118802f000a168402e804b00120184377807d0a960f8408d80a703ca24bc03f8313021a0034880822f033201bc019400d805e019402e800500060144319801100e6152c05390550f92210c41d804b069e3e341f487c30bc608d411e804d00120104006800f002b18ac049400f8ce61b8439b8083001d0046017806500ba0d3c001805100960104026800500e60024030854b014e004413280930f8e170484f86e1106a20f411e82351b461f9c3f8850d0a1e027483b831f01ee0fac3038465027500460028073005e0134032805d009600241a7800300a2010400685eb047a08d431580930f8e19cc37088351066097c3f382a10a1a003e28780f70d91002600180510c2e00f2002c04d000a002403b804680130014004800d008e003c03985c300c60194017807d00ba012c1a7800b07c201b4001854700a2029c28580ab00c22644086905501861f3436780930d5207f404a8922801f1cac928800a800b0024002805f00220034017829f069e019402580a3011a01cc311883f0125001600780050c46024a002c009000a0034017803700ca2ee433985c70d750016032800d00be0174017829f00c60d3c82a87c321de0f540ba80050071003e01780650012003401080730cde038c5dc805b006d002601780090cce003c00a80670036002c06f800300f201ec0328bb90236043408990550a6a029c3e187cf23fa00c404580bf0cb21c3c016401b80fe0056395800901be002a007cff300130024007804680130024008c06500b90026023804b0012017c01791510462021c88b400980ca01cc04480b8800b1cac0028014800f3f84778855f1fb900161e280048007007c03280110006083411182210a7a) (q (ReplayFast.packedGroup 4 0x540068011004200040138003000a032c6834005800600846864001803200340048513005e005c064800b002201947578053024e04b4002800f03ca05245dc8c311bce36cc14082931fa608f411a80011f6a033c04b4005828e00c40028022802f003400880170042007a00bc00b0012305c0018d0b005e00440968eaf002e39fc0f28d1e802f051c01880051b0e034400b400b8016000c012400b801600660108011003d002e008800b0032008400e800d0196009a005c513001200440968021001a00bc75780c90016009e27f8016803f004c00684ff0132005a005c01f0196009a002c00b01da0012018c00b01660012017c67b000900a66b78004804f002c66140258016327a00fc00b19a100760058bfa80371c14002401980162fd200bc0050a9200142a680050e021c0c00b86291d963bfc001847a802f3f7c02b8fd70046010c873801922520a341498e6105023c8c75980c71eae03747dc803f000206a41768213002e21ea00cc005000615248c780ad2251004e2a6800480231514002400f800a19ec06480b0801b18e4002400b800a002c2a480350a9a151400187050e0218a400781c500860a4c14682d700220f6400a80550502006431a8e69230202948738f37008a02b448180590fea287c736863d00261944012801b0002) (ReplayFast.packedGroup 1 0x36003400980030002000c040802b010a02dc01481c5005a11d4003400180220004032801500a9000600180130a2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32865 : (runProg 6 (evenMask 217) (s32865,get4 s32865 0) p32865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h74 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s32865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7802 u98 98),(R u1 Z3 1)⟩,⟨Z801,Z4796,Z801,Z801⟩,⟨(R u127 Z1588 127),Z5446,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2633,Z6863,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3911,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4944,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1819,(R Z5568 u93 93),Z1819,Z1819⟩,⟨(R Z2849 u63 63),(R Z7194 u98 98),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4278,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u71 Z1163 71),Z5048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),Z5703,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7385,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z629,Z4482,Z629,Z629⟩,⟨Z1355,Z5315,Z1355,Z1355⟩,⟨(R Z2425 u63 63),Z6751,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3433,(R Z7596 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4827 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1642,Z5476,Z1642,Z1642⟩,⟨(R u116 Z2695 116),(R Z6909 u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4002,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1038,(R (R (R Z4968 u38 38) u93 93) u102 102),Z1038,Z1038⟩,⟨(R Z1893 u38 38),(R (R Z5600 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2878,(R Z7228 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z487 74),Z4334,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R Z1203 u20 20),Z5214,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u44 44),(R (R Z5734 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7447 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u74 Z695 74),(R (R Z4546 u38 38) u102 102),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1386,Z5344,Z1386,Z1386⟩,⟨Z2454,(R Z6785 u98 98),Z2454,Z2454⟩,⟨Z3500,(R Z7651 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R (R Z4854 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),Z5500,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6949 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4068 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z4988,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2923 116),(R Z7269 u98 98),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z543,(R (R (R Z4378 u38 38) u93 93) u102 102),Z543,Z543⟩,⟨(R u84 Z1225 84),Z5241,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2277 108),Z5799,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),Z4654,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1434 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),Z6812,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,(R Z7706 u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z935,Z4899,Z935,Z935⟩,⟨Z1777,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1777,Z1777⟩,⟨(R Z2771 u125 125),(R Z6996 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4220,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R (R Z5008 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2030,(R (R Z5659 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7314,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4428 u38 38) u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 Z1276 121),(R (R Z5265 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z5833,Z2336,Z2336⟩,⟨Z3372,(R Z7541 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z775,Z4746,Z775,Z775⟩,⟨(R u126 Z1546 126),(R Z5423 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6838,Z2560,Z2560⟩,⟨Z3609,(R Z7751 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3656,Z7822,(R u1 Z7 1)⟩,⟨Z806,Z4810,Z806,Z806⟩,⟨(R Z1600 u93 93),Z5450,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2640 116),Z6869,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z261,(R (R Z3930 u38 38) u102 102),Z261,Z261⟩,⟨(R u84 Z1010 84),Z4949,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5574 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 Z2853 127),Z7199,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u74 Z469 74),Z4288,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1171 71),Z5193,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u102 102),(R (R Z5719 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3203 126),(R Z7415 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4492,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1364 u28 28),Z5321,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,(R Z6756 u98 98),Z2431,Z2431⟩,⟨Z3443,(R Z7607 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4834,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1651,Z5483,Z1651,Z1651⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6917,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4016,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,(R Z4973 u93 93),Z1047,Z1047⟩,⟨Z1911,(R (R Z5604 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R Z2903 u52 52) u64 64),Z7241,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z499,Z4344,Z499,Z499⟩,⟨(R u84 Z1209 84),Z5219,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2220 108),(R (R Z5739 u38 38) u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7455,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4596,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1391,(R (R Z5352 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u46 Z2469 46),Z6790,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3506,Z7667,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3805,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z899,Z4871,Z899,Z899⟩,⟨(R u65 Z1701 65),(R Z5512 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2746,(R Z6961 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z335 7),Z4088,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7275,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,(R Z4390 u93 93),Z551,Z551⟩,⟨Z1232,Z5250,Z1232,Z1232⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5807,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1443,Z5385,Z1443,Z1443⟩,⟨(R u57 Z2521 57),Z6818,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7718,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z943,Z4924,Z943,Z943⟩,⟨Z1788,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1788,Z1788⟩,⟨(R u126 Z2809 126),(R Z7010 u98 98),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5024,Z1129,Z1129⟩,⟨Z2047,Z5675,Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z7337,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 (R u74 Z587 74) 108),Z4442,(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5280,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6714,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨Z779,Z4772,Z779,Z779⟩,⟨Z1555,(R Z5428 u93 93),Z1555,Z1555⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6842 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3614,(R Z7758 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,Z7841,(R u1 Z16 1)⟩,⟨Z810,(R Z4817 u93 93),Z810,Z810⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5456 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6877,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3947,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4955 u38 38) u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1851,Z5589,Z1851,Z1851⟩,⟨(R u127 Z2859 127),Z7209,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u74 Z477 74),Z4306,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1177,Z5200,Z1177,Z1177⟩,⟨(R Z2105 u42 42),(R (R Z5725 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3246 127),Z7420,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z654,(R (R Z4524 u38 38) u102 102),Z654,Z654⟩,⟨Z1370,(R Z5331 u93 93),Z1370,Z1370⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,⟨Z3469,Z7620,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4840,Z864,Z864⟩,⟨Z1655,Z5488,Z1655,Z1655⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4024,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,Z4979,Z1062,Z1062⟩,⟨(R Z1921 u102 102),Z5619,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u116 Z2910 116),(R Z7251 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z515,Z4356,Z515,Z515⟩,⟨(R u84 Z1215 84),(R Z5227 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2224 108),(R (R Z5744 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3304 126),(R Z7467 u98 98),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1422 84),Z5358,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2487 108),Z6799,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,Z7677,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4884,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1728,(R Z5525 u93 93),Z1728,Z1728⟩,⟨Z2757,Z6973,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),Z4102,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z4998,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5644,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7286,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4400 u93 93),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u57 Z1244 57),Z5254,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2293 108),Z5818,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩,⟨⟨Z758,Z4734,Z758,Z758⟩,⟨(R (R Z1470 u30 30) u61 61),Z5394,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7738 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3863,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),Z4932,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1802,(R Z5555 u93 93),Z1802,Z1802⟩,⟨Z2825,Z7022,Z2825,Z2825⟩⟩,⟨⟨Z386,(R Z4260 u93 93),Z386,Z386⟩,⟨(R u7 Z1139 7),Z5032,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),Z5683,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3058 121),(R Z7355 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4457,Z599,Z599⟩,⟨(R u74 Z1317 74),Z5289,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6721 u28 28),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨Z787,Z4782,Z787,Z787⟩,⟨Z1565,Z5434,Z1565,Z1565⟩,⟨(R u116 Z2590 116),(R Z6848 u98 98),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3619,(R Z7769 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4822 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,(R (R Z5460 u38 38) u102 102),Z1637,Z1637⟩,⟨Z2655,Z6904,Z2655,Z2655⟩⟩,⟨⟨Z294,Z3984,Z294,Z294⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R u108 Z1862 108),Z5594,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2866 127),Z7220,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4318,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨Z2206,(R (R Z5729 u38 38) u102 102),Z2206,Z2206⟩,⟨(R u127 Z3256 127),Z7438,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4540 u38 38) u102 102),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1379,(R Z5337 u93 93),Z1379,Z1379⟩,⟨(R u127 Z2443 127),Z6773,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3475,(R Z7645 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R (R Z4850 u38 38) u102 102),Z882,Z882⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6939,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1074 u93 93),Z4984,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1981 7),Z5626,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2916 116),Z7259,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z535,(R Z4370 u93 93),Z535,Z535⟩,⟨(R u84 Z1221 84),Z5235,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5789,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3318,Z7474,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4642,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1428 84),(R (R Z5366 u38 38) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2499 108),Z6807,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3531,(R Z7692 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z4889,Z910,Z910⟩,⟨Z1770,(R Z5530 u93 93),Z1770,Z1770⟩,⟨(R Z2766 u125 125),Z6986,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4208,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1119,(R (R Z5004 u38 38) u102 102),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R (R Z5655 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7301,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u74 Z576 74) 108),Z4423,(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨(R u57 Z1254 57),(R (R Z5261 u38 38) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2302 46),Z5824,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3353,(R Z7530 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z769,Z4738,Z769,Z769⟩,⟨(R u126 Z1541 126),(R Z5418 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6832,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R (R Z7745 u28 28) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4939,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1815,(R Z5560 u93 93),Z1815,Z1815⟩,⟨Z2832,Z7182,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4269 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5038,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z5695,Z2064,Z2064⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7364,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4472 u38 38) u102 102),Z620,Z620⟩,⟨(R u74 Z1328 74),Z5298,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2406,Z6726,Z2406,Z2406⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z796,(R (R Z4788 u38 38) u102 102),Z796,Z796⟩,⟨(R Z1579 u63 63),Z5439,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2613,(R Z6857 u98 98),Z2613,Z2613⟩,⟨Z3635,Z7784,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7809 u98 98),(R u1 Z4 1)⟩,⟨Z803,(R Z4799 u93 93),Z803,Z803⟩,⟨(R u127 Z1589 127),Z5447,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2634 u52 52),Z6864,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3915,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z4945,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,(R Z5569 u93 93),Z1822,Z1822⟩,⟨(R Z2850 u63 63),Z7195,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4282,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5051,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),Z5705,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7387,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z632,Z4484,Z632,Z632⟩,⟨Z1358,(R (R Z5316 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2426 u63 63),Z6752,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3434,Z7599,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4830,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,Z5478,Z1646,Z1646⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6910,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4005 u38 38) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1041,(R Z4970 u93 93),Z1041,Z1041⟩,⟨(R Z1894 u38 38),(R (R Z5601 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,Z7231,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4338,Z493,Z493⟩,⟨(R Z1205 u20 20),Z5215,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u44 44),(R (R Z5735 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7448 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4548 u38 38) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1388,Z5346,Z1388,Z1388⟩,⟨(R u46 Z2456 46),Z6786,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R (R Z4855 u38 38) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z5504,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6950,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4076,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z4989,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5633,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2928,(R Z7271 u98 98),Z2928,Z2928⟩⟩,⟨⟨Z544,(R (R (R Z4379 u38 38) u93 93) u102 102),Z544,Z544⟩,⟨(R u84 Z1226 84),Z5244,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5800,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),Z4662,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1435 84),(R (R Z5371 u38 38) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z6813,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R Z7707 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z156,Z3841,Z156,Z156⟩,⟨(R Z938 u20 20),Z4901,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1779,Z1779⟩,⟨(R u126 Z2800 126),(R Z6998 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,(R (R Z5009 u38 38) u102 102),Z1126,Z1126⟩,⟨Z2035,(R (R Z5660 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z583 74),Z4434,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u121 Z1277 121),(R (R Z5266 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5835,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨Z776,Z4747,Z776,Z776⟩,⟨(R Z1547 u93 93),(R Z5425 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2570,(R Z6839 u28 28),Z2570,Z2570⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z7824,(R u1 Z11 1)⟩,⟨Z807,Z4811,Z807,Z807⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z6871,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z264,(R (R Z3931 u38 38) u102 102),Z264,Z264⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4952 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5577 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2854,Z7203,Z2854,Z2854⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4292,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u71 Z1172 71),Z5196,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R Z5720 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),Z7416,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4504,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1365 u28 28),Z5324,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2433 127),Z6757,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3445,Z7612,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4835,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,Z5484,Z1652,Z1652⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6918,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4018,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z4974 u93 93),Z1049,Z1049⟩,⟨Z1914,(R (R Z5605 u38 38) u102 102),Z1914,Z1914⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7242,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,Z4347,Z500,Z500⟩,⟨Z1210,(R Z5223 u93 93),Z1210,Z1210⟩,⟨(R u108 Z2221 108),(R (R Z5740 u38 38) u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7461 u98 98),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4602,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1392,Z5355,Z1392,Z1392⟩,⟨(R (R Z2479 u44 44) u64 64),Z6794,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3517,Z7668,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4873,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,Z6964,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,Z4995,Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z5639,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7278,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4392 u93 93),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1235,Z5251,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5808,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3333,Z7507,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),Z4702,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1461,Z5390,Z1461,Z1461⟩,⟨(R u57 Z2524 57),(R Z6821 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3569,Z7720,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),Z4925,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,(R Z5551 u93 93),Z1790,Z1790⟩,⟨(R u126 Z2813 126),(R Z7011 u98 98),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4255,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5025,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z5676,Z2048,Z2048⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7346,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u108 (R u74 Z588 74) 108),Z4443,(R u108 (R u74 Z588 74) 108),(R u108 (R u74 Z588 74) 108)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5282,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6717,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3380,(R Z7568 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z780,Z4775,Z780,Z780⟩,⟨Z1556,(R Z5429 u93 93),Z1556,Z1556⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6843 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3615,(R Z7760 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4819 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5457 u38 38) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6882,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3967,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4957,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5590,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u127 Z2860 127),Z7210,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4313 u93 93),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1182,Z5203,Z1182,Z1182⟩,⟨Z2189,(R (R Z5726 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3247 127),Z7427,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4526 u38 38) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1373,(R Z5332 u93 93),Z1373,Z1373⟩,⟨(R u127 Z2439 127),(R Z6769 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3470,(R Z7633 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z871,Z4841,Z871,Z871⟩,⟨Z1656,Z5489,Z1656,Z1656⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6926,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4026,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),(R (R Z4980 u38 38) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1922 u102 102),Z5621,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2911 116),(R Z7252 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z519,Z4358,Z519,Z519⟩,⟨Z1217,(R Z5231 u93 93),Z1217,Z1217⟩,⟨(R u108 Z2225 108),(R (R Z5745 u38 38) u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3305 126),Z7468,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1424,Z5361,Z1424,Z1424⟩,⟨Z2489,Z6800,Z2489,Z2489⟩,⟨Z3524,(R (R Z7689 u28 28) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4885,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5526 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2758,Z6976,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,Z4999,Z1115,Z1115⟩,⟨(R u71 Z2013 71),Z5647,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7295,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z573 74),(R Z4408 u93 93),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u57 Z1245 57),Z5256,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨Z3341,(R Z7524 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z759,Z4735,Z759,Z759⟩,⟨(R (R Z1471 u30 30) u61 61),Z5397,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6828,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R (R Z7741 u28 28) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z189,Z3864,Z189,Z189⟩,⟨(R u84 Z952 84),Z4934,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R Z5556 u93 93),Z1805,Z1805⟩,⟨Z2826,Z7024,Z2826,Z2826⟩⟩,⟨⟨Z387,Z4262,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),Z5685,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z3059 121),(R Z7356 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,Z4460,Z605,Z605⟩,⟨(R u74 Z1320 74),Z5290,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2401,(R Z6723 u98 98),Z2401,Z2401⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨Z788,(R Z4785 u93 93),Z788,Z788⟩,⟨Z1574,Z5435,Z1574,Z1574⟩,⟨Z2593,Z6849,Z2593,Z2593⟩,⟨Z3620,(R Z7770 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z4823 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,(R (R Z5461 u38 38) u102 102),Z1638,Z1638⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R Z295 u102 102),Z3986,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1025,Z4964,Z1025,Z1025⟩,⟨(R u116 Z1863 116),Z5595,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 Z2868 127),Z7221,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4322,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨Z2207,(R (R Z5730 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u127 Z3257 127),(R Z7444 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u74 Z684 74),(R (R Z4542 u38 38) u102 102),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1381,Z5340,Z1381,Z1381⟩,⟨(R u127 Z2444 127),Z6774,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3488,(R Z7646 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R (R Z4851 u38 38) u102 102),Z883,Z883⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2713 116),Z6940,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1075 u93 93),Z4985,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1984 7),Z5627,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2917 116),(R Z7265 u98 98),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z538,(R Z4374 u93 93),Z538,Z538⟩,⟨Z1222,(R (R Z5236 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5790,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3319,Z7476,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1429 84),(R (R Z5367 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2500,(R Z6808 u28 28),Z2500,Z2500⟩,⟨Z3545,(R Z7694 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4891,Z915,Z915⟩,⟨Z1771,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1771,Z1771⟩,⟨(R Z2767 u125 125),(R (R Z6993 u28 28) u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4210 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,(R (R Z5005 u38 38) u102 102),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R (R Z5656 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z577,Z4424,Z577,Z577⟩,⟨(R u121 Z1265 121),(R (R Z5262 u38 38) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2304 46),Z5825,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨Z770,Z4739,Z770,Z770⟩,⟨(R u126 Z1542 126),(R Z5419 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),Z6833,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7747 u28 28) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4940,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1816,(R Z5563 u93 93),Z1816,Z1816⟩,⟨Z2837,Z7189,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4270 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5696,Z2074,Z2074⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7370 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4477,Z621,Z621⟩,⟨(R u74 Z1331 74),Z5304,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2408,Z6728,Z2408,Z2408⟩,⟨Z3425,(R Z7591 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z798,Z4790,Z798,Z798⟩,⟨Z1584,Z5440,Z1584,Z1584⟩,⟨Z2626,(R Z6858 u98 98),Z2626,Z2626⟩,⟨Z3641,(R Z7797 u98 98),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7818,(R u1 Z5 1)⟩,⟨Z804,(R (R Z4802 u38 38) u102 102),Z804,Z804⟩,⟨(R u127 Z1597 127),Z5448,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2635 u52 52),Z6866,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3919 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z4946,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z5572 u93 93),Z1825,Z1825⟩,⟨(R Z2851 u63 63),Z7196,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4284,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u102 102),(R (R Z5717 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7405,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z646 u93 93),Z4486,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1361,Z5318,Z1361,Z1361⟩,⟨Z2429,Z6753,Z2429,Z2429⟩,⟨Z3437,(R Z7605 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,Z5481,Z1649,Z1649⟩,⟨(R u116 Z2697 116),Z6911,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4006 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R Z4971 u93 93),Z1044,Z1044⟩,⟨Z1908,(R (R Z5602 u38 38) u102 102),Z1908,Z1908⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7232,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z496,Z4340,Z496,Z496⟩,⟨Z1206,Z5216,Z1206,Z1206⟩,⟨(R Z2213 u44 44),(R (R Z5736 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7450 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1389,Z5347,Z1389,Z1389⟩,⟨(R u46 Z2458 46),Z6787,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3503,(R Z7660 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3801,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z892 84),(R (R Z4856 u38 38) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1675 1),(R Z5509 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6953,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4078 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z4991 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5634,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R (R (R Z4380 u38 38) u93 93) u102 102),Z545,Z545⟩,⟨(R u84 Z1227 84),(R (R Z5247 u38 38) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5802,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),Z4664,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1437 84),Z5382,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2515 57),Z6815,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7712,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨(R Z940 u20 20),Z4922,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z7003,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4228,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R (R Z5010 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2036,(R (R Z5661 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u57 Z3034 57),Z7325,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z584 74),Z4437,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R Z1282 u93 93),Z5278,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z5848,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨Z777,Z4749,Z777,Z777⟩,⟨Z1553,(R Z5426 u93 93),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6840 u28 28) u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7754 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,Z7826,(R u1 Z13 1)⟩,⟨Z808,(R Z4814 u93 93),Z808,Z808⟩,⟨Z1614,Z5452,Z1614,Z1614⟩,⟨(R u116 Z2644 116),Z6873,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z268,Z3939,Z268,Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4953,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1849 108),(R Z5578 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2855,Z7204,Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4296,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u71 Z1174 71),(R (R Z5197 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R (R Z5722 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7417,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4508,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1368,(R Z5328 u93 93),Z1368,Z1368⟩,⟨(R u127 Z2435 127),Z6758,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4836,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,Z5485,Z1653,Z1653⟩,⟨(R u116 Z2704 116),Z6920,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4020,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,(R Z4975 u93 93),Z1053,Z1053⟩,⟨(R Z1919 u102 102),(R (R Z5606 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2905 116),(R (R Z7249 u28 28) u98 98),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z503,Z4348,Z503,Z503⟩,⟨Z1212,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1212,Z1212⟩,⟨(R u108 Z2222 108),(R (R Z5741 u38 38) u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7463 u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4604,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨(R u108 Z2485 108),Z6795,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z7673,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3823,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z902 84),Z4877,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1706 u98 98) u105 105),(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨Z2749,Z6965,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z337 7),Z4094,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5640,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7280,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4394 u93 93),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u57 Z1239 57),Z5252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5812,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),Z4714,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1464,Z5391,Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z6822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7735 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z4926 u38 38) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5552 u93 93),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z7016,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4256,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,Z5678,Z2050,Z2050⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7347,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z589,Z4455,Z589,Z589⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5286,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6719,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3382,Z7572,Z3382,Z3382⟩⟩,⟨⟨Z782,Z4778,Z782,Z782⟩,⟨Z1558,Z5431,Z1558,Z1558⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6845 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3616,(R Z7762 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4820 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5458 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6902,Z2651,Z2651⟩⟩,⟨⟨Z287,Z3976,Z287,Z287⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4960,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1853 108),Z5592,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2862 127),(R Z7217 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4315 u93 93),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1184,Z5205,Z1184,Z1184⟩,⟨Z2200,(R (R Z5727 u38 38) u102 102),Z2200,Z2200⟩,⟨(R u127 Z3254 127),Z7428,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4528 u38 38) u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1377,(R Z5334 u93 93),Z1377,Z1377⟩,⟨Z2440,(R Z6771 u98 98),Z2440,Z2440⟩,⟨Z3471,Z7634,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨Z873,Z4843,Z873,Z873⟩,⟨Z1657,Z5490,Z1657,Z1657⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6933,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z4982,Z1072,Z1072⟩,⟨Z1923,Z5622,Z1923,Z1923⟩,⟨Z2913,(R Z7254 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z525,Z4359,Z525,Z525⟩,⟨(R u84 Z1219 84),(R Z5232 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R (R Z5748 u38 38) u102 102),Z2233,Z2233⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4628,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1425 84),(R (R Z5364 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2497 108),Z6801,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3528,(R Z7690 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4886,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5528 u93 93),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2761,(R Z6982 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z4192,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1116,Z5000,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5648,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7297 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z574 74),(R Z4414 u93 93),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u57 Z1248 57),(R (R Z5259 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2296 46),Z5821,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3351,(R Z7525 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z764,Z4736,Z764,Z764⟩,⟨(R (R Z1472 u30 30) u61 61),Z5403,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R (R Z7742 u28 28) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨Z1813,(R Z5557 u93 93),Z1813,Z1813⟩,⟨Z2828,Z7026,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z5688,Z2055,Z2055⟩,⟨(R u121 Z3060 121),(R Z7357 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z609,Z4462,Z609,Z609⟩,⟨(R u74 Z1322 74),Z5292,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2402,Z6724,Z2402,Z2402⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z790,Z4786,Z790,Z790⟩,⟨(R Z1577 u63 63),Z5436,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2599 116),Z6850,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3632,Z7776,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z4824 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1639,(R (R Z5462 u38 38) u102 102),Z1639,Z1639⟩,⟨Z2659,Z6906,Z2659,Z2659⟩⟩,⟨⟨(R Z296 u102 102),(R Z3994 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1028,(R Z4966 u93 93),Z1028,Z1028⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5596,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u127 Z2869 127),Z7222,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R (R Z4326 u38 38) u102 102),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1198,(R (R Z5211 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2208,(R (R Z5732 u38 38) u102 102),Z2208,Z2208⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7445 u28 28) u98 98),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4544 u38 38) u102 102),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1384,(R (R Z5341 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u127 Z2446 127),Z6782,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3491,(R Z7647 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,(R (R Z4852 u38 38) u102 102),Z884,Z884⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z6941,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z4058,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z4986,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z7266 u98 98),Z2920,Z2920⟩⟩,⟨⟨Z540,(R Z4376 u93 93),Z540,Z540⟩,⟨Z1223,Z5238,Z1223,Z1223⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5797,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3320,Z7478,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z736 71),Z4650,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1431 84),(R (R Z5368 u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2504 u110 110),(R Z6810 u98 98),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3546,Z7699,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨Z1773,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1773,Z1773⟩,⟨(R Z2769 u125 125),(R Z6994 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4212 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,(R (R Z5006 u38 38) u102 102),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R (R Z5657 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7309,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z578,(R (R Z4425 u38 38) u102 102),Z578,Z578⟩,⟨(R u121 Z1270 121),(R (R Z5263 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2308,Z5826,Z2308,Z2308⟩,⟨Z3357,(R Z7539 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z771,(R (R Z4740 u38 38) u102 102),Z771,Z771⟩,⟨(R u126 Z1544 126),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),Z6834,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R Z7748 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4941 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1817,(R Z5564 u93 93),Z1817,Z1817⟩,⟨Z2838,Z7190,Z2838,Z2838⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4271 u38 38) u102 102),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1149 7),Z5042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5698,Z2076,Z2076⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7377,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4478,Z623,Z623⟩,⟨(R Z1336 u122 122),Z5308,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2412,Z6749,Z2412,Z2412⟩,⟨Z3427,(R Z7592 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z799,Z4793,Z799,Z799⟩,⟨Z1585,(R (R Z5443 u38 38) u102 102),Z1585,Z1585⟩,⟨Z2629,(R Z6860 u98 98),Z2629,Z2629⟩,⟨Z3642,(R Z7798 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7820,(R u1 Z6 1)⟩,⟨Z805,Z4804,Z805,Z805⟩,⟨(R u127 Z1598 127),Z5449,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2637 u52 52),Z6868,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z247,Z3927,Z247,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4947,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,(R Z5573 u93 93),Z1831,Z1831⟩,⟨Z2852,Z7197,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z430 65),Z4286,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5054,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R (R Z5718 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z647,Z4488,Z647,Z647⟩,⟨(R Z1363 u28 28),Z5319,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 Z2430 127),(R Z6754 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3441,(R Z7606 u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4833,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1650,Z5482,Z1650,Z1650⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6916,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4014,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R Z4972 u93 93),Z1046,Z1046⟩,⟨Z1909,(R (R Z5603 u38 38) u102 102),Z1909,Z1909⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7238 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z497,Z4342,Z497,Z497⟩,⟨(R Z1207 u20 20),Z5217,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2214 u44 44),(R (R Z5738 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7452 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4594,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1390,Z5349,Z1390,Z1390⟩,⟨Z2463,Z6788,Z2463,Z2463⟩,⟨Z3505,(R Z7661 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R (R Z4857 u38 38) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6959,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4080 u38 38) u102 102),Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),Z4993,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5635,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7273,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z546,(R Z4386 u93 93),Z546,Z546⟩,⟨Z1228,Z5249,Z1228,Z1228⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5804,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3327,(R Z7502 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1438 84),Z5384,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7713,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),(R Z4923 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1787,Z1787⟩,⟨(R u126 Z2807 126),(R Z7009 u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4253,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,Z5023,Z1128,Z1128⟩,⟨Z2038,Z5674,Z2038,Z2038⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7326,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u108 (R u74 Z585 74) 108),Z4440,(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨Z1288,Z5279,Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),Z5854,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,Z7554,Z3376,Z3376⟩⟩,⟨⟨Z778,Z4768,Z778,Z778⟩,⟨Z1554,(R Z5427 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R Z7756 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z7834,(R u1 Z15 1)⟩,⟨Z809,(R (R (R Z4815 u38 38) u93 93) u102 102),Z809,Z809⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5455 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z6875,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3942,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1013 84),Z4954,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1850 116),(R (R Z5587 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u127 Z2856 127),(R Z7205 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4300,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u71 Z1175 71),Z5199,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R Z5723 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3245 127),Z7418,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z652,(R (R Z4518 u38 38) u102 102),Z652,Z652⟩,⟨Z1369,(R (R (R Z5329 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨(R u127 Z2437 127),Z6759,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3447,Z7618,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R (R Z4838 u38 38) u102 102),Z859,Z859⟩,⟨Z1654,Z5486,Z1654,Z1654⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6921,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4022,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z4976 u93 93),Z1056,Z1056⟩,⟨(R Z1920 u102 102),Z5617,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2908,(R Z7250 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z514,Z4350,Z514,Z514⟩,⟨(R u84 Z1213 84),(R Z5226 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2223 108),(R (R Z5743 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3303 126),(R Z7465 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4610,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨(R u108 Z2486 108),(R Z6798 u98 98),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,Z7675,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R u84 Z903 84),Z4883,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1715,(R Z5524 u93 93),Z1715,Z1715⟩,⟨Z2755,(R Z6972 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z338 7),Z4096,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z5643,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7282,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4396 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1242 57),Z5253,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2286 108),Z5817,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨Z754,Z4716,Z754,Z754⟩,⟨(R (R Z1469 u30 30) u61 61),Z5392,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7736 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3862,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z4928,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1792,(R Z5553 u93 93),Z1792,Z1792⟩,⟨(R Z2821 u102 102),Z7017,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4258 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z5682,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7354 u28 28) u98 98),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u108 Z591 108),Z4456,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5287,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6720,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z783,Z4781,Z783,Z783⟩,⟨Z1559,(R (R Z5432 u38 38) u102 102),Z1559,Z1559⟩,⟨(R u116 Z2587 116),(R Z6847 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3617,(R Z7767 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),(R Z4821 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1635,(R (R Z5459 u38 38) u102 102),Z1635,Z1635⟩,⟨Z2652,Z6903,Z2652,Z2652⟩⟩,⟨⟨Z290,Z3982,Z290,Z290⟩,⟨(R u84 Z1017 84),Z4961,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5593,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u127 Z2865 127),(R Z7219 u98 98),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4316 u93 93),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1191,(R Z5208 u93 93),Z1191,Z1191⟩,⟨Z2204,(R (R Z5728 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u127 Z3255 127),Z7437,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4532 u38 38) u102 102),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1378,(R Z5335 u93 93),Z1378,Z1378⟩,⟨(R u127 Z2441 127),Z6772,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3472,Z7637,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,Z4845,Z881,Z881⟩,⟨Z1658,Z5491,Z1658,Z1658⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6934,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1073 u93 93),Z4983,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1977,Z5625,Z1977,Z1977⟩,⟨Z2914,(R Z7256 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨(R u84 Z1220 84),(R Z5233 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2241 u105 105),(R (R Z5750 u38 38) u102 102),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4640,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1426,(R (R Z5365 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u108 Z2498 108),Z6806,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3530,(R Z7691 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,Z4887,Z908,Z908⟩,⟨Z1768,(R Z5529 u93 93),Z1768,Z1768⟩,⟨Z2764,Z6983,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z4196,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R (R Z5003 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R (R Z5654 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7300,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u74 Z575 74),Z4422,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u57 Z1253 57),(R (R Z5260 u38 38) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2299 46),Z5823,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z765,(R Z4737 u93 93),Z765,Z765⟩,⟨(R u126 Z1539 126),Z5408,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),(R Z6831 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R (R Z7743 u28 28) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z4938 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,(R Z5559 u93 93),Z1814,Z1814⟩,⟨Z2831,(R Z7178 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z401 1),Z4268,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),Z5037,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z5691,Z2061,Z2061⟩,⟨Z3071,(R Z7359 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z611,(R (R Z4470 u38 38) u102 102),Z611,Z611⟩,⟨(R u74 Z1326 74),Z5296,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2403,Z6725,Z2403,Z2403⟩,⟨Z3390,(R (R Z7589 u28 28) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z794,Z4787,Z794,Z794⟩,⟨(R Z1578 u63 63),Z5437,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6856 u98 98),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3633,Z7782,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4826,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,Z5475,Z1640,Z1640⟩,⟨Z2665,(R Z6907 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z297 u102 102),(R Z3996 u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1032,(R Z4967 u93 93),Z1032,Z1032⟩,⟨Z1871,(R (R Z5599 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2874,Z7227,Z2874,Z2874⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R (R Z4328 u38 38) u102 102),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨Z1202,Z5213,Z1202,Z1202⟩,⟨Z2209,(R (R Z5733 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7446 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u74 Z690 74),(R (R Z4545 u38 38) u102 102),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1385,Z5343,Z1385,Z1385⟩,⟨Z2449,(R Z6783 u28 28),Z2449,Z2449⟩,⟨Z3498,(R Z7649 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R (R Z4853 u38 38) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),Z5496,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,Z6945,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z4987,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5629,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2921 116),(R Z7267 u98 98),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z541,(R (R (R Z4377 u38 38) u93 93) u102 102),Z541,Z541⟩,⟨Z1224,Z5239,Z1224,Z1224⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5798,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z739 71),Z4652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1433,(R (R Z5369 u38 38) u102 102),Z1433,Z1433⟩,⟨Z2507,Z6811,Z2507,Z2507⟩,⟨Z3550,(R Z7705 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,Z4895,Z932,Z932⟩,⟨Z1776,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1776,Z1776⟩,⟨(R Z2770 u125 125),(R Z6995 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4218,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R (R Z5007 u38 38) u102 102),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R (R Z5658 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7310 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z580,(R (R Z4426 u38 38) u102 102),Z580,Z580⟩,⟨(R u121 Z1271 121),(R (R Z5264 u38 38) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z5832,Z2310,Z2310⟩,⟨Z3359,(R Z7540 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z774,Z4745,Z774,Z774⟩,⟨(R u126 Z1545 126),(R Z5422 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2556,Z6836,Z2556,Z2556⟩,⟨Z3608,(R Z7749 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3899,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4943,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1818,(R Z5566 u93 93),Z1818,Z1818⟩,⟨Z2848,(R Z7192 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4272 u38 38) u102 102),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z1158 71),Z5047,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u102 102),Z5700,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7383,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4480,Z625,Z625⟩,⟨Z1341,(R Z5313 u93 93),Z1341,Z1341⟩,⟨Z2423,Z6750,Z2423,Z2423⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z800,Z4794,Z800,Z800⟩,⟨(R u127 Z1586 127),Z5445,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2632,(R Z6862 u98 98),Z2632,Z2632⟩,⟨Z3644,(R Z7800 u98 98),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32865 ok32865)
