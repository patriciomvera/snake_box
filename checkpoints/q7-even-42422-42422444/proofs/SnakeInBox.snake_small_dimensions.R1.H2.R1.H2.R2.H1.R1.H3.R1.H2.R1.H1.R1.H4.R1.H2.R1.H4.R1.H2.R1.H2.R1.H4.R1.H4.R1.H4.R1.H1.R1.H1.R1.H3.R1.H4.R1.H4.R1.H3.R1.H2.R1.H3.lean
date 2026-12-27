import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s41292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8191102054232423186464) (lf 57349)) (node (lf 12953329823) (lf 981886982677020730) (lf 12953329823) (lf 12953329823)) (node (lf 1581245) (lf 8855301945472603127860) (lf 1581245) (lf 1581245)) (node (lf 1585320401457250336) (lf 6051252706886319079432) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9740205143286557491204) (lf 3244363) (lf 7305766430581369323562) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 125351037239307) (lf 12416508041) (lf 12416508041)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 7305577262904345001996) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1026922976333217816) (lf 7449468967) (lf 7449468967)) (node (lf 13624713357) (lf 8855419045659984740416) (lf 13624713357) (lf 13624713357)) (node (lf 16175177905) (lf 7453205263087864905748) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261021641035644936) (lf 1116987274648551468) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 846777897163571348) (lf 7896071249239915102252) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14161584277) (lf 9150639022727563657306) (lf 14161584277) (lf 14161584277)) (node (lf 2105593) (lf 7231871356900223533078) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335429) (lf 3244337) (lf 8191237162221244547104) (lf 1335429)) (node (lf 12013887651) (lf 105562444988480) (lf 12013887651) (lf 12013887651)) (node (lf 12953575611) (lf 981883681256456244) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 7674584199774221926408) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1206988890464952330) (lf 3162463) (lf 909834889216999492) (lf 1206988890464952330)) (node (lf 58827831877675) (lf 1053967664244621323) (lf 58827831877675) (lf 58827831877675)) (node (lf 15369543875) (lf 8043645209526441345082) (lf 15369543875) (lf 15369543875)) (node (lf 15906726117) (lf 6493947545257412608012) (lf 15906726117) (lf 15906726117))) (node (node (lf 3422740499) (lf 100064618266648) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446957) (lf 136347495497752) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 119853210615880) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 828755799856988180) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 981883683873701940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802102669463) (lf 8412679162496524402732) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 9150639029324633423974) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 15369281699) (lf 119855827861576) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028256) (lf 8855473082258443518004) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 7674638242969750470664) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385031) (lf 3359083) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 1117024658043895920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211393151171) (lf 8412697184591615311930) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076833839) (lf 828753600296828940) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1243006692703223812) (lf 131950455947288) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132503030833297) (lf 1117018059967332376) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 1080992560946430024) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 7305766418486741418004) (lf 2023607) (lf 2023607))) (node (node (lf 1302559) (lf 1080962875944468532) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 8855464070661142249516) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586587) (lf 5534689829625983565832) (lf 6107586587) (lf 6107586587)) (node (lf 3293453) (lf 7453205266386399789082) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 909828290939273254) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1080981567373705302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 981884780365283382) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 7453376393276635529224) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 981883680853491736) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063694858) (lf 981890277923422272) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943791) (lf 7674728317161321299980) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546404981246148614) (lf 981879285827190828) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 819749695013699628) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 17181802684) (lf 6051252714582900473878) (lf 17181802684) (lf 17181802684))) (node (node (lf 12819095707) (lf 1026920779659116598) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 7084387492795500675124) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 6051207670890045292552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 7305703371390492999706) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 828759099197227040) (lf 548869)) (node (lf 2617548835) (lf 1026922976333217803) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 98962489540660) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 828750301493461000) (lf 7181492323) (lf 7181492323))) (node (node (lf 106507) (lf 3178833) (lf 936849889374634032) (lf 106507)) (node (lf 11879620745) (lf 126453166162016) (lf 11879620745) (lf 11879620745)) (node (lf 14161600707) (lf 1080963973644025910) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245323) (lf 8781316788803793485836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879456905) (lf 98965106622475) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1116994970222805016) (lf 12819243183) (lf 12819243183)) (node (lf 15906513037) (lf 1053947873035288640) (lf 15906513037) (lf 15906513037)) (node (lf 16174948529) (lf 828752501322055700) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738740763) (lf 819754091852234763) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 8633941012189639344172) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1080989262411497568) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 828755799991205910) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3391797) (lf 6272640672762163413028) (lf 1597575)) (node (lf 29140078338083) (lf 105562176749632) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 8855419039062914973748) (lf 12953575583) (lf 12953575583)) (node (lf 1603336999258325028) (lf 7231871349203642138632) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11611021453) (lf 3408225) (lf 909835988728627270) (lf 11611021453)) (node (lf 90068884532267569981440010) (lf 1117018060974129252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369543813) (lf 9150449853951027707962) (lf 15369543813) (lf 15369543813)) (node (lf 1974509) (lf 8781343810401557757964) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 105562176487448) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1080981565829988376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449731143) (lf 1080983764853276744) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7231916391796985692180) (lf 2023543) (lf 2023543))) (node (node (lf 10403094669) (lf 98965106982964) (lf 10403094669) (lf 10403094669)) (node (lf 135802505322647) (lf 981879283209945132) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577650887) (lf 5534653800828964536328) (lf 16577650887) (lf 16577650887)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3211583) (lf 7305766427282834440228) (lf 4630683653)) (node (lf 11611185285) (lf 126452897726536) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421873) (lf 9150666023434607001652) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 891813890416492552) (lf 16040911075) (lf 16040911075))) (node (node (lf 81605370723245044590002182) (lf 3539307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 94562832187416) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 1035930175722487866) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503521126143398363182) (lf 7010528436916257636364) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12147925125) (lf 810742494416699403) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607889) (lf 6862999537914772619308) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 8412697199984778100822) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 837769595309211702) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 9150638997438796218412) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 6124985639985762959368) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7453223280784909303834) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3162439) (lf 7305766428382346068006) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1026940570868416602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 1116992771199664182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 8191291192222633558024) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 1053941275965161496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772278987) (lf 1116998268757803072) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 7231799298206673846292) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 94564442800139) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 8486322023603420708908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 9150639020528540401750) (lf 6107586579) (lf 6107586579)) (node (lf 17248936159) (lf 7231844335302459260950) (lf 17248936159) (lf 17248936159))) (node (node (lf 14966841503) (lf 1053942377423388726) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 8412553066105004310580) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913148743045081579550) (lf 828744803935240200) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 909828290133966874) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 882806692772347936) (lf 548875)) (node (lf 3422871587) (lf 1053944574500093963) (lf 3422871587) (lf 3422871587)) (node (lf 35738356211759) (lf 1080962874132201524) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3293521) (lf 7674728336952530599984) (lf 1155211)) (node (lf 1351817) (lf 131950455947360) (lf 1351817) (lf 1351817)) (node (lf 8338874188302428700867) (lf 8855464076158700388406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 6272568601973985820684) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 126452897726475) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 1035933474257109016) (lf 16040452267) (lf 16040452267)) (node (lf 129756332376204) (lf 8855464081656258527296) (lf 129756332376204) (lf 129756332376204)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 864790093561856052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578662) (lf 94564443029548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427317907479) (lf 1080992560946430048) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 828759098526138390) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3522869) (lf 828755800930730020) (lf 1335443)) (node (lf 55528894341157) (lf 1035933474257109003) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1053941275965521972) (lf 12819325103) (lf 12819325103)) (node (lf 15369789605) (lf 8781397851398063046664) (lf 15369789605) (lf 15369789605))) (node (node (lf 1417357) (lf 3375461) (lf 936859785516154954) (lf 1417357)) (node (lf 129205167038635) (lf 1080990361923141643) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630151028807) (lf 1035930175722291258) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941677) (lf 7305631306099873546252) (lf 1941677) (lf 1941677))) (node (node (lf 14161207443) (lf 119855827861528) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1053962166686400536) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 128649974775880) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 8781442893991406600212) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 1035926879402246196) (lf 12684894357) (lf 12684894357)) (node (lf 9076653869361651925142) (lf 8855419034664868462636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 6272523563778688778248) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 8781532967083465801750) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3326271) (lf 6494019617145101828134) (lf 11074084997)) (node (lf 15369281669) (lf 136348502523976) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744825) (lf 9150422830154240180278) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 1071957875511640072) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 1035922479140667416) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 40136939708425) (lf 8486529196882861523002) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 7010555458514021908492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 30238247673875) (lf 837764092583575563) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 810742497369554988) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 1026938369496318038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3080313) (lf 8781541973183208931348) (lf 3080313) (lf 3080313))) (node (node (lf 4228112407) (lf 864791188308672523) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 819754093060210740) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7231790284410349322248) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 7305658335394219212826) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3293511) (lf 7453376409769309945894) (lf 1368199)) (node (lf 15503646887) (lf 1053962168632688730) (lf 15503646887) (lf 15503646887)) (node (lf 9445602263833815416992) (lf 8634040096878999814198) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712081637) (lf 5903624713299868942348) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 100060390408216) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 8486466149786613104704) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 8191029990041315360788) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963870385950048390) (lf 1026915279751708683) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 169328347856916) (lf 8043618180232095678508) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728659) (lf 1080983764853325914) (lf 1728659) (lf 1728659)) (node (lf 16577847487) (lf 6125057705276382412822) (lf 16577847487) (lf 16577847487))) (node (node (lf 53328528793625) (lf 1080963973643681803) (lf 53328528793625) (lf 53328528793625)) (node (lf 846779546229620890) (lf 9150422829054728552500) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 7674521149379438624776) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 7305793443383040573466) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1116994970222805003) (lf 15235063971) (lf 15235063971)) (node (lf 11732417495893667069982) (lf 8412679166894570913844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 828752500516749320) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3490135) (lf 891817192172601406) (lf 1155085)) (node (lf 1515657) (lf 136347495694347) (lf 1515657) (lf 1515657)) (node (lf 1459205866317692932) (lf 8855491097756464660534) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071986469458493610) (lf 8781325796003048243212) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812111379) (lf 98959536357383) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 6443040792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 7453232284685629177876) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12550627475) (lf 98960878764043) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957911) (lf 1080958476085690412) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419007622332438) (lf 9150621013826612281444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3285391) (lf 855785094336987158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3506487) (lf 7674611236765148987428) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1116998269764829248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7084410014100092207262) (lf 8634103146174271488052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1062975421309026468) (lf 828759097586614280) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 1080992562489983082) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 963872581281824826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 7010501415318493364236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 125351036649483) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 126450683084824) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 1053967664244621384) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 909828289731313684) (lf 16712130775) (lf 16712130775))) (node (node (lf 103364831690900) (lf 1053941275965161483) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115288719541) (lf 1053936877919010860) (lf 106115288719541) (lf 106115288719541)) (node (lf 2040023) (lf 7305541231908302716936) (lf 2040023) (lf 2040023)) (node (lf 3178765) (lf 8191291199919214952470) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 1368103) (lf 1026938369496236043) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 8412580088802280210486) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 3408241) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 837768490630152216) (lf 103915460059301) (lf 103915460059301)) (node (lf 1477224663142137864) (lf 8634112156672061128762) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175194319) (lf 909828289194442764) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447000599) (lf 94562832187403) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 8855247897879028072492) (lf 12550840499) (lf 12550840499)) (node (lf 16174948559) (lf 1117010363385905238) (lf 16174948559) (lf 16174948559)) (node (lf 2039993) (lf 8781587009179482718228) (lf 2039993) (lf 2039993))) (node (node (lf 10805829783) (lf 981884783653765174) (lf 10805829783) (lf 10805829783)) (node (lf 1414162721943142426) (lf 8486322028001467220020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 8191020976244990836744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 7231916403891613597738) (lf 40133852274697)) (node (lf 12416508069) (lf 1117012562409111563) (lf 12416508069) (lf 12416508069)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 136355549855972) (lf 6493920523659648335884) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 102259413696536) (lf 3154468903) (lf 3154468903)) (node (lf 14027415749) (lf 981890278326222912) (lf 14027415749) (lf 14027415749)) (node (lf 16175194289) (lf 7453178241490100633620) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 1053936879865249836) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 8633913990591875072044) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 8855464095949909688410) (lf 14698569923) (lf 14698569923)) (node (lf 140753999085758) (lf 7231862349700968775702) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10625612834976808763408) (lf 864793387331960843) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685107373) (lf 864790090944610356) (lf 12685107373) (lf 12685107373)) (node (lf 1004422578034032798) (lf 6272586614173472079880) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 828753601639006240) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 828755800662294560) (lf 90117)) (node (lf 12953329809) (lf 102263641866298) (lf 12953329809) (lf 12953329809)) (node (lf 12685058221) (lf 9150449850652492824628) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683))) (node (node (lf 9740205143287027277830) (lf 3260747) (lf 7674755355251759988778) (lf 9740205143287027277830)) (node (lf 1515687) (lf 125353654517856) (lf 1515687) (lf 1515687)) (node (lf 14161584323) (lf 1026920777310273590) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 7453151215494289850380) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1035930175722176536) (lf 7449600047) (lf 7449600047)) (node (lf 15906463885) (lf 9150566950839874437184) (lf 15906463885) (lf 15906463885)) (node (lf 132507057660081) (lf 7674566191972782178324) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261025489527685128) (lf 1116987273641295883) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 828761849185206420) (lf 8043645201829859950636) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1613973) (lf 9150666044325327929434) (lf 1613973) (lf 1613973)) (node (lf 2105585) (lf 7305658333195195957270) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597573) (lf 3260721) (lf 8781532972581023940640) (lf 1597573)) (node (lf 15235113123) (lf 963875879145439243) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372719) (lf 8412697181293080428596) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3277151) (lf 936856486981271620) (lf 1206988890263601156)) (node (lf 58827831894059) (lf 1080989263955099748) (lf 58827831894059) (lf 58827831894059)) (node (lf 15369543875) (lf 864793389479493690) (lf 15369543875) (lf 15369543875)) (node (lf 1941739) (lf 828747003226963980) (lf 1941739) (lf 1941739))) (node (node (lf 5570224147) (lf 100059182202891) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446929) (lf 981902372551442456) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 1026940568519524424) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7231889370199221420052) (lf 1859763) (lf 1859763))) (node (node (lf 10805797013) (lf 981883680853491723) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841255) (lf 8486466138791496826924) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038151) (lf 9150666050922397696102) (lf 14967038151) (lf 14967038151)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 882806693040783396) (lf 2483134469)) (node (lf 125905692565667) (lf 9060483144) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441187619047604256) (lf 9150620987438333214772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 8781442887394336833544) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1117024657037197323) (lf 1417261) (lf 1417261)) (node (lf 127008023044291) (lf 8855419042361449857082) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143666995246) (lf 7231871351402665394188) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925139) (lf 136348502523928) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 1080990361923141656) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 1117021358502264904) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 7674701299961603538964) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 1116991672695062580) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 6107521051) (lf 5682263782215928414216) (lf 6107521051) (lf 6107521051)) (node (lf 3326221) (lf 6272631660065350516762) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3195205) (lf 936849888703545382) (lf 1105927)) (node (lf 10847144907794593103878) (lf 119853210615815) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695649) (lf 100062001168438) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 7674737322161552801800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3539313) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 98962489376792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385788735498) (lf 105559559307328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 7674737324360576057356) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279848181766) (lf 981879282806915083) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 8634112172065223917654) (lf 5839151171) (lf 5839151171)) (node (lf 17249001711) (lf 6125039690877872898070) (lf 17249001711) (lf 17249001711))) (node (node (lf 14966579355) (lf 1026920777309929483) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276715) (lf 837768491569725492) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 6124994647185017716744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 7453277323980437848090) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 7231916398394055458848) (lf 548871)) (node (lf 2885984291) (lf 1035930177937129530) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244535) (lf 1026919677798449204) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 7305631303900850290696) (lf 6913024067) (lf 6913024067))) (node (node (lf 221195) (lf 3211601) (lf 999900284157935664) (lf 221195)) (node (lf 1450149) (lf 128651921014880) (lf 1450149) (lf 1450149)) (node (lf 15235342531) (lf 1116992771199860790) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245291) (lf 5903633720499123699724) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14026940553) (lf 102263641554955) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 981890277923356696) (lf 16040468655) (lf 16040468655)) (node (lf 15906414733) (lf 1116998268757999680) (lf 15906414733) (lf 15906414733)) (node (lf 141303419117745) (lf 7305649324896429572116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404224882845061103626) (lf 837768495797583924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1117018059967332448) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952513) (lf 7231889371298733047830) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3424565) (lf 828753601907441700) (lf 1204363)) (node (lf 55528357404707) (lf 105559559241739) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015911309487) (lf 9150566944242804670516) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603336999258325028) (lf 7305658325498614562824) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 3440993) (lf 936857586492899398) (lf 11610988677)) (node (lf 102816082665643) (lf 1117018059967332363) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369543813) (lf 981886979388538938) (lf 15369543813) (lf 15369543813)) (node (lf 16175177901) (lf 6272613637970259607564) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 9060286488) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 119853210615832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449862223) (lf 1117012562409111624) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7305703368091958116372) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 98962489376779) (lf 12684845205) (lf 12684845205)) (node (lf 135801968320663) (lf 8412697176895033917484) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 5903588682303826657288) (lf 14430036119) (lf 14430036119)) (node (lf 3383707) (lf 7674701301061115166742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 7674728330355460833316) (lf 4630814725)) (node (lf 15369347237) (lf 128651921014856) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421857) (lf 837769592691966006) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007367) (lf 909828288926007304) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 3162479) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 981879282806915096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442438) (lf 1053944574500405306) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503516619794991923246) (lf 7453250294686092181516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220741) (lf 819749699241558060) (lf 1220741) (lf 1220741)) (node (lf 8855301943827497320592) (lf 7084360466799689891884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 8486484176279750525014) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 8781532965983954173972) (lf 25233924214) (lf 25233924214))) (node (node (lf 2080595991) (lf 837769590141796363) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 9150666019036560490540) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 6272640667264605274138) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3211591) (lf 7305793449980110340134) (lf 581639)) (node (lf 12282290339) (lf 1026940568519524363) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545760) (lf 8043744286519220420662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712081639) (lf 8781587002582412951560) (lf 16712081639) (lf 16712081639))) (node (node (lf 1140957193) (lf 3506547) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 1080962874132037656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504387) (lf 8043744292016778559552) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 7305586274501646270484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 94567328907308) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 8633895976193365557292) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1026940568519573594) (lf 1761491) (lf 1761491)) (node (lf 17248936127) (lf 7305631311597431685142) (lf 17248936127) (lf 17248936127))) (node (node (lf 8191210140627843104918) (lf 1053942375476805643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844221098) (lf 8486340042399976734772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245099727) (lf 7231799291609604079624) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 936849887898239002) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 891813892027105312) (lf 286739)) (node (lf 6644097059) (lf 1080966174210916410) (lf 6644097059) (lf 6644097059)) (node (lf 35738356211743) (lf 1116991671688036404) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3342673) (lf 7453376415266868084784) (lf 1269899)) (node (lf 12416589961) (lf 131948912312331) (lf 12416589961) (lf 12416589961)) (node (lf 1613893) (lf 8634112154473037873206) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 828744804203675660) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 131950455947275) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 1080969471201902616) (lf 12819226791) (lf 12819226791)) (node (lf 129755929673868) (lf 9150611986836148224064) (lf 129755929673868) (lf 129755929673868)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091))) (node (node (lf 10671579283) (lf 864790088797028363) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 1026915279751938092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 1117021358502264928) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 7231916392896497319958) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3359031) (lf 7010528450110397169700) (lf 1597587)) (node (lf 55528357404677) (lf 1053947873035026443) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819325087) (lf 1080962874132398132) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 6494019600652427411464) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 3391845) (lf 999913478834339920) (lf 139275)) (node (lf 102816082649251) (lf 1117019160485757030) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687899719) (lf 1080966172667084858) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7453205258689818394636) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 9060483096) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 1080983764853276696) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 131948912312392) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 855785094202769428) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894349) (lf 1035926877187244043) (lf 12684894349) (lf 12684894349)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 6493884492663606050824) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 7453376400973216923670) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 828755801064947750) (lf 13221568645)) (node (lf 125905692565637) (lf 136348770959432) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691323553) (lf 864791188845625398) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 7231979435594699227144) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 1053936877918584856) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120453641) (lf 8634103149472806371386) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 7305703363693911605260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830433718291) (lf 864785690750451723) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 8412526040109193527340) (lf 3557187603) (lf 3557187603)) (node (lf 12396716465226540187664) (lf 1035945568885276758) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040055) (lf 7674755343157132083220) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 100064618414134) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 8043600170231632674868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 7305577260705321746440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3342663) (lf 7674737338654227218470) (lf 1630343)) (node (lf 127005875298467) (lf 1053962166686400523) (lf 127005875298467) (lf 127005875298467)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 1974501) (lf 6051198665889813790732) (lf 1974501) (lf 1974501))) (node (node (lf 2214731785) (lf 3408249) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1026920777309929496) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 8634040102376557953088) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 8781325800401094754324) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 963870386419851398) (lf 1026915282369413164) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1387137825643986964) (lf 837764095133827116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 1117012562409160794) (lf 14698602707) (lf 14698602707)) (node (lf 16577716415) (lf 6272631657866327261206) (lf 16577716415) (lf 16577716415))) (node (node (lf 35736342700049) (lf 1116992772206690358) (lf 35736342700049) (lf 35736342700049)) (node (lf 855786745484361882) (lf 864790089333997620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 8191029983444245594120) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 828752502127362080) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1071957877122252832) (lf 1106053)) (node (lf 11476983971) (lf 1116994971498381370) (lf 11476983971) (lf 11476983971)) (node (lf 11732412989545260630046) (lf 8486466143189543338036) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 999903583229689918) (lf 9887652990688889487364)) (node (lf 828759099600830600) (lf 136348770959456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11953940559313576148996) (lf 9150639002936354357302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062978719843958954) (lf 6051225687487578062860) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3422724115) (lf 98965106622488) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 125351037042712) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8855491103254022799424) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 14698111123) (lf 98965375221812) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091751) (lf 1116987273641525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 8855491123045232099428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 828759099465662500) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1116998268757737483) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 8855464075059188760628) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3539301) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 1080992560946429963) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8412679170193105797178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897103) (lf 7453223273088327909388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29138736029715) (lf 126452897726488) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 136347495694360) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 1080989262411497544) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 936849887495585812) (lf 16712130743) (lf 16712130743))) (node (node (lf 103364831690892) (lf 1053941278180196404) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416639157) (lf 1116987273641721900) (lf 12416639157) (lf 12416639157)) (node (lf 2031830) (lf 7453115184498247565320) (lf 2031830) (lf 2031830)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 855785095410728998) (lf 11074183301)) (node (lf 30239724199971) (lf 1035945568885194763) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557171361) (lf 8486367065097252634678) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526567) (lf 7674728314962298044424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 864790088797028376) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 936849886958714892) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832446984211) (lf 94567328710700) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 8486529212276024311894) (lf 16174948497) (lf 16174948497)) (node (lf 2105581) (lf 6272586621870053474326) (lf 2105581) (lf 2105581))) (node (node (lf 12819112095) (lf 100064618610742) (lf 12819112095) (lf 12819112095)) (node (lf 11584834533905444192282) (lf 8633895980591412068404) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794715) (lf 8781316786604770230280) (lf 794715) (lf 794715)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9739988966106397196292) (lf 3490121) (lf 882806693443436586) (lf 9739988966106397196292)) (node (lf 1368229) (lf 1117012563684425818) (lf 1368229) (lf 1368229)) (node (lf 5570617411) (lf 8486484158687564480566) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 828743704692031500) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 3506553) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 963872580610506776) (lf 4228243499) (lf 4228243499)) (node (lf 15906513099) (lf 8412697187890150195264) (lf 15906513099) (lf 15906513099)) (node (lf 141303419363505) (lf 6272613642368306118676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619768329) (lf 1053936877918584843) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447573) (lf 8855274919476792344620) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 140753998954686) (lf 7305649325995941199894) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10625756950164884619280) (lf 102263641669690) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548475) (lf 8412580087702768582708) (lf 1548475) (lf 1548475)) (node (lf 6510338081) (lf 828747002958528520) (lf 6510338081) (lf 6510338081)) (node (lf 3178789) (lf 7231871362397781671968) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 7305676353091263610912) (lf 155653)) (node (lf 105563922088080) (lf 102263910301754) (lf 105563922088080) (lf 105563922088080)) (node (lf 1548469) (lf 963869282075738164) (lf 1548469) (lf 1548469)) (node (lf 6913040483) (lf 6272613635771236352008) (lf 6913040483) (lf 6913040483))) (node (node (lf 79174032212100) (lf 3293515) (lf 882806693846089776) (lf 79174032212100)) (node (lf 1368201) (lf 126452897726560) (lf 1368201) (lf 1368201)) (node (lf 15235326147) (lf 1035927976699232310) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 7674512144379207122956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1053944574500093976) (lf 11879702699) (lf 11879702699)) (node (lf 15906513093) (lf 1026926274868412480) (lf 15906513093) (lf 15906513093)) (node (lf 17248952529) (lf 8191075026037589147668) (lf 17248952529) (lf 17248952529))) (node (node (lf 1261025489527668744) (lf 1116987274916986924) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846776247694688404) (lf 864785692898099244) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14094467220) (lf 1035953265466703968) (lf 14094467220) (lf 14094467220)) (node (lf 2105537) (lf 7674593214670058078230) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1204359) (lf 3309873) (lf 7674737335355692335136) (lf 1204359)) (node (lf 8338730055520019054755) (lf 963875882702389312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575607) (lf 8486484157588052852788) (lf 12953575607) (lf 12953575607)) (node (lf 195719848542276) (lf 6494001586253917896712) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 11611021453) (lf 3318163) (lf 999906881764573252) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 1080989262411497483) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1876165) (lf 8412580091001303466042) (lf 1876165) (lf 1876165)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 102263641554968) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1026938369496236056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1035947767908483144) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691))) (node (node (lf 10805797005) (lf 981883684142137396) (lf 10805797005) (lf 10805797005)) (node (lf 105015642841239) (lf 8855401020266358947884) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716439) (lf 9150666053121420951658) (lf 16577716439) (lf 16577716439)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 891813892295540772) (lf 4630618117)) (node (lf 125906229436579) (lf 125353386082376) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926222913568) (lf 8855491096656953032756) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 855785093397463048) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 810742494416699416) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583311200390) (lf 9150566947541339553850) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110620845065368920025317422) (lf 7305658327697637818380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220755) (lf 136348770959384) (lf 1220755) (lf 1220755)) (node (lf 16174817457) (lf 1117021358502264856) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 1117024657037197384) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7305793440084505690132) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 1116991671687872523) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 8634112148975479734316) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 5903624711100845686792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6493992588950267789338) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3227973) (lf 999900283486847014) (lf 73735)) (node (lf 10847144912192639614982) (lf 119856096346202) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197630113) (lf 1026920777310076982) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 8781541966586139164680) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 1026919677798285336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198019) (lf 1026926274868215872) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 6272568606372032331796) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 981879286095626284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 819749696624312364) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 8855473100950141190230) (lf 5839151123) (lf 5839151123)) (node (lf 17249001695) (lf 6493974572352735019030) (lf 17249001695) (lf 17249001695))) (node (node (lf 12819095703) (lf 1035927978913873974) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 8043618184630142189620) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 6272568599774962565128) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424537) (lf 882806692369694746) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 7305703374689027883040) (lf 155659)) (node (lf 6644080675) (lf 1035930175722176523) (lf 6644080675) (lf 6644080675)) (node (lf 35738356244527) (lf 1035926877187407924) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181459523) (lf 7453205256490795139080) (lf 7181459523) (lf 7181459523))) (node (node (lf 352267) (lf 3244369) (lf 7305766433879904206896) (lf 352267)) (node (lf 12416491657) (lf 128649974775819) (lf 12416491657) (lf 12416491657)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 6051207673089068548108) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 9060286475) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 105559559241752) (lf 11745452199) (lf 11745452199)) (node (lf 129756332376260) (lf 8486529200181396406336) (lf 129756332376260) (lf 129756332376260)) (node (lf 9445818464107209818288) (lf 7674584206371291693076) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404368998033136959498) (lf 837768490630152203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638307581975) (lf 963864884029227052) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1053968763756265568) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 7305676347593705472022) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3473717) (lf 7231871364596804927524) (lf 1335435)) (node (lf 55528894275619) (lf 1026926274868150283) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309471) (lf 1026919677798645812) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848296484) (lf 7453232278088559411208) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155205) (lf 3490145) (lf 999907981276201030) (lf 1155205)) (node (lf 102815948431523) (lf 1117018061242564708) (lf 102815948431523) (lf 102815948431523)) (node (lf 1630279) (lf 102261024423994) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 828750301761896460) (lf 1941733) (lf 1941733))) (node (node (lf 10403111059) (lf 9328721944) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1026940568519524376) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 125351037239368) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7453277320681902964756) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845197) (lf 98965375418420) (lf 12684845197) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 8486484153190006341676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 6051162634893771505672) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3277119) (lf 7453376408669798318116) (lf 9463472261)) (node (lf 12148056197) (lf 131950455947336) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389105) (lf 8412553067204515938358) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 936849886690279432) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187975) (lf 3244399) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 94564442800152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486466157489704943750) (lf 1080966172667281466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090855) (lf 8191120057635816423436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1482901) (lf 819749693805658123) (lf 1482901) (lf 1482901)) (node (lf 1466419) (lf 810742495758942252) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 8855419057754612645974) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 7453376399873705295892) (lf 25233924214) (lf 25233924214))) (node (node (lf 4228112411) (lf 837769595577647158) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120780468) (lf 6863008549512073887796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245001371) (lf 828743704423596040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3227975) (lf 7674728331454972461094) (lf 1122439)) (node (lf 12282355879) (lf 1026940571136852058) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595480224) (lf 963870382258569270) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974503) (lf 5534689831825006821388) (lf 1974503) (lf 1974503))) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 1116991671687872536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246211) (lf 963875879816708160) (lf 15772246211) (lf 15772246211)) (node (lf 202317723713616) (lf 7453160227091591118868) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 819742003734659206) (lf 1026915279751708679) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794259) (lf 1035947767908532314) (lf 1794259) (lf 1794259)) (node (lf 17248805055) (lf 7674566193072293806102) (lf 17248805055) (lf 17248805055))) (node (node (lf 1318945) (lf 1053942377691824182) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 8633913994989921583156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070935) (lf 7305586267904576503816) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 999900282681540634) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 909828290536620064) (lf 548883)) (node (lf 11476967587) (lf 1080966172666970123) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 8043744285419708792884) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3359063) (lf 7674737344151785357360) (lf 1400971)) (node (lf 1515697) (lf 136347495694343) (lf 1515697) (lf 1515697)) (node (lf 55530236715075) (lf 8855473083357955145782) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071986469458690250) (lf 7305586270103599759372) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1204243) (lf 136348502523915) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 117653516124184) (lf 16040452263) (lf 16040452263)) (node (lf 129756332327052) (lf 8634112159970596012096) (lf 129756332327052) (lf 129756332327052)) (node (lf 811059) (lf 7231871355800711905300) (lf 811059) (lf 811059))) (node (node (lf 12550660251) (lf 864790093830291508) (lf 12550660251) (lf 12550660251)) (node (lf 11437512780695877238806) (lf 1035922479140896812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 1117024657037197408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 7305703369191469744150) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3408183) (lf 7305676355290286866468) (lf 1597603)) (node (lf 55528894275589) (lf 1080969471201902603) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819292335) (lf 1116991671688233012) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 828755799051681800) (lf 15906676933) (lf 15906676933))) (node (node (lf 253969) (lf 3424613) (lf 7305793463174249873470) (lf 253969)) (node (lf 129205167055019) (lf 1117019159478976523) (lf 129205167055019) (lf 129205167055019)) (node (lf 56630687883331) (lf 1116994970222919738) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 6272631652368769122316) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 6442647563) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1117012562409111576) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 136347495694408) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 882806691967041556) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684796045) (lf 1035926879670681652) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 1026915279752134700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 828739306377019400) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 828759099599880230) (lf 10000375941)) (node (lf 125906229436549) (lf 117656804655190) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 8043645207327418089526) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 7305766411889671651336) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302667) (lf 3342703) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 1116987273641295896) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 8855464078357723643962) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 882806691430170636) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650343447) (lf 94562832187399) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 8486313016404165951532) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078771728) (lf 1053959967663194198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105593) (lf 8781559987581718446100) (lf 2105593) (lf 2105593))) (node (node (lf 6375858207) (lf 963870384875814966) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 819754094670823476) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 7453151213295266594824) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3408201) (lf 8781541983078813581350) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1080983766665396314) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 6124985642184786214924) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 3424633) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 1053942375476805656) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 8855401031261475225664) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248952559) (lf 828747003763834900) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 1035922481355735084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 8412553061706957799468) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 8486529214475047567450) (lf 14430134467) (lf 14430134467)) (node (lf 16040845503) (lf 6493992586751244533782) (lf 16040845503) (lf 16040845503))) (node (node (lf 53330676293657) (lf 1116992771199516683) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559227) (lf 7896071253637961613364) (lf 12953559227) (lf 12953559227)) (node (lf 14967038159) (lf 8781325793804024987656) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 7231862355198526914592) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 7305793446681575456800) (lf 1138821)) (node (lf 12013854883) (lf 105562176553024) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405495) (lf 8634040095779488186420) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442819) (lf 7305649318299359805448) (lf 15772442819) (lf 15772442819))) (node (node (lf 1206973497100812292) (lf 3178845) (lf 1071961177267748926) (lf 1206973497100812292)) (node (lf 1400875) (lf 1035953265466703883) (lf 1400875) (lf 1400875)) (node (lf 1459221259681832964) (lf 864793387868880954) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1071985919098699946) (lf 6125012663782550487052) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570207763) (lf 98959536357387) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 128649974579224) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8781397857995132813332) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 963869285364187188) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091735) (lf 8043744281021662281772) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038163) (lf 9150639028225121796196) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 11611185315) (lf 117653516124167) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 9150611980239078457396) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 7305703361494888349704) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 1117021359509012586) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217821735768226848774) (lf 8486466146488078221370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897071) (lf 8781388846397831544844) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029701) (lf 128651921014808) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751766673) (lf 1035953265466703896) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1117018059967332424) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 999900282278887444) (lf 2023655) (lf 2023655))) (node (node (lf 103364428988556) (lf 1080962875676033076) (lf 103364428988556) (lf 103364428988556)) (node (lf 136901614297269) (lf 8486529189186280128556) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7231844337501482516506) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 882806693175001126) (lf 13221666949)) (node (lf 56628540137507) (lf 1035945571368353878) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557105825) (lf 8633941017687197483062) (lf 106115557105825) (lf 106115557105825)) (node (lf 127008828350631) (lf 8191237149027105013768) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 98960878764056) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175256455500754599946) (lf 9150639005135377612858) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943847) (lf 999900281742016524) (lf 16040943847) (lf 16040943847))) (node (node (lf 84022336846697872777953286) (lf 963864884028997643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 6863008545114027376684) (lf 12148170899) (lf 12148170899)) (node (lf 131955422773392) (lf 8634103164865969160278) (lf 131955422773392) (lf 131955422773392)) (node (lf 2105533) (lf 7305604289999667413014) (lf 2105533) (lf 2105533))) (node (node (lf 14966595743) (lf 100062001020939) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559979) (lf 8855256909476329340980) (lf 105016045559979) (lf 105016045559979)) (node (lf 23354671194) (lf 5682272789415183171592) (lf 23354671194) (lf 23354671194)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 936849888971980842) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 125351037239303) (lf 12416589991) (lf 12416589991)) (node (lf 6644359235) (lf 8634058111277509328950) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 7010429357724455305228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 981886979388424216) (lf 7449468971) (lf 7449468971)) (node (lf 14027415693) (lf 8486484164185122619456) (lf 14027415693) (lf 14027415693)) (node (lf 132507191877809) (lf 828750302298767380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619751945) (lf 1053936880133685292) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150422824656682041388) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728709) (lf 9150621008329054142554) (lf 1728709) (lf 1728709)) (node (lf 140753462083774) (lf 7674584207470803320854) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10625756967207516225552) (lf 963872580610506763) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953559221) (lf 8486367063997741006900) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 7305604282303086018568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7305658338692754096160) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7453250305681208459296) (lf 286725)) (node (lf 1335331) (lf 1026922978682372154) (lf 1335331) (lf 1335331)) (node (lf 1548461) (lf 981883680853655604) (lf 1548461) (lf 1548461)) (node (lf 7181475939) (lf 6493974564656153624584) (lf 7181475939) (lf 7181475939))) (node (node (lf 1138699) (lf 3342667) (lf 891813893100847152) (lf 1138699)) (node (lf 12416589989) (lf 126450683084811) (lf 12416589989) (lf 12416589989)) (node (lf 13624729795) (lf 1053942375477149750) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164155175485482) (lf 8191020978444014092300) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715081) (lf 9059893259) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1080966172666970136) (lf 11879702695) (lf 11879702695)) (node (lf 14027366541) (lf 1035933474257371200) (lf 14027366541) (lf 14027366541)) (node (lf 17248952497) (lf 8781370836397368541204) (lf 17248952497) (lf 17248952497))) (node (node (lf 1269787) (lf 819754097288069172) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 8412580083304722071596) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 1053967664244621408) (lf 1761367) (lf 1761367)) (node (lf 17249018097) (lf 6494019608349008805910) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3375413) (lf 8191246169420499304480) (lf 1335431)) (node (lf 1351717) (lf 981890281211904064) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8634058110177997701172) (lf 12953575599) (lf 12953575599)) (node (lf 195719848542244) (lf 828753600028393480) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187981) (lf 3342687) (lf 1071964475802632260) (lf 1187981)) (node (lf 90068884478223274941366282) (lf 1080989264223535204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613957) (lf 8633941019886220738618) (lf 1613957) (lf 1613957)) (node (lf 16175177957) (lf 7453178237092054122508) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 102263909990424) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1035945568885194776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 1053962166686400584) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 828759098391920660) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12684894363) (lf 98962489376775) (lf 12684894363) (lf 12684894363)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 5460866824533992112136) (lf 14967038103) (lf 14967038103)) (node (lf 3514795) (lf 7231979443291280621590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3162431) (lf 936849888569327652) (lf 2483200005)) (node (lf 12148121765) (lf 125353654517832) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421881) (lf 9150639001836842729524) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400238163494748198) (lf 882806691161735176) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 837764092583575576) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 1026922976333529146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143666798638) (lf 828755799320117260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147925139) (lf 810742499986800684) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 6715425585324827770924) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 981902372954128470) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 7453367392674450538516) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 1116991672963498036) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 9150620983040286703660) (lf 136902151184565) (lf 136902151184565)) (node (lf 12765570287405265141786) (lf 6051198663690790535176) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 7305649328194964455450) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3342661) (lf 1071957877524906022) (lf 188423)) (node (lf 10847144912193109417990) (lf 1026940568519524359) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7121298999747529801888) (lf 1080963973643829302) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 7674755336560062316552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 3391859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 1035926877187244056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698537163) (lf 1053947873035092032) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 828744804740546580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615985488019) (lf 94567060471852) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 8412535047308448284716) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 9150621006130030886998) (lf 6107586627) (lf 6107586627)) (node (lf 17249001663) (lf 828750302432985110) (lf 17249001663) (lf 17249001663))) (node (node (lf 14966579351) (lf 1035927976698888203) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 837768493180338228) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 6493929528659879837704) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490073) (lf 891813891624452122) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 855785095008075808) (lf 286731)) (node (lf 2886000675) (lf 1053944576446644282) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244511) (lf 1053941275965325364) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 7674566185375712411656) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3260753) (lf 7305793455477668479024) (lf 614411)) (node (lf 1515685) (lf 128652189450336) (lf 1515685) (lf 1515685)) (node (lf 15235375299) (lf 8634103147273783115830) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 6124994649384040972300) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 9060483083) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 1026926274868150296) (lf 12819226795) (lf 12819226795)) (node (lf 114362766885004) (lf 8634103152771341254720) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 6272640663966070390804) (lf 974947) (lf 974947))) (node (node (lf 10404369013426501148682) (lf 837768496066019380) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 65424633159703) (lf 981879282807144492) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1117019159478976608) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7453250300183650320406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3506485) (lf 7305658340891777351716) (lf 1597579)) (node (lf 29140078338053) (lf 1026926277485690944) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325111) (lf 1035926877187604532) (lf 12819325111) (lf 12819325111)) (node (lf 15369789637) (lf 7674593206973476683784) (lf 15369789637) (lf 15369789637))) (node (node (lf 11610988677) (lf 3514795) (lf 1071965575314260038) (lf 11610988677)) (node (lf 129204227498147) (lf 1053968763756265483) (lf 129204227498147) (lf 129204227498147)) (node (lf 56629748359235) (lf 1026922976333332538) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 7231844329804901122060) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 117656804573208) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1035947767908483096) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 126450683084872) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7674638249566820237332) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747853) (lf 1026919677798285323) (lf 10805747853) (lf 10805747853)) (node (lf 9076653869361651925158) (lf 8634058105779951190060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 6124949611188743929864) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3309887) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 15369412773) (lf 131950724382792) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389089) (lf 8633913996089433210934) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577847527) (lf 999900281473581064) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302673) (lf 3260783) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 1026915279751708696) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453701) (lf 1116994970223116346) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 828759097855049740) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 837764097751072812) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 9150566962934502342742) (lf 62128917192721) (lf 62128917192721)) (node (lf 25233924214) (lf 7674737328758622568468) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596059) (lf 864791193073483830) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 7084369478396991160372) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 7010429355525432049672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7231871359099246788634) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3260743) (lf 8781532975879558823974) (lf 1237127)) (node (lf 15503581351) (lf 1035947767908483083) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 8486466144289054965814) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2040039) (lf 5682263784414951669772) (lf 2040039) (lf 2040039))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 837769590141796376) (lf 1433647) (lf 1433647)) (node (lf 15772377291) (lf 8412679173491640680512) (lf 15772377291) (lf 15772377291)) (node (lf 202317723713584) (lf 7674521155976508391444) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 963857191810515078) (lf 1026915282100977708) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 169328347856932) (lf 837764093523214380) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728707) (lf 1053962166686449754) (lf 1728707) (lf 1728707)) (node (lf 16577847519) (lf 8191075027137100775446) (lf 16577847519) (lf 16577847519))) (node (node (lf 35736342749209) (lf 1080963975187660854) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844155546) (lf 8855274923874838855732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245099679) (lf 7453160220494521352200) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 936849888300892192) (lf 548899)) (node (lf 12013838499) (lf 1116994971229945914) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893935505438) (lf 963869282746941492) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 6493992579054663139336) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3424599) (lf 8781587024572645507120) (lf 1663115)) (node (lf 1450121) (lf 136348502524000) (lf 1450121) (lf 1450121)) (node (lf 55530236715013) (lf 9150620988537844842550) (lf 55530236715013) (lf 55530236715013)) (node (lf 1071986469458690218) (lf 7674521151578461880332) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1543675923) (lf 94567060045848) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 119852807815192) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 8855473088855513284672) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7305658332095684329492) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 98965106786356) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091763) (lf 1053936877918814252) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 8855473108646722584676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 7674638250666331865110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7453250307880231714852) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 1116998268757737479) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 8486529193584326639668) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 7305676339897124077576) (lf 15369543845) (lf 15369543845))) (node (node (lf 385041) (lf 3457381) (lf 7674737355146901635140) (lf 385041)) (node (lf 129205167022243) (lf 1117019160754192486) (lf 129205167022243) (lf 129205167022243)) (node (lf 98530627489893313900199942) (lf 8043744288718243676218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 828752500785184780) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 125353386082328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 125351037239320) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 1035953265466703944) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 891813891221798932) (lf 2040055) (lf 2040055))) (node (node (lf 87971266199692) (lf 1053941277911760948) (lf 87971266199692) (lf 87971266199692)) (node (lf 9076653868811560468630) (lf 1035922479141093420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 7010393326728413020168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 7231916401692590342182) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 117654187327499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 864791190456238134) (lf 141300197744801) (lf 141300197744801)) (node (lf 15503777959) (lf 7674701293364533772296) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 3375473) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 819754091852234776) (lf 97318390292621) (lf 97318390292621)) (node (lf 1477224663142154308) (lf 9150611983537613340730) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507192058031) (lf 891813890684928012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 94567060275244) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 8633886968994110799916) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 1080981565830070358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249018041) (lf 8191291198819703324692) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805829787) (lf 981884783385329718) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814563866) (lf 8412535051706494795828) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 7674512142180183867400) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277077) (lf 7010528444612839030810) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 7010555475006696325162) (lf 40133852209157)) (node (lf 11879637157) (lf 1117012563415990362) (lf 11879637157) (lf 11879637157)) (node (lf 5033730115) (lf 981884780768084022) (lf 5033730115) (lf 5033730115)) (node (lf 2040049) (lf 6272559594774731063308) (lf 2040049) (lf 2040049))) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 864793387331960856) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 9150548936441364922432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194321) (lf 7305604288900155785236) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768341) (lf 1035922479140667403) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 8486340038001930223660) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 8634103167064992415834) (lf 14430134419) (lf 14430134419)) (node (lf 140753999085790) (lf 828752501456273430) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 53330676293649) (lf 864793392096739386) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685107381) (lf 8043645206227906461748) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 6125012661583527231496) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 7305649331493499338784) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7674728328156437577760) (lf 1204357)) (node (lf 15235080355) (lf 105557948629003) (lf 15235080355) (lf 15235080355)) (node (lf 106115691405471) (lf 8855401024664405458996) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442787) (lf 7453223270889304653832) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887652990688889487364) (lf 3342685) (lf 891820490707484740) (lf 9887652990688889487364)) (node (lf 58826892337187) (lf 1053967666190827620) (lf 58826892337187) (lf 58826892337187)) (node (lf 1614019) (lf 7896071256936496496698) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 98965375057944) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 131948912115736) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 1026938369496236104) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 6494019607249497178132) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 963869282075574283) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 963864884700430380) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 9150666049822886068324) (lf 14430134471) (lf 14430134471)) (node (lf 3326211) (lf 909828289865531414) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 12148056227) (lf 117656804573256) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 8634112153373526245428) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3457383) (lf 647179) (lf 647179)) (node (lf 8633913990596238000266) (lf 1117021359777448042) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217821735768159698950) (lf 981886979791339578) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 6272640659568023879692) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182836929063844724740) (lf 128649974185995) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132504104607917) (lf 1053967664244621336) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 1080990361923141704) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 1071957876316946452) (lf 2023639) (lf 2023639))) (node (node (lf 103364831641740) (lf 1080962874132037643) (lf 103364831641740) (lf 103364831641740)) (node (lf 12953526455) (lf 8634103141776224976940) (lf 12953526455) (lf 12953526455)) (node (lf 6107586635) (lf 8781280757807751200776) (lf 6107586635) (lf 6107586635)) (node (lf 3260685) (lf 7305631313796454940698) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 891813892429758502) (lf 13221798021)) (node (lf 56628540203047) (lf 1053959967663112203) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115288670369) (lf 8855301946572114755638) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 8781532959386884407304) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 963869282075574296) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 9150666026733141884986) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 7305766414088694906892) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517438318590189256710) (lf 963864887586111532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 7084369473998944649260) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8855464093750886432854) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7674539171474529533974) (lf 1941693) (lf 1941693))) (node (node (lf 10671579287) (lf 100064887046198) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 9150404814656219037748) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 5903633718300100444168) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7231916395095520575514) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 999900283755282474) (lf 9740205138888510980100)) (node (lf 1450151) (lf 125353386082400) (lf 1450151) (lf 1450151)) (node (lf 13356277955) (lf 8855419040162426601526) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 7231790286609372577804) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 102261024309272) (lf 4228243495) (lf 4228243495)) (node (lf 15906463941) (lf 8634058116775067467840) (lf 15906463941) (lf 15906463941)) (node (lf 16175177937) (lf 7305631310497920057364) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261025489527685140) (lf 1080958476085461003) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846777897163571364) (lf 864785691287486508) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728661) (lf 8855491117547673960538) (lf 1728661) (lf 1728661)) (node (lf 135255903944894) (lf 828753600967917590) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 87046201075363972919787536) (lf 981886979388424203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559213) (lf 8633941016587685855284) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 7674539163777948139528) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 7674593220167616217120) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p41292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a199c33301cd1f5e46887d6a47b134c91147d98fb223fc3e88140a47702348df523990d21eb291bc065011e1e8490b48e391c6218442f8444a46b1fac435518f80e2195c26547c788f203248c787c6a467024404b8510a41b11e4906518da31a0322918c2f922c948be088922aa45b21ac43fc90110fd48ae04a830501cd1f1603280c90f8a23fc3d6807f000e45a21a0c34101cd463e480887f09b921b6064918f02bd1f2606487c50f9223fc47787ad10da01f400484b6a44303243e287c911fe23bc3d6886d244212da27bc09709ed48a64448550a44f01c418380e6a44b13542a8521d839a022c90e52238dd6154a910c00900fd487e1c69178a43b047c1c691bea42b485427b521b8072027a90bc51900ca11e490b521980ca485e26984b8a42b00a4073516fa2de03223e7c7cf0191484e4778794a42303243e288ff0f5a01fa907c06502f6057a906c67d09c547a62fe91e8a4171ec444652098f8a03228afd15f0655481e2698550a2d345a413151f5a3ea0322902c14d0b09239e48188e70e31480e04d91d9a3b2202a8fec06523f948063d88820a3ff03cc041c065010547f601e807aa3f705ec07982f322f147e603288dca3ef10f4195519b8bfa155a8bcc0652336229440582610026001c8bc519b80ca1ed43f0919aa31b463413351f58f962136468884c8f33006406487990f21204e4528812a3e703942ae51f180de079c2d3816e90cb23bc43251ef842a0ba2439c85310e546268c480c8a3db1f1c06451eb87a245fe064917f031543a606490e90aa147a6064855721d343a43e251e7a3ae11128f2d1c303f1478e03280eb013601f48f0c7b10f790a9604682a4a3bf049c0df483f920620fa8eec89310a61f0a8edc81323b322943e051d791ea21623cec79d11251e6e452879a9137240c44d48f591ee23d23e6c7cd019147561a88370907b10fc3d5c7ab1079474e13b83aea3a3454c1b751cf86a20dba8e6c35107aa20f448288f10e99472e29980e6a39301bc0f2839d02d9471e06487991021203e47f880ea38b083c31f8268900f23bc40351c38fee1ec647787b0a35b01a48d651c182f607e28dfc0670192463c0b251bd903a0caa8ddc905107946e60878204a36f120428a51b581120b2c04f51b386de46c68a9874ca35f013c87751ad807601ea3ddc9010f7545868b08326a2e31c648b888b0a3572404408518da31a201a8cfc069233d46a60e191a7819202748c4c7c511fe1ee2401c04d009e06f23d0c8730f3b03243d087ce8f1f200c405878f0f3a1eb44389188a34b1f240645189a31201fa8d1c8ef10d9468640588a510e1467e1078262a33b11e42c784bea33701ec002815ca333026c19291978f764656480881ea327025c8c8c52d01cd462e8c580c88fbb23bc3ee518f8fba463647787c8a3171f2c881815c904b1e744125189801212e28c3c8ff0fb14616033803d01e605ec46ec07b019223743d647ef91a21fba8bad1751005460e0e5815ca30323fc40147eb92021faa434c8ff10d145fe3f5879992021f1a3c9c18d0fd61fbc3c987990f8e220c064800b09b945f63f981faa2df45bc3e6517b824a05b23efc7df11a220228bcc15d00f645de3ec917591fe1eb28b9c9010fa545c648288e4a2cf02548b350f7812e43da8b7c26122db1e74405516ba22216da461c903118545a640580c90f3a1f328b3c30f0579068604981a0a2cb083c13041a1825a06828b1c32522c303248afc81d11bb23fc3e247a58f4a23728aec5410a19450604981a090771e0c36a87788f531ea441d421fa28220f210ec21d043e1c9a894c4012251456e0538514a2b31cac3a55135a26a20f28abc35122ab1d3c1b8915391e620a648188288f4723d43d18859087d454618d843ea29f10143b0514d8e6212cc2ca514b86ae0e028a4c13906e1451e87d80368f571eac42a514583ea11028a1c85510672414419482b905611043d18858a2832414413513f869e0dc289ec159072544ee2ed8baa91d323a438c51398ab61c3289bc7370ef11f9e09987268f4f1e9c3f35135920a23c244ac905112944ce1f683ef06ca0aea898d12d0e4d44be47b882a866b0d2419a80e6a25b00c40198620a257088c18882baa253080c05381baa24f1cd40ac8596a24b0c3c15c4323864607cc2225123861a0aea890c6ad094a143288fc6a309de143288ec8f511ee22aa88dc217042a0fc288cc3ed07e2025410a830f05750b6610a82d90571444e29d9112a22f10841f651158b6616bc09b51138b4643c2888c0970a6a121c27b510f900623fc40e510d87f20fc2423c8ff108d442e3c2910987fe1d82883c073098e1d0c262510590de440e46887dea203131c87fc64b0caa1c9a87ec0d901be00da87dc21704321c9a87cc0730a6a131287bc53709ed0216036810f010943d629f80e6a1e714c4878c1dd0bf143be08390ed80da0212450c8ff114143ae298855ca1d323fc44450e78e6e1cf433c50e58a5e438e039847f098d4386297855ca1bf01b40858084a1bb14bc26250db8d6243662038760a1af10043b050d58d16434e18882bca1a3086c15c50cf8e9a189c866c8f31167240c45950cb8d621d82864c72d0e9d431e397874ea18b15bc2b88036a1871d3c388836ea1830c8437950bf86aa102c1e950bd84360c3413a50bb86420b3285cc4b309ad) (q (ReplayFast.packedGroup 6 0x1f6c988c7bb01354c3e3d6807e8f371e6c131516f811601a417f81cd22dd4c3605881baa4c7187c931530b8cb2197c39353098ada175a983c6210e4d4c160708204a6070c241a553018916122439352ff90e612da97ec08d05f647aa1bfc40506fd471e04682fb07a2471a97dc45f04091176232845d0ec14be6058834a88ab14bc2634449889211543b052f78db21dda97ac5e103f54bce0868204a5e316ac0b852ef841247f48bad17504c14bb61ab837ea5d7496c16652e98a761332973c51d115d4b9603781e501cd116622c8760a5c700e426a920d00f94b860f3816c8e331c643d483928df70c2c1a586a90df61d8296fc6a30d354b762268438a2fb461c8be52db8d3e4b663678698a48f1f848b692308e1701bc92347038e161c0c3b052d781d600e403d52d58b7a0642969c7850ef14b46384855ca59f07a421c52cd8d524b2e3c18760a5930f440e6818aa58f0c240f49242a58b1aa43b050f583d243d2961c6170d354b0623a84b6a57f1b44073526b83ca01bc93552bd82de00cc26252bb88ea1e421d4c3a9074a1c9a87ac31721e94ae629d85b309954ade308869aa56b470c0fd52b38b4614ec262404d81fe01348765237859248da958d20d00f54abe1a883d2a55b0e2421c52ab86de20a442b843e8f2f057c8818796a5534a9c080855ca54f1c1437f876088a311443b052a58b461312951c58f02c94a86457917ca53f1db43b0529d83f648943fb529b914a1b1a940d28108714a660f292978b4e05ca94ac1410fae1e5a949c69b0c22187c12b529188fe1332947c3cf08714a362ed818ca5170f3c0c55289a1f6095a943c7b100fd4a1629e90e2a50722744135281862e1dda93fc475097149f6072843885cf1cfc3bb42e385ce1d7c171527b8d461d8293cc6ad21ad49de91887df230549d60ed9273889e081244fc899113d49c61e7843b0871492e01d92458fa601ea91ec6a505d148de021820b0136476c15352258faa050290ec5830a1d12168bb807a890712142418726a437073c457521980f645dc8c1520f85e64666077804305964662906c7af24131eec04e51fb8b56132a8fbc747075d478e2d584c4876b201c13043ad875a1c7c1da51cda34212e23c9c08f0f2546660449198a2cb02248b2409f8112027a8b4c06922d14636034918ca38b1cbc8e6510180e644028cec0fd2479466e29092368f1f01ac3c75185838a4612482c0f72449240e28e919a92030bd48fb48ff811e483247bc2ff243923be03591c491db148c8ce48eb8112478a474c1c524952396039924491bf071490748d5838a47ea469c51b2431232e044921a80ff019403f407b80ca01ea040c065010101f6032807c8317022c0c5426180d20982051c08901450a9e04682a6831b022c0c641918116064225dc06b097512e603584b88137022404d44df811e137a25bc06b096d12fe03584be897b01ac25e418f8116063a132c06904c909a6034826884cf01a4133416580ce05920afc06702bd0586033816082c7019c0b1415d80ce057226ec08f09b9138604784e0813b022404e40a181120282154c08d0551138e04784e2918f23dc474489791ee225a43bc8f710ed20de47b88368fcb23dc3f248b591ee22d240ac90310291e5647787948fff23bc3ff47d591de1f52457c8ff24111e3647f878c90fb23fc465486191fe21f242fc86110bd2116430884490632184418481b90c2206a456c8af11592266457889890f722bc43d48c191be231a45fc8df117d21e646f8878916f237c45b489d920a227245ec9051181214e48288bc8f3f214c3cf48d190a62352453c853114d224e429889290cf214c43348a5914a234a451c8d111451fe646887f88f2324043c848639202218a3fec9010ff91c664768718913f23ac38c489d91ca1c622eec89d0bb91e7e44f85dc80331e7c00c47978f2e00623cac79500311e463c880188f1b1e3400c51e581e601948f2523180d248c28c1c11f00ce460a932c1c324c9463e297918ea25702548955123812a448a892c09522490b6604a82d8a1bb01cc86e50e182164382937c10f21d509d603882748583025416042b9812a0ae215dc09505750af604a82bca1a3025486842bf812a0afa86ac09521a9131e03984c682db01bc0b6417380de05ca0bac06f02e905c6037817082df01bc0b744c980e61322265c0730995131603984c4a1f3121c87c526d80a643ba85ec071217949ae18b91caa35b03e408c817d007646b2934c6ad0ec147968f2807aa4cf07648bdc06f22f5499604581190315498e30e8036a4c300ec92fc0f5235b46b43e9c7af12021f4c0a0525d85a2496e416881991be206292cc0f52359495e23187610d5a0f1412b525580de07640b652538d620b928cac2f501f210f41924811a32a2042928c3ff219547d6358850c8bcb17948fa841a882f10f420b524f8dee1572266c073099949361fc83eea4071b3c427c7830ef911be452884e88cf11bc3ae8466910f214c44347e991fe1fa28b2c2f301de459416392029017022407782cb0086026a3cdc0190f36202a925c11702ee0572924c09303c6490a923c1d901cd471e8e382a8a1a70254869515f80a6437a064c0c90dd6457a131c06904c51f2e3e580c8a35303b48d45245822214bc07352438222490629880e6a427006490987bc813f462404f523f8662) (ReplayFast.packedGroup 6 0x47524c7c98f286a4c244b285db12d53a8631389ed916e20b24e6c091012606f24c7c3cb1f8a27b44e683c5131e0d3c04880930802431c479882928820dc24f6c3cb1f8a50a44f689df13b34c242ed89d893db0f14200942b08be113c4f68091012a3a8476482831f0e0b2c748838d1d7d3e1e7c3838d20a13b26048809520ee0b2c7644fc38a4a3dce36488a50f993a861e284012856117c22789ed012a3a841418f729da34cf48de4ea185860074016840124ae50aa4f6c2c3012e024400e8095005a0a8475083d11da227b48194ea185420b0c04b801d012a00b47508fc313db095c95b89ed207a26eaa22d12f239d40f681e91cea887475481ec83111fa431a768c2c9058a3b42750c09101260b241628ea0a0673ae4163903ca053181c3134f73a0663dcc1c690288d070a843415441827206f289ec73522794c2604b809326113f1604b80931536176ca204fc3812202540498e9b1f860b1c7e25441a61229eaa1fc14f072550f63c2877aa87719243935433880650caa1ac6b107fe024404a9434a8731aac1745437916e189296cc097012a4b62a1ac33705d150ce12382eaa8631cbc3d4c3930e9e1ea447e542f8aba1442a16c097012615cc2eb542b8122024c0dd5429805603540b654278d9e1c32a12c7a1096d165638787130b29508e11082230e4d50863ae8365283f1c9c11183f0a83b023417887cca83701a4104878ca833149423c863f097d505e31f84bca82b047c4365413a71613daa08c08f0a4622baa07c0ef01f236aaa06c209046d502e33d82baa8130434a03c1db01cd5016086940383ba039aa00c53d09954ffe18282d527fb085415c508d88be113c84653fb823e072c03391ed234a46fc3c88807096a09a29fcc44110ae216441493f791ea430a9fac05121d94fce31693f1a19a1d329f7c57313cd4fb6303862aa7d74f1c073809307e14d2e9a58680a7d31bbc9f3c7a511f14f969b190c6a64b4c9425b53e38a7a1dda9f0c10f02023a129efc2f305ee3c729eec5a309161ddc32c84c6a7b7171426e51db858e026c8ed82a4a7b3198c13a53d78cfa48da9eac67d09bd4f4e23f850ea79f0e2422781db040a034421c8359279d4f463f787bf01394f3e2dc83cca79b48943de53cb890a057a9e4c03901394f1e04a830f01cd4f163518696a78713e474153c182660f942f69140a77f045c08f8e6e9dd300fc2858ee8a77b04cc8a053bb8f221eba9dcc07b0f5e1eec465486d80ce21b29dbc05f006d4ed630c93b38e8a1c9a9d8c33d07fe1ac405482e8a75f11dc23a909290230bc4192881105494eb63568638854f0bc410582c5054d465e8cb8326a7571bac19553a983be04b40ba53a78b464e9629d84caa70f14d49c353a39de2168c77553a186ae10141c0539f83c20f9c1878438a73b0f9c892539b88120a741f55399a25e21629cbc41d06be0faa9cac0b1037d4e4e3028626a723214c458538f87920e029c6c7890ec14e2e2b985d28f0f1e1c96253898d3e1d829c3c487098d4e1631288b511894e0e3c38760a7031c54315537f90620dba9bec7150c494dee1ac83f0a6f315b42c2537786b20e129bac0b1033a06f29b9c56d26df12942c2536b8e8e16da9b4c74707612ad61fe8380955f067454ec4ef0bad2a1e252863894df210489791d494b70ac48864a0d89de17424f3c19d0ba526ce3c5876092ef279c42088b511ea25dc3c08ab51366124c2528a9d0e961c3c31249b392ee2a1c2ed8a6f0ada279c42088f5225e1e0455a8585027205344d9936b06e1279e045808d14b623cc41489e7153a4dbc392834d07b21294506858506b204e41b889b293cf25dc52d88f3118622cc4f3936914de1da49a88aaf12ee1d6c488808709de15b42eb86950336180c30e861f0c4a00dc2499371829616129b7c97726d229bc4f387651222021c2b684a50b0a1c9c0a5814526db1854309803694b725dc3c08ab513ce4da453785ed2192296a4f3c9e726d229ba9b5c7110e9d4da62ed8a8693cf279c55784ef146315b42e849e792ee1e14518875d0116023433d856d0ba2174c275819d141a42fc1ec89e7069a0d443a089b30e4e05342c283850c6608643104341811e0234341432f865e0d029b3c6db01cd4d963a79363a3ae11029b0c8f50e9d4d7e0a68384a6bb0c84167535b9032210a9acc6b1269f0fe43b04ab185621a5a4bbd34f0116022404687610802101420383fb146226cc4bb8a0d06a20f64421881905a20b3c1188321153a19cc558535785620faa9aac35107b14d4e10a82baa6a3023c0469344a69f1d7c0478089011a1aa435886a30d5a2ac44bb8aaf153a181c34288c910360b44167822704620c844d98a31029a0f141c3534d8e964d2e47a88c4a6930cdc23453478ee60fb29a2c6070d094d0e39f877ea68301a443891a322da469499fc00f04c54cf60478525115d4cee048810101cd4ce6894840101ce02440dd533788fe131299ac3d1083546de8db84f6a6671eec4355331897248e403f532f83ba043c920532d80ce163c476910502c94cae8c387b8a653185c34a5327807e134425c9325a47201f2759d3251c1a03ac759532581e603b46dd5323825a4952990c5eb263f15cc2e8531d8d62144a98dc72721f600dc3098256a63310f40e391e4a62f07441c6815ca62b03c4022809aa56f1a8495b531381de))) (q (ReplayFast.packedGroup 6 0x18b4312863b003125be3c1896ea9db023c3e354eb8bda16eaa74c47909b9505631f86c89c2b072ca0a4e0581b60094a3291409b6310341e9497586f610041e6496f8d52083426784d30a82403c06e806d004e1d8420383fb080a0ae414a828f0cda19cc3868e1529ce1d4447988b312de36c471982c91b6617fc0d98e0692df25d4a71896e9b630b2c1628db1036617fc70254e79302270c1188aa89c2b01b470b806d004e101c06e83fb05723854a7388f30ea2285c4c082a10d9e2af2a73c06d004e101c06e83fb05723854202882929ce251c8e7894ea9cf0b1c6d681b30bfe3802a72c82906dd538e30286249d7f3afc3a854d5846218b2106c4cf09a601b4723858329aa0834a70c78b0d52435a106c4d3099e01b4723858329ba01bc6f48dcd022e150c2a4900f00c62b043a884a511e619e455188b30c7616ec2c386250c5a0066106847d008e006443984bea9ab150c2a58549201e537c4a094df00e201b4713949329a9537e06d80cd040a529aa6ac06d00de37a46e6811701b603342dd858729aa08140e28e08a79b4f3404e54dd80da02240478db50a02392aa6ac90710d9525e036806f1bd2072c0e28dfb034e3822a49c30105e6394437c8e38a01f036c066806d292627bc3ac900f0b720814a6a84d3099e391c2c194a7299219aca4b54d58eb2526ca6a54dba99a3922a68d4d113b5403e49587530eb227bc06d80cd00e201bc10294a70272403ca4a83ad076610241af89fb143a52844cb882b23a9403e06d89ef019a08143ac949300e601c4037806d00c62434a5089d320263fe47048f672032146c1c680f702aa0564807877520360c043d09416a663005c0039330a9b30f0c4e94ab98d521a8c55c49ef93de535ea4994d58cee532449554d38a061d82a67c6a92991530e0368e469ba301cc6e884d309aa3d126e8c07300da374c2678dd0a94f01bc03694c293df1d64a4789ee9497176c52049ef8eb2524c4f78a4b09a61354039806f1f3a427c0bc8a618b063cda525c5b90eb21e244e98a3f02b219d452284010ec2292c4cb806f294e1ac47bb823112ad292e3b0814d01ba01bc0138381070e0d6412386a313f6255c15d8a4b05423e224f7c5b913de274ca698a3e93df16e43ac949300e601b4a67854914c2534c4f7866b13ca12cc72454d382b2534a530c67714c1534e3ac806f00da37a2a67c9db299e2952a68c54913dd533e037806d02b237a20a8c15502a21e62a66c4d309aa427aa65c7ad10d212daa64c9330a92250212fd1fd0f5a097c45754958e760ef4a4a52ab869e4aaa993c475264d531e7c39392a9875304a618dcd00de01b4a62c1771bd1530e03794c100da3822a60d4c102f605f477354c19dfa05e47b354bf84d21f7c0b253d1a7a20632a5ec1791f4152eea598760a97305ec80c54b781b60334a5ac401040952ce06f80cd0d521572a58c0db019a081420080df295f4a9c2ae514f8d52453aa55c06f00da37cca558e10a95b0f2c10254ab82ee3762a54d4a70ec1524e3ac9492a94f006c01386ad0d62095a9cac407272952961fd819d0371528e4148370a943290c49581f51439527e0bd817d1ddd5276038806f085e0d7c1db54938b72037c06d80cd00e601bc036866f0cee15747d090ab1c9a525ca4981791e76160c851820509a2523c51f815913a5526e039806f00da3e74724949982f6404aa4bc93b125612cc497549580e201bc1ab83b2a92701bc0368fa11c9a05ec80b489f8e62227c8a6549181be0334927548f80e201bc21283aca91b1ecc43784d3096e002403e548b85e64d02a44c2f322d11e3e3c78262a287450c22054878e421c94112548585820aec1af948387f20fb2a40c1df28ff16ac0b7547d841251ee1808262a8f31544943d287111951de28c84dd093251d64328880a8e743f426354718a7a131a97bc78325ed51be07180d3040951b63a08778a8d70bdc07791a4a8d3172c8a0546789be1b144528884a8cb0fec3b054638b8a0642a30c1d50606106a8edc2f123b5517e0e5811f02c9517603381d30f99516e2ba9459891e1c9a72bc2f904d1105e3ba84171cad515e0e88164a8ab139c990545383ea4d8e9b18750a8a305bc1db51b7a36e1442a27c18707a94e5e1fa9396a89b136c33f544b80de05bc01580e6a89323cc4598624a88f0fd43b054438daa510639e8776a87b15aca1ac7470e4d50a63038624a70b1d04212943ca6ff15cc2e893870b6d4df60ed93c6a5b313bc28952c3a6fa0dc290ec607270a19fa0a3c35d028e0e128dec145037d429e30388b1117a19fa84dc6b50c1219fa845c4070d6202c4174507f812e02549615077a14e394426890aea0a3389c82e84d120bd40f682990610cfa419a7f6c8b511b53f1630386271f0f4dfc45d4a0192be024404a8337048e0b8a4ecc247070d257e4af8a050bb64c24500495f93b2257c7e2483b8e7a20ea4efc4090ef1257e4c78f8713be100406c80d50122025404993090b7206ec4af85f91dba3fb483f83d1058e426c229908a93bf10043c487370bbe277a819c097012617527c3c4010b0e1e2406c80d50e6e4c242fc89df8eee025c0488093037a487406c80cb249d27664ec89de9d931a7c96c49df93be1cbc2008091012606f409c814d22ae26b24ecc9d9261202440498401037a04e40a685db2886269275fc8f31052) (q (ReplayFast.packedGroup 6 0x12c413141f1807a403c06f80dd019a01c403180270aba524438492a7036a25d420381ab07f60e2415c81f120de3f3c76190570a523c7e17b8ee1811646a20f8c06f03e23e4c83c8fdf02f649da0f8c20901e601bc03182f311aa09849778fb11f1645b40f8852928393abe01e900f0b0601c40378ee1126e52cca488709254e3bcc8118ffb20163da42948301041203d40da897503563abc1c48fbd01124fea49bc071126d3b8606f80cd00e2157449bd01f20da0a5477681af212210ec9078ee08d77403c2dd858701be033403980710d7624dc2ae9073204a0a5477681af212a3b8e21d920f1dc524de0398937204a3c763548ef2926f00f480785bb0b0e01cc03794b30e124a9c7798f6b201a06d44ba81ab1d620e247df82cb2626517a35dc03d201e0374039807100de009c07986bb126e1c2495381b512ea101c0d583fb07120ae478e8f831fa205ec90c4f1d80e601bc0318f1d1d2a3e548b28f8c9e3b03cc0bd88d524323f8249bc0f300e601bc7da817b128647f43a887ad0ce619b44789187126e24ec46f86050e560484091889c8d7703cc80780df019a01cc038806f0aba41cc7da820902f6250c8fe890712821d443d6829511f2460484a87a505e6461413186bb0dd93c6635f88cd0d9a3c64268828f1e2b403c06f80cd00e601c40378f7b209e40bc2ae94b30e124a9c77990411e2a3fda78cc6bf119a160c36680df019a3c748258f190aba52cc7798ff49e3b0a3c4664f19a01e037c066807100de3de4825902d0aba1c24953903f1e2b23541c489749e2321fc4024f0f85fe487a786c66d0ab93c063c594469de73bb4a5b89b2956720a41ba46bf919a1b3480780df019a01cc7798f4f0aba52447a88f0100e63d3c3848f2b01ea3c343368ab30d7e22ac43b84d7092616142ed856d14ed1afe48a807100e63c5c180806f1dd618048c285db0a4a1afc53b8f4d09de2af2786c03d00e201cc78b830100de3bac7a780630ea223ec456860102f607148fe87ad0f5e4cf43dd8f4d013a3c1e27e8e809e0301cca784ef3919a1b3426889791e9212947798efb851e3c32779ceb300e23c6c01e8f5700de3bbc80782f31de610ec77d8f01078a539a780c75111f622b4300949f038a479277dc43b01ea0b0c35883ff064a1d8441084630f623c0ca4f807a9de701c478d82f301ea08240378eef1dda3c0ca4f81c523fa487c3d68f4323021dd4131863f1eb13bb606d80cd04093ace14a8f2e92f3037c066855d292252cc4bc8eb31dcb0fec9534eb380e23c547a5863f060214a437480dd004e3acc7a3847928ce19ec33e82c11e453ace0388f150e123ca407a8f4b0602037401384fd254e39fc20382b91e460b1c8cf91d9119525e638486e909f2141c95383fb12f2101ca5b8eb292f301c47888e75080e01c478e8f1901ba009c15c86991e1e0b1c33e89789d6701bc0318eb31de63cc47838f551d1203d4179817b038a023c290803911b93ace037806d00c614a47728eb31e023bb47968e8302f6071404480391e413b9631f83010a5203740378063004e023c23c94670cf619f415d8ee51cee3c7c77d803901d605ec0e28f2180f61ec4a3548cd8d9a037c06e80cd00e601c401388cd1e763cdc789855d09a21ba479a84f929223ce49538f3f0a4211e4180863f28ce19ec33e8f2105820fe415d48cd8d9a2334a7fc0730b0652c4a7b48cd80de2334a4d84d129fb160ca7dcf9b267f05ec80848cd8b0601b403986cd29ee524483b80df019a1574374807100de018ca7c909f20ba3e6c80885290c7e0c0407981c50d9223344688807267e1f3aa7cc07300e201bc03184d1007e417c7ce9013060203cc0e2807b0f5a1ebc99e87bb215213f404e8ed6a9ef42ac560c4d121452986a458011097d1b36039806d00322b0472494cd14c200640368073158239240378f9d02f204e480786cd0b7553c61478f0aa747181ca244ac1958249a680785ba9583152c26a80190a9201cc03794f1158249a42c18fad02f64072934d00f01b6033455cd4b7040a118c9348ab89fe342d447b8ff0958353c42a584d50032152406d80cd00e601bc9d194f5296e081423194f702f22b047d654f78032152ca78806f274653d406d80cd040a118ca5b84d50a923744560cac10c6a1d829d1c17d02f64e8aa7ac07300de3dac0bc8efe9583403c06d80cd296e08142318ab98ec22a8e3548ab915822a8c30394490ea153c62a594f10d9b13542a4900f12862504a67875111e622cc366493d8ad64dba366c5db126215ac2c284a5126e189430186070c0a24f449d86cd29e713bc34a54f1a01e04e44a1875111e620a42ed8931029a246c8ea892512df17b49f749138f0638122a5c073003201b40388e2b00de37b42a1854b201e036c06685bb0b0e17fc7058205089e39540e8838d05fe23dc6fe81a5034636e46e98089022e46fa106c07100e601b4715806f1bda05340da81a90ec237f43c586f50116047c1e68e6507120c048df41838d6202c428a4019841a15244b784cf09a6150c2a594c9201e244c560875111f61e9c0c180190b75060e038806f00da378c6f58183094a07c433c8295051e18ec6f394ef1bc100668078ac10ea223ec3d388f3116600642ff81849c3719e414a828f0c7638ec70d94ef8412522200cc56b0b0e244c0318139022e161425286791546) (ReplayFast.packedGroup 6 0xdec53f89a90c0a1bd431441858246403c54b80bf150a1cac3a588fb0f4e23cc41481f3121e167406f80cd00e201b41098583126606040c287a1099e105c717855d254e0dec4d491d507f6280a20bc4cf096212bc807806d0c7e25d4025884d2922105c734484d8412071406f80cd00da39ac2ae87091c8603e4090441780da524420b47a1838a403c54b8a850e561d2c47c88790962243c0368063119a397426c863f01f6397c14a8e3b05e61f2c42682f3038a1dd4729838d087a1062109c123017e2a140f9859d00e201b4713863f1ca2524472684cf1bed02fe2ce8583024616740f9821301be033403680bf1c8e133c7868e4c817f048c2ce81f30426403c54b890f00de01b449980bf119a37ac3208e5b0a3619b4548854d0ea223ec3d38185038a19a470d464181be033478640bfa01e16742dd807300de1d0c2bf85b7024624cc0f98213152e19b43a888fb0f4e06143348a9715221d4447c87a501be03342ae8475099e243c0368a7f092e0a3c37980bf1c41084e2c184d109a6037c066807300de19b42ae94f71f5e24cc0bd8eaf051e412a0f9c1f30b3a1904091821314fe19cc4998911201e2a5c06f80cd0aba2a443a888f90f4a295406f80cd0aba24cc039806f09aa3eb40bd86ad203a06bc28a42139266244403c900f152e243c06f80db019a01cc038806f0f421574548875111e623e445987a514aa13542a2906b1f5a189414a817b0c0a084c847901d291208140e8844f2169295606d80cd00e601c40378fb520e61bcc0bd828f204a3c5410281af1dc5244603994cd29fe526a3d0d00f152e0a3c14a866d150a1cac302874b11f222fc32186b30d521e0c38687610a820dec78a89a90deb08c4106c40712cd07ce2ce86410246403c039806f00da39246f689330b76161c3d08a550d523bcc4558e0b122228a40e281f3254e1d8473185150dea399428f820c94ab01cc03680711c5601bc6f68e49152e243c06f80cd0aba2a4433c8e630a9a151431d828f052a1d4470e8e3d11f60824a4487a7038a06123d0c07300da2a5c72480df019a19cc2ae8a911cc61d4447c86ad117e0a3c14a86690c7238f454286030dd61cac32146418b0616762ce807300da374c3208f4f1e6e37440378eeb00e23c5c09180db019a24cc0bd8eff051e0a54a5b82051e163cac21d8463241e1d842858e808c83048c2ce854101be03342ae866d150a403c54b872b0e9623e44788879112a135c24985850abe15ac8a68a548b3b1674268812312f2134c06d80cd00e201bc7778f3b1e3624cc0bd8f03040a113c1df8f43071a276a2d2d17711bd1676807812300da376493485870b3a169403680711b9201bc6e08dcd00c6243c4998a970f42375c28d8e251b9e38c470b87cd1bb620947118641095e1d2c47d87a7030a0a546e5828f1b8e399c514843d1bfd399e487806308760efc1e2832513b626a4114822f02a1388e4878e23150938c606d80cd00da03ec07e8dc525f6372a6e7c06f00da370406d80cd03a207146e792731b89388e0368dcd1c4a01c46e4806f1b82018c70b8e231bb60d34a1d4e298112023c6d385011ba9389603680711b920bcc14a8dca8423084c108889c9c4746948d184bf002a11f423d91bf071e384a70bc63f060246948d184bf002a11f423d91bf071e0e2c709c74b113a23c26ffc7751b9d07c624986030c5e189453f412380da1b340f8900f02461e846eb4dad90de468c88191a5001a057a3d0c0df019a52cc2ae806d00e237240378dc100e6374c03185bb0b0e15ac77985851b8a13e428381c51baa369c047852101da1c24a488dcb1bb64f7c3d094188247403c0f886cd01be0334039806d0246398c724855d296616ec2c388ab254e2446038807300da38ac0378ded01ba009c1bd83cd07f6101c0d58389057237f471b924728bd22ae3c590d68247048c0f886cd1bfe25d4488863f115525d6036897500da52441478e22922301c4036828f1c2522ae2948dff201e1b340f888ab0246037c066806d122215744ba491180da24444bac28f1c412446180900f00de01b40318709254e06d44ba8389051e19b41338de11c2e36b44888807038a51aa6ffd00f0d9a07c445580df019a01c4037806d1c9a389c6f4855d038a16ec2c1858729221c247238e511c7211d4294863f01f2522c25f4df78b06391a091c1f1201e1b3409188ab8c0222ac3f2818511ea36fe3a88942919b01c403685831c51048e06f80cd03e2048c2ae86cd201e524438492a71bfe01c40368063080e06ac0da83fb0ce619b446694e700961d4447988291cce12c46df8daf1c62389478f8df69b7f01bc03680630c7e37d47218dbf038a0bcc07c82cb013d399e4d891d5141537fe113807100da0dec14d48cd829a101ca7386bf8ea2136435dc87b11f5048e03686cd1cd2393480785831cb611d40258123082f02fc14a8e40817f01bc0368df1038a01c4717820901f202fc090412380da02240458dbd035237fa090c2f300c647b43e694890f2245b4320863d0242048c130889d02a223c43a58942817f01c40368e2f05e601bc6f881c501b6018c01280bf0a5212c42908e6b04c6399c40288090f22213408f8dff0b9a45041e7841683e31b34038806f119a1afc2c18f190d76134475780f303e241b47d7820902f647f448387ad052a460484882f3230a)))) (q (q (ReplayFast.packedGroup 6 0x424c04785429b7310ec0be80f300e610f417983271b7246b47e34db985e6037406d8073058a4bbc95690808a8701cc038806f20b23e548479041022e4ebca0d412380da01cc0378ded017e392409185431c16071408b817702be1f743fb87db1b72398c07d81fb0d9b17f43664db981be03342ae87bb00da01cc0378ded1c16045c0388e2b027203740318027272a372c6dc850709fa3964730804908ee373c71b8ee50571373e046820f0f21372e0208dc981da02722a1c07300da01bc6f681171dda52dc23185432976398a2a1ceed00da01cc0378ded089e39540e880711c56117c71e82f3071a03f42a191bf11ee02246fe81a51b71150e2a185451e3a2a4235dc7d50fd90dee02080ed2799048e05f806d00e6048c724423b8e421612091c58700da01cc0378ded01b603342dd900f0246398c11d94ad1c1508ee0bb85fd1265048e2c3807300da16ec80785df00de37b409c80df019a1574a598ef31c1605dc49985e1126215b42e884f90b0902fe05f823b0d76048c2ef875906f6371e2dd89378ad61612091c0df019a1aec2ae8123047602fc039807100de01b40318dcd1c92389c6f48e470a4e074c2c7847529221c2483b8e390c7e12fc4398dc71b6a06d495346bb824608ec039806d0d76392472384cf1c991aee11d8123126e1aea6e3c08905e603bc3e74a618eb6145220bc2f3082d244e037806d1bd6133c6f846bb80da37446eb441785f238ca091c91314c2105c05f85df02461aec0398dc706f63bfa6e3c0df019a157438280db21ae081235dc41700e652c480941239226048c01f8417017e01cc0f686bb29365244a7c90ae8d770724079807300de018c35d8eeb02f637fca488f510a5601ec3d69411115e3d340448f069227048c26a8417017e177c039806f21563d3c3ac89129b8b0e3446a4ab982f62a8e95a807a94c3048c26a841714c224dc03994b31e9d298609184d5047601cca5994f692f31eb403d49378eb202fc2ef807300de244e2dd857f1b9d048e20b823b017e01cc84f8f45122601cc85b87590a3a03dc0378fad0b76161c49b81230bfa05ec499493780e601c4835806f1f5a036c0668205089e068c7f8491380e608ec20b909f1e8a02fc35dc5df06f5190647c8750882f105c26984d1047602fc2ef806f0c82244c35d817b06f63eba35dc0db019a0dec49b901f209606c4102846306fa52a21bdc0df019a15743ac837b0b751906039806f29ee3e6ca58933e882f134c26880bf0a4e08ec06f80cd00e601c403680630c82074c2c7841729ee41742ae94910e1241dc842863f01ea29845014417817e08ec26884d30c82163c0e985270bbe1aec483807100c6244c20b906d14060a548484417925e0dee039806f0eb215fc2db8417254e1d1c1bd83cc922725e47a446bb8476134426980df019a15747a4823b09a2134c05f86410b1e177c49789130d7601cc03787430afe16da320c0df019a01bc7d7855d00de01c47c086f71f6218fc320893a94ab0e248c646bb8eb219e414793ac8477160c11d446180de01b40e481d31bbd09763d782cb262108ee35d806d0476124c05f806f04ba163c6e089791ddd097635d80bf0476149c52a849300e201bc551875912f23bbc78d81d308c23a142808f5308f20a54797808f05e603d40318a03234a01dc8d18121097e004c12e91be88c3124c4bc8ab91d6511662308458957303ac01c80711e36018c3d08efa954701b4293806f1bae370471484f90a0e074c6ea8da701be03342ae806d00e2372403194910e12376c6e59419234651aa35dc4a50d751e763ce85548d7708ec2698a5500da38943ac80bf00de37042c781d300e2372429386bb15461ba42a686790c760a3c9a08dc7097e08240089168954701b4712806f1b82074c0318a910d523bcc6e280fb0aaa2224a0888af1baa02242808da68d77295411d806d09a61d6424980bf01b603342fe854915463714102846321ad08ee52a8493017e036c06680730d76160c7a78759047617f42a48ab91dfd08ee039806d1ba637fc3ac806f1dd6074c28e80f700e23c5c0318df7234a1f3c3ff8807112608ec2aa86e90cf218ec147826304123c2a11dc6230c6e3c2c01e820904764614130836b1dfe0e241c683cd089e3d02702c20904c137fe03880731e2e0bcc14a8f2a9bef01cc044808f1d0214047a64dd9854242fa489c07300de1c8438d85b68eaf036c01283fb22811aee05f85df14aa01cc06f80cd0b0613e47a685050aba15f42e885070eae1504249891314ee1d4435d84d6922701cc2e289131ded373e39f85b68eaf1d5c3b08e05296e06da52aca55017e01cc03785831e6e3b9c29381d30b1e373ca588efc9b9f01c4789806f1dce01b46e680df019a018c0bd890714064b447934a5580e601b42c18dcd1e6e134c79d4a0381ea0bcc457886d0f5a001403d49758c7e51f2488c20f22d1243e4f6862c919b0be48cf48ab8dba4ca2426c0f500e601c48178ec5007a0b2c9dc47a185e60824165809f013612c43de86ff900e098a37ac72f0b3b46c489f44178dfe22aa109c19d06be0fb20f9c7412939061680b84d32025048e80e84d3203d02fe2ce812300de403c54b81f3017e2a14395874b11e622cc0c284d309a2084c49994ff29f9084e037858312660a3c1098faf209605ec49b421381be03342ae92a70ce6) (q (ReplayFast.packedGroup 6 0x96e038806d003202fc0bc8e270272529c06d80cd00de01040248db51c8e07c60d985070a161d84726820508ae1e2c08dc3ad1c8a0e34a68401980f202fc037806d023637a408b825b1c9a133c28d8e470032074c2c781f11c72182c08d80bf0e0e1f6c8b9806d00de37a408b814083e301b40378de900e2389c17980fd29ba21b200cc11b00da01e412d8e4d099e391c0388e2700e601bc727801903e2276c1d687750ee639441d9863f0e46199c54241f1a01e2a5c0368e4f00de37a40388e2700e60e341c78e450e9623cc3ba87731166394431f8a8503e2199a383c11b00da01e412d8e4d099e391c05f806f1bd2045c0388e2700e64c5c72281231c9e00648078a970eea1dcc728863f150a199c39181f1076622dc4ed88f9071e1d2a305c0470516386212dc11b04b6182c3f088a500f201b40388e2701be0334039855d29221ba4a4990770a525052305c07900da01cc12d811b0e0e524483b852901be03342ae87091c7201c47139493017e391c02480630c1636d404480ef254e525c8d3470780da046c03c80bf00de37a408b8e09038a057c2c3858f24d1182e06f81b32551096e05f806d00de046c6f4811700e2389c03c80df019a018c2838db5008213e4725852108f2157412d8e090e021f6c30581cb1bf6069c9534701811201c40368e2701ba018c013887f0f761e446e784df041238d433d8e1905760b0c16a809b01de38e2305c11b00da018c05f80711c4e01bc6f485071b6a01e427c8e4b0a4211e412d8e09022e4c5c0af8e450b0e163c72790f30ada175c3b681a72975096e0208089022e07146e480ed0f7a1ee43ee8795115e096c0ae411b823603d4075807909a613443059089210a141c767460b81be0334968811b01e603ac03c84d300e63b6c0c2860b0e021c1c170460b80e601e426994f7023603ac76d80f3030a0374066850b08ba4be208dc0bf007601ec08d80bf00f2134c0378fa1022e1ebc8b9860a8237046c3d787bb0f5a21f405f803b00f2037c06e80cd00e201bc01385070ffe3dfc749855d292213e437487091f4a026c7cf8f910a5218fc17b86c50cfa0b0c33d82bb1f111ffe3d79173017e045c305c03b0281048e0e9858f02bd046e03c84d100e2417426990a30f6a20943d6887d2302037c06e80cd00e601b4013855d29221ba43849077210a14a431f82f7064e467c36282c3281641ea03cc0bf01be0334039807100de048c01d811b00f2417c7ce81790c165334855855d0e12421c07a92590f5e1eec953809d03663b5a305c079024602fc03780731f3a05e408b803b0c1642ac07b92448ffb475c3a8460b80e6141c76b80eb256101e66fe80bf0246046c551807300de1d64147860b02f201e47ca8f7b1bfe3ea43ff8e950ffa069408c8f5c8fff01bc039807102f23e0c01d82cb04120bcc8cc91b508761ef43ff8807281a09841b5838907991ff6037807300e23e0c17994b11f6a018c0d287fd1eba1fbc04581cd0f9614642808fb28ffb01bc03980711f060bcc06e8063004e06947ae808b039a4b240c58f8d079e140415c8fb3058614648b1843b1dd9182e09180bf02362a8c0398dfd0eb200ec0378e1701ee01ec3d691870ffa182c7ca8117262e4234776484d83a605723fec073051e2a8c01d807120b201bc03980711f0603dc483806300f61eb46ff906905ea07444578519109a1404838460b81ee250c48381ed007604e4039806f05e649643d687af0f6a461c8c087fd104a0a3c70d83890e5e1d2c47c88fd117e217c7118e250412098c7148fa9022e506c305864308824eaa714d18105e60824131890700e601bc031838d1c52190c3058605283608e408c82cb1eba069474a4e29a756147c20988ae9c4b01cc0378f7b2092045c98b4e2381ba036c2278439079a38761fd93769c3701cc037892125de09841df83bb1ef6004c494891b262e4fe270bc123023601cc6fe94b10eb2250c2498aa300e241cc84a84d705e603d443c88f9051e1d2c827872f25dd37fe2278eec9bfb02fc6fbc1390eb2371a55cc32108892a8e22f8eec85c306cc3b0411b80e6046c80982e1052a4032170c0bf0236048c039806f1ed6045c09c94f500e249847fe411b817e048c01d807300e201bc0be82e115722a8c06181c5038e3e747c18f9524b21eb43d78759230245cc0a0801302360984a1889429547048c05f817d007601cc038806f154641cc7da9095022e497a551c123017e05f4079803b0d9a2a8a55cc12301e602fc01d807300de37dc366829515723e726fbc2e1024602fc03780731f6a045c0be8ddb81e6492a55cc1c51571375e2e6851087bf1b3449942e1824602fc06f80cd00e601c403782e1038a070c7c18f5d0a8606b41ef855c85c30b842a14dd19b9236e68f092588a87037c06694ae85c3037c066855d024602fc0be807300e20b8438483df20be4164147884c87bf1c24374817d01e600ec06e80db00e601bc031807b0f5a1ebc3da91870fd21eec4128dc91d2a3b4c474890105e60cac1c48edf087610e41ef83cf24ca3a92170c0df019a1574a598123017e05f4079803b0036009c28384fd00f61eb43d987b50ff220940fc854305c2101433982568a871c2437480f3007601cc03880630dee150c6dc907120ea0bdc99e4db98eba03cc06e802705e60c9c1619465035a0ae46dc454380e6) (ReplayFast.packedGroup 6 0x1094a364a91881251b2542c8c311b21bba514c3f707d51f263e4800300224c924edc73f25a526ce4578011096d25d60bd8f0e92cf1bcc499d3e70ea1245e8bb807c92270d641fb83ec920f0b148ca48798a720c4434886e68f1f4cc43c7481f841e395a3ffc5ed27151e6e1f882d522311d5e09a94688e03082417f82608d9b15b42e946bf8e4e120c2e7c61b006d152e23f90dc8a8711dc26e44618ca251c222fc69128250f7e10d9122876b04d42e79140841b04b48e441b38d461874276869483170ac417240bf80a643b203cc72b0c0a51243a6401b8c7e51ea00cc06f00da006c00c807900e2062c05f81b31bc6377ca58881f1dda0ed421d845f1bce0a3c6f08761241e142c6d441b381be0334a5784d3036601bc1da8f6d0a16207c3b041b381be0334a5784d300de01c47c28f6d1d2e0a3c77682951efa10ec9078f96817f062c037801b003201e405f8071036600ec269817d041a150c7c28e97052a37246dc8f96841b037c06694af02fa03cc269806f00e2018c1da8f850a16140414a87611f6e3e5c047852105e649643d688af038e07247d5876d1f7106ce05f81b303da062c09c81be836701b400d806f003201e40c585431be20ed414a8de70d9a142c058876112ce1e0c54883210f0a28a20c5c01b003201e405f80df019a01c4037806d00c652dc0c5849309a201244898de31bbe152c2ae829529221ba46f38df501f20bcc294863f036606b427e8ddd1bde070c7e141b380da01bc0388de3052a379c1798ddf01f2152c3af80631b52144c8d486bf1bba11843ab85cd1be5062e00c94b700de01b400d8079017e03740388063004e0f7c6f18ddf0a9637ac0d98df10a0e13e46d48def0082148423c8dc90f721fa443084dd09be16f433d87571bba04640e191a903160be41e782c11bc906ce036801b00de01c46f1801900f202fc28d80fb051e37840238209052a379c179820d036636a2106c6cd059608321efd4b700de04e401d84d30e020a3c7be8f6d293e03cc8fe87ad0f5e1eec1ef918100de01c47c2820905e6098c25791b51d2e06b47af808b0232506a380c03b00de037c06680710aba52c437487010a0e1e6c7b18e8b052a0a3c0758f651ec20b2c179919723691e6e2838295051e52443cd817d01e600ec038806f00f61eb43d791810f76372474789751d311e6e0be803b00e201bc7468f711ba23dd2380c0df019a1574374806f296203740388f691f0203cc0be829529223e4c7d882f324b218fc3d687b5230220948cf947d12023e2c7bc82d91f4d1afe036806f00e2378c03182951bce0bcc8f687bb236a0a3c6f041b38a9601bc0368063035a377428081b3023237bc6ef847903861e622a5c0dd00de01b4013808d0112022c6f28da91bba0b741f082b887bf0a547cb43b580de244c26884d31f5d006e05f8019003637da08dc139126d006e00c80bf0926006c3ac811b02ee250c35f80190eb202fc08d8177038a045c01d80f30b76161c9e5411b80321d6405f807900360f7c1da84930236136443c88f91b7d046e05f803b017e01e400c801b07be0ed43ac811a87bf00643ac801b00f202fc1ef803b02f2046e08d911d1b7d0f7e00c801b29620a3c0368e2100e238bc40f94b71dda1d8414a843b1c82483c2858dbc8237045c08d8932876b01c4036806302f2380c7078507052a36ac7038041281e0ed2090c5d309ed006e05f801b02ee0f7a00dc0790a36134c05f8019027201b400d87ff1b561d6414a85bb1c0e140449e8e0d011e11e4380807909a601b40388e0305e603f400c87590a3602fc08b80470412506c3cd812111121ba40e9854b0aa91ffe77694b7103e113c22f807100da1d84354850b09fe1ab46d78db31b6e36ec3ac867901fa0bcc0e8838d011e18ec8c647a1900a09823cdc06d00e2380c03186790c760a3c3cd8e00803701e405f801900821ffc078851b09a601c403680630036009c4838eed296e207c22f87610d52533c31a86b1013a495c3de91a30eb219e42dd863b0b0e0efc25f94d108f205547168e3f0f42387a483c06d09a602642a085110d520a544838e068fff02fc03c801901e20104269807100da13fc3ff94b71c060a541478e071c020bcc48382cb236a1ba48cb47ff81e2134c3b0881f052a0a3c0368e0700e2380c04c80631c020bb43ff490789a601b40388e0301e2018ca6483b5876a1c0240fc4631dd91ffe1658917076b082417991b50f421ef40aa83b48fb31e8c3a8479b84121e6a383c5bd0bf11c061478e0085b30f7416c460b838a03e443644178f061dda1c7c389273d096e17b88ae83e3267425989b0823718043ec8122803302fc09c8019294e01b403c806f023637a426994b12979046e05f801902f2046c03680bf02720064a5380792986133ca588e4c8237006405f813929be01c40368019017e05e47138139294e52c472681f11c32082412d8019017e05e4a6e811700f201b4031811b0a1613fc6da8e4b01e2027423c921283e3006405f813929be006405f817900da07c46da80f100f2146c12d80711c4e045c06e80270876046c35886a309fe0aec725828b1c6a105c23c87011c720b1c40f83248237006405f8139294e52dc4d9807100da006405f81791c4e04e4a53806f296e1d8422b811a83e301c40368019017e05e47138139294e036c066806f03e1))) (q (ReplayFast.packedGroup 6 0x322c68593a906422cec1e692ab02b210247c8877f061646c27dac56b1f6942468488e638ada4c24542819d0b0a175c0a2814b1cc5483e3c2842122660fbc1888778a3cf1cb43978c6c9cc706741fd915109d61d943b694211cc644ca8f2c491006d42468d6856b148616140a5813907f61ab484880291e8e0244289506d86be10bc3a0906d076d3ed6392871d07d60fb40f185f901ca14fc7da91db8eb61de28ecc7250e420fec3569151150e1db488c83eb03c63ed407285f8a3af15c4392871d07f610bc88e83eb03c60f7ca2851d186be3bf42178741238f0fac6fe8726a36b1c9477e842f07d60c448d851b38f0a10843bd4e698e4a1c847a9842f0eb639a41f551b18e4a1c743bd83eb0eb63ed28d6c7490b7546a635392caa33f13ac01b519d86ca1854393519b83da119a8cbc20308d944de2af8717226d46561a6836e9e8f1c8430a86131e8e16128b2c53d0989454e07081e9226545463569464a29304e48aa5137a2921612895c7210051448e39d835f07f60fac1f683df032a0664a2842cf87f6205c42c843f088a10240f683eb037e0a7404c82ce9f0310749cb87471f0144761af842f07d9445e14e90fd86be10bc1f550d19ed231f285bc321216b15244b350af80f22f1284ac73d0d7d3de63c08f78a1271ab43c09464a0d3161404b80e509ca14b428a805528ca1d740a281a921fa50843b39132805312942c286ad00521c8c30a848f20ae13dc093852d20d1424631c82271e8b3d141ba508fa19e23cc38a94e4a11b1c447c3507982da16da7d8cbb91b0e08c483c874f027223cc2c288b31052124c7d85081984e176c618507b8d564d3a83ccd931d3230c283ac1591eed41ce3a290718c361c9a837cd7b0bb6362a836c3df07d541ae05684a70a2941a604b8f2f006e120428a90598352161282bc3f107da0c3c15d504f9846176c616504b9906176c63c50498d521e0ca32504186be50f281fc74f0b0a23cc09c94a2a05f10241f7502d8d523c02812d12f116a0dcc7fb862aa047124c2c2501f89263f0a806c7430e4d402e47987509ff712cc0ac8f9c9fef124c09c85849feb3a841ba4ff18ada3f8602f8fdf80b616127e8d12f1ed13ed67da82ba8f471e8c3a64fcf86be0fca7e1d3f128513df618d8f7c9f7b364c7dcc5db1b013ede2ad915a9f6b18547344fb1a7020dba709c34f1c253d761388f5c9f5f0d7c9cb841d0e760f041ef83ae9f5b1cec1e083ae9f5312cc7d4874e9f57214c4784fa991f222fc3214fa78c0a1cac8674f9f881245427cbc34508d13e564f683749f271d141d94f8d81320b4a7c5c2311ea33d448634f8584623e0e1a791b29f030f7c1df89b89efb07b42224333868e0cca7bcc7370eed3dd61188f69869e0dba7afc48d28b13d763a289b89eb31c742e94f57891e18827aac52d0a721c327a9c42f0e821dea6dccdb90ef5290e00c8a429ea30d3c8e84f4f8ada13da7a6c73f0e4d3d2e296855c9e931d0c3334e6587fe399274cce990e9d3d1e0a280369e8b454c3a84f438a92405a7a0c4f70a5a1452798c03309ed3cbe25393709e5b0ffc9c64f2b918a22d4a144f298c0a39aa791c40b27c93c863c08e5694a300645284f1f8032287278ec2db05ae0a6a78dc03100660b0407284f69e33061c9aa4f0d869e0dca014c0291e193c5e8f3874e9e2b22f446b4f0d81be13da785c48f09ed3bf62178efc9e0f1e143bb4f038c121cac7094efd8e821dfa77dc21f255d3bce29c83111de53bde39e866695231acc5484ef3858200d427b4eef8e564d3484d4eeb821e1572774d1d10ea13b962ed8c2a9dc7231476fc8f50ea13b4ea2d84f69d8b152446188d90dd93b0e3ac8e089d6715243764eaf8ffa111274ccab311e53a5e01b83671d2b15dc3934e8f8aee05a49b54e8da7321112745d355043e473a735c4b30c8539a610a86389ccf150428a4e65866e0bb2731c0dd006d398602f85149cbf12a412986389cbb075c0734e5b907e42fa72cc019132d086e10d830d0581395e39b877a9cab0ce41764e5381ee51e2721c5a927b9390601d8ee89c7f073497e4e3d839a471a22fc53908bd38ee07c91b49c6f03dca464e3388ee51da718c0ef23b538be0e9932c9c5b0bec99a4e2b8a3e4672714c0f72335062e352818a9c4b073ca314e238a52505a710c0f10139387e18494089c370fec9ba4e1781e24b8a481c0fb1205240607c890091ff148447f48ef85fa23ba476c06b11d923ae01c88ea8a8714642a14e0f83b205ba706c12d2901381e18a93d891d3019c47448cb81d6232a701c3f5222d380631f897695471e145514a2986b228a23abc1e30ead0b6618782d89bff1e0ca214dfd8d1e44aa6fbc781226d374618690d09b9f36fc5044dc98c7e1e3a6dfc08b011a4d526dec53f0622039a6ddc53b0b464cda6dcc71f07d536de11882d09b6736cc4b886a112f536ce35786a5154136be09c8374950b067436649b986be0eba4ccc9ab13321aa44df8a850eb6022c04685490d5a1ac435189af129226e4190935113262324461884511b21bb435986b512ee1cf43bc840908420f5c4c64dab8bb6268a542c089011a2a144df86ab0d3e1a9c4a489b9135e4d44464881b059d2a1635189b9150a25dc6d593510cd226ba6d5c8c91036022404682cf0d622522542c6a31372023c35a8a85213536a621087789547) (q (ReplayFast.packedGroup 6 0x30845ea8c1715c630242b0873502b2133c2cc4c89991235c46198d5704620d3c2b0873525063da2a34c60718ae33e46768bf90ac21cd4a33c231069e22744589028a8171c649f8819528c60f941fd940aa8c71e0472b93dd0bf1510e05681be8e330feca31885b27e2519c92b94430272181c2d8834d26ee0fbc204871906e220a442b882d116e209c3c3946918ae2d946ac8c88a8d3181ca348ba9173e158439a889ca8d308c4814471998422f5460b8ae30ac21cd40ac8718a8cf0fec39b93af0afe4aa2a31c359029a4aa290ac0972429516e1a788c70abe40927e8c2311fa1231e1a78735118d4e0611893809173061c0dc487b90f622e2a2cd3a902e200c41b39056a8a305341c0544986424b4a315c4930c5540ee118903aa8870fec0dc91d901c2076c89954218c0e1a02a0fc34f27bd4fe62ed8c26a75f507c82b539989d63ed242dc3fb10b64dc63b2819d0b723e3299ac5db169d216e3c094650d5216c401493f928424e6442d9371266a176c6bc53718bb62ec299ac2310bb635fca188c7e90b74cd489d83210bb6348c596854903ea111442d885d0f4a22b437893710c014cd62ed878121a22b2c5b18b8f175e07d42a48607275e124ca1488b9117622b442f8601266a45129d7c34f0b722e7439a8159275e20a489b88e6a75f20d446c839326261bb2868c23106424ebc2a490c111b222cc414902921a14ebe58b93af03ea3a329ccc78128ca1cdc1fd819d27b21c941a693770bae0fbc2818409037606f40f6813927321102a18c34f1f8950be41688b7205150869fc85b100525054a1085db19f550862ed8cff18aa2e0c1a7941784623f12a0ac3fb24ae1e04a328737033a4f6439283650bae279c27585030bbe06f4807814b24954fe63c094650d524fc4a06916b27f2176c6038ae1169e15240fa940f8642238e47186f2a81b0fec1ac940b829a4e3aa04c32121824fee9ba843ea6ef0d941f19376a7f3176c5fb53f18e6e06742b68a852612175c79785df09d6403c7da93d8a7bf45149ccd39906e14f763c08df70a7e395a9ecc3fb20ae0fc42b69422a79717c427385d4a77314dc2fc53b38a723d7c27b53af98c23dd45c753ad83ea2b3a9d5c19d25514e061a794c6a6ef37dc18882baa6eb1e9442d53718d66177c7bc533181ca0c44998534b832a4cfe29f85f8a66b177c2048e56a6631e144ed85f90ef94cb60988170a6271acc2048df6a62315d47a652fd803229328aec4db22b94bee2ba8726a5f3136c249850ca24701640de4f5386421bba2d8c78107f60d7c217906d21fa3d4c6fb91231bfa16c47a652e390a6235a3b2c4210ec94b4e0fa8444a5a31cfc8d952cb8c1e4eca964c3210f454ad62508638a4bb4d2c3a6503ba4ba0dba818c6ad004602b42548f409c6340ec8188eb71c3200e471851518c7e5222895c091012e032c06c942ea223006449550979f6a0faa159c027044a0acc0735093812600b482b5079821e456a834c615048218e2014c4a5005126a64d689a9249500a684980289f1b1cdc21091b31bee14fc2fc80d521213d1e0a285849cc714dc29c8f7880530fec0148359029a093c1c240299cc600a2733c6090d6a1a02014ce6707f646a42dd8f47225600a27a3c93d028a1cfc2b586ad2242144c053855d01c617d4297907880531ab42dd856b1e5e00a41fd91a91cce45443c28f47127a05141e69257222241a47c6876d0ed21ab4543828b0cd20fec8a8878524ae46a4014916b256a44cc068855d0bb62d3c6138bf7180e309419085490d6a425a95ac1a30bb62d3c5fb8ae1064207d4804516b8bb630a27c6c73f07f616dc8b5816d01c210cc8994f478d5a26a45a88c3518662f545fc8f470642431c543896711e6089c2a088151f1a1452956c5db180d4aa61fd91d907da49960ed81b880531294014526187da0fbc04a8fb4a4bf024c04a83eea4b315ac7a6525781960354102942aa4970fec7da8037243f066482b521987f644740cc83fb223a41b40ca816ea41f034c2fc51d78bb62eca8cec321059d3ed61b28367006d00a67318028953708140dd476587de0fb404a871f241d00a68eb8a9b07f646a48a887650f0a1e043b68fb50b0a3cbc09c85bb00523c7c8ce8f478d5a184c7a380911e8146763568727150e0d34113921e8053161409c919d0d5a0fec01481a920ae0d343919219150d00a62c281390d5a144c7a0802928b62a1c1a69219844e4862923c42108d5475e8eb8585028a04e47338a9b07f646a435691510f0a1e042dd873f233a45ac82b834d0e462a1c1139219243f0dcc41888fd0ea2176c68152199dd20dcc41687a50bb6360c5d98d2b24271524860516b832a06a40b6916b0a2547660dc81bd020208128ebc56b22a246d63c085ba9e833d0428951b18a2639a6082855c9ccf0fec1af842f0e8244741f581951cce0aec30a94231cd241048eb4e67885e0d7c1f5906d01ca0c4477e85a70bf12a6e7318a9a9ab30c8421f4a9b87f635647338585027205140a591f120da2a6a8a9c305057542460f191529ccf15ac8ec8d5987f635642c291d10272052c54dd09107f646a435691510f0a1e046ca8bbb15362a5c6458d0b06423d1c1a78a8706e2089c41688190f4a0b4c86080991ccd356638e91b307f646d42b587250e4242448d4836b0d5a45445438781044e44646ca8bbb1ab2) (ReplayFast.packedGroup 6 0x37448d8947130e26444ce89bd151e05641908f9085670acc115834d0e4a056c4b789811aaa08c48eb4d5586de20b445b93ed0926161409c931a930308ac159896f06b2056c77242b382b60acc2d891d702b608ac1a6835905661c942d88ee506ce0d944c04a7787f610843b291b326961de24c0c2310bb629ec53b8f2f006e127c2c28139285e0dca159c15b04560acc8eb815b130a26046a7c71f0c190ace0ad82b304560d7c1ac83650e4a00a41fd82310bb635546a78c811e5e095c59a9459079a41d26aac22b0e4a056c1a6860704624094462835f06b20d9401483fb033a175c26d9345053a0a7c545814b079a095c1fd8a85033a0fbc3b6876108621c942eb93090e3e0f3c566860d0a062a3c0368e309517161428081bc856708ac1ac871f02b6271c4e185db0c1a30aa115c22b06d60acc0ad80291516364c6aa856b1f621cbc8368c869aab08ac1598a8b177208c40ad8d93243235543968f83190d44662b58ff6951744642b58a8b04560acc9b8906d16ca1cbc1a78ff79f863fdc8aa53719516181c11592838462433c846d08d0c4d4466545822b0566181c42d9119173e2ea4925921916c9492e2b08d8ca23308ac1188a8b0c0e0acc90c91e7219d2a5e3a187270b9f18642e74a8b8566056c1158497977608c4836943119150c8e2b791d0859f06741f6422b8566225c1fd909302b608ac6188a8b223108ae1fd92830ad63dec3038a970566492c5a88bf9134e26ac571906d17aa1cbc86388f311f223ec47e88f511661e943d3885f209230cc60483210646430437786b9191250a424a8497059e147c11584d5027205440c0528382b616ea925c3fb029a0e141139090a233053494a8384952f0acc0ad8c350566056c1fd814d070a2a5c44b909325290ace2ed82b2a123424431342b3a2320acc1fd91c78ad63dea7c2c3bf1f2d0ace9b882b32232216c92583fb1c06108490c819507d64ddc99882bb238e3e145d751c7853a1e14303928316c636343a7855f11e6508c461873d28422eb435a8079238e2ec2941c2311911492e613860707f6380c3c2842124320fac5e9829d218e23cc45988c328421acc3bc871d0e7a309435a86251852471e24983450b0a068c2364f978f163e5a88cd06d05660fec8499119238e15ac4b7928317062d8c4b08acb0e5e0d3c7a681f522aa4f9409c84090b0a0fac797849f0446492a941c96f21a33e2c62a90d1205d471e88c82b310b6407e9bb91c7175e2d8c303834f1b1a45542af8139203e16128e3d377046232248e34f879f0e4fb28e3d3771f0b3e1463e511985664dc442d8b4f1f1b2fdc5e990c711f223f482487a510be30a47b8c321218217fc222462b916a44bc1ba836f02721c5431585848567176c0ad93711f1a3dc41598c2b1766360411894311f0232027bdc4210e7e471c4ed42b387f6424c0ce911920ae0fc41ef82b29ee33e349b8815b10b636043038d4f14ee2ecc1fd9093281608c47018785084248640ca93a907d6320414e83df26620d3ca2d82bb2506231410a82030d022cd407386b302b21df43bc8f710a761cf47bd863f1af94c6ea1783749f1b41b498d93712816056c954819d1766340c8688f8ca0770d3c81d531ba6e2502c44b83fb2126056c0a583cd27b215ac9d7819d176629dc118873f26364fc29d7c73f275d4f660ad83cd07f64f64a2c81a3033a340c59a8c811a9e50360fa81591ecd502e0ad8c2b10b7067442d53f1834606747f98d0303ea2cd29ecc13902b60fec1f6840910b630ac6818b35283e320242dc3fb07da15b442d53778e5a1cbc635537187f605341c2828f07014bae86291d1893e1612836c3fb20da48642b585a723a14a56126823f083e43142c284830bd71cfc2dd441f847e093401b42b387f606741f8822307da107c9f785eb22520aca941c29d07ce11b418d92eb06dd487e3548514a26715d49da47198d661e1421d8baf12c22d8c38c872f17621d3c47988f91912230c3d2822d28421bb437780fd1021433643087b8a12322dc320502fa09231fa7d7c2c528413e368248d829e573caca104e1391ea0b3a5c2cb850ea1364635485129b1b1cbc7094c898e962e168669028959b1aa4a324a8f8696040c08681ba92270674489835907f6216e9d7877313cd1c6636d8335232e039a306c19d0ada4f642eb8f2f2731056e0ad83fb26e116c61fd819d0ec9056e42d80290e32056c2d88c82877b0ef4a28415b90b600a438c8d05176a361c1fd87871b120c84a0a8d6b281a30b41a78a83150229f42dc8d510ac21cd45478409087e4aac42b8855045208bc419882911ce0e4c1b8860d02b2056c94a4a8f8f02518c8488e568e332a3c7d7885b0e3250346188bb9190e0d3c11894c70cde3632547c85b0e3234245dc83fb0f0e36441908acd281a30c41188a8f0b62321c1a792ab298e10246c68df70dca44cc0ca85b928c52b3642d87191a12216c38c8bb907f61e1c6c88321033a503461882310e6e16c49ec8c8726ee40bc95547198b721c62463c8bb1166217c46c843f26261bba38cc3fb27e23e3438c489787f600c490f47198e324fc40ca9463081216c442d940b112e181c5a88ba9170a2d945cf834f0ac21cd4463889d11ce2164413883508820dc41c981771599225e1fd87870c0e51a46448321087e502442b88591166225c81494290462))))) (q (q (q (ReplayFast.packedGroup 6 0x50c61859404a85f10a421380e6a48f0fd4923541f8d2e374433354158122025c2894455a70e1154286540b82d20eca9f8c3b104f20eda9f6ce3d1d294f6669585db1a6929fe04980910196035453f53af84d608929ccc7eb0f5d19863308726a64317442eb932103c6039a7cdcfb51f35384e2558e12a6ef15b42b891409f373e6c01b530581a24c129b8c1d722814d2e1b19140a66b076c0db5261806e066493045758aea124297dc74725f50e861d08726859b0a84166531ba9823824a628dcca52b15b42eb81ab0b094a0e2528514a4970b1421f5219894615bc2c25215a39e0b1495751e7812602541f851d78eba06fa81fc097207d471e71e91c69357066c4d551c78ae650d28cfc30506161a5a8cec3050571465615083d2a277077c0b75119808a3882868c215057d424e1ac8380a0eb077c096816ca0db07848a0503f890200da428c6c711a22142817c11702bd407e19f82ec9fef0c3c1604eb39d662d6a7fac3b3075e07940b7482b90560dba0c9c1930372076409b4fb98b1e38520c2c1851c113ec60cb85d29f3705140cc92a89f1b1d1471e87269f0700ec03e4f8188fe39aa7bdc3b31dcb04c43934eb397e20a846234e958e8e3a520a1c143006d39ae1ad835d006d384e20284a31c2538f61b08e3c87330e643934e3d86c600da501c0691405384e0a68d4e951f2a3c8ec4d558336175a6a7c147070a0d6c01b4c718e8e15dc1b1872698c320a48ca4abf816214423e4c06b0f912af60b5936a825704a4095872695531f9c0de4a9b86c60eba547c1dd03712a2e1a8834f189529fe10281b694ef083c71e49ab8af6174a4d4c6a50562101c058824b05d5269e1188ff4921f243c1b74981846218ac40b82cc912f1c94797819d112d251e00c8956922706742eb479d8dd61e72473cbc70462310a44bc72526124e642eb485b844e0a6a38cc47f09911836303867e8b7f14e490a45b191f61d422b4c49300f1125e35a8e6a856747742aa429f979608c4624422b8e6a08aa119c3cb08e108ae303946683df0fec219819507d9056e3ac8f9a805307bc014822b14fe2a0c0ad8d8b04661c941a6835906be30b424b8c82846707bc1158029046630b45da815b1b160fec8248d89053e15ac8368f7b19063414397834f05650a7e115802903de0a7c90c8c82853f07bc115802910b635ac6a8856102b6362c39690491b1208cc6168d87176a0d3c8aa874f1e0604e447a8d850e7a29dc8ce8d0484670fec0a6838503de08ac014889714fe2a0c0ad9294845707bc014822b0bb635dc014815b03de08ac6ce83fb0ada06742eb8a8b029a30e4547885a845708cc2ed829f06be0d641a68725045607bc014896f209e15a482544979e5e1cbc24b42338bb60a7c1af8359069a1c94119822b03de00a42d8904f14da29a49bb8f2f092d0a7e11981ef0052216c2ed829f18f23e040f7885b0052176c14f921918f10a7e11983fb238e08ac0f780290466216c39785db205a35e43a788f3118607bc01483fb084229dc1f5873d053a399c6ba4233845607bc0148233053e0d7c1ac834d0e4a413c82585db0ad33cbc3978a6d14d2125e7da849f207d0a7e836802903de08cc89d829f045600a40f782332096176c824872f069e33ec6bc82b38642455486381391c250a7e11981ef0052413c44b83fb212608cc0f7815b0052176c1fd814d070a29a494a4233845607bc01483fb0ada067442d9309223a175c1a6871f151604e41198371106223f430690c713c108ce2b6891307f6067488e815b079a25bc4a3885a845700a40f7815b20de00a40f7815b15522ab46a7885a83df056c115835906be0acc0f78c311b262ee47c58c8683df07bc38c84970c0e0acc115835f069a4a0c5b28ba90e5e492c88c8b9e83df08ac1ac82b30e32125c1af8365069a1c940f78c610b0a3cbc24f89a883df2f543978c211356269c5a8860717f21d3c47988f911fa230c47387a510be41242df85670ad230cc33f93450642430435b86b9053e322422280fb15c608cc0f787988e33125c159822b06be0d3439283fb033a25bc2eb91e7151604e48aa822b06be0d641fd819d0eca056c1e6896f128d125e0ad82b304560d6424b8c3485670acc115835f13021c6454785db18fa3e2c5d74a8f86be0d3439283fb033a175c545813922aa1cb4397896f18e11c66159815b1f720acc0ad8abd157e1c641154981856608ac1ac93f904560d6415989b713761c661b383650e4a0fec0ce85d71516052c8cf42b384560d7c38f834d0e4a0acc4c08a8f15361c646aa4c6187f61e142108765034638c238cc60707f60f3c3c284210eca46cc3bc8093032a17d43598c610bb61c62718c46d052a11aa630c231204a3d442ed88db205e3acc6304d5593022a6c54782b304560d7c1ac842113b61acc2ed902d1852301c7598bd327ce431a54dc96f13012a3e4c082b3045625bc547835f069a1c942ed90d116c61cbc7fb498184561c7c4c085b114ef1e1453b498193020acc115835f1536176c80f4a9b93020acc1158a8f86be0d6499a85db1f192606115834d0e4a0fec0ce89e70bae136c545813913020dc441688c1268a0a741f7876d0ec20fec392819d13ce175c2f993090e3e183428180cd15352606115835f06b2056c1e6894787f61c940ce89e706ce0d7c2f9817526120d6438f860d2092) (q (ReplayFast.packedGroup 6 0x4ee09d85df24d104ee00c813b270a274a09dc1f7148617ec78f81f7019a036c102858b1486444472c85e10bc60064039806d027616442c781531c16526c0bc8eff0b06407401f94d9079a07cc09e80f51e2e3a3450b413d80e601b470580dd004e01fc3d687af0fd246043dd818d24623efc80281a905723ac4161809a827707dc06680db040a01cc0378f6b0b1216340368ddf1ece290c8888e590b1600640318593228a216442a87e5042205fc09e813b08fa01fc3d6918104c2099405e84b5277511f6037821100da377c0398f6b00c602dc05980f504c23d9440282870f223d8423e836d1139164e2048f210b75162e039807100de3d8c2c78ffc86a704e49bc41f78032290c06d80cd00de01b480783531286246c490872d21924e140f988f311e208144948925105222540fb9157239e24bc02381410fa21f5c8c387b300fa38444748df2881b103421f4353a01e006452180db019a01cc038806f00da018c484835313e624549c281f31472081439c8a1703ea04e42c18e8d1ede384480090272042475407a858b02a6164c01f8475104e08449dd43539212290c0f890c90e5a23cc41f83530c7a10043c291b30ec21dec4e486b10812252c4d892af0bb6061c15089d70baa13bc4f4463da01e290c06d80cd079a273c102863c86a723cc4148a430032036c066807300e201b49c281f3040a24c409c858322ae27dc48581f503ee0dc41ba8e112002409c810835308ea4c3a484ca43201e036c066807300e201bc0368063138624244c390c90e5a4e140f988f111f623f44c88205131622b442f81f512623c5c2208f6f0c02384480090270b060bd407a840f0b16054c28d902123da084401f92ba929f185c558493180de52ac4988f0502f63bc2498c17902fa3dba39cca4301b603340378205147252ac0fa8f0502f23dba1c8c71f0e3a06744f383fb268d07c6a5781f1072224a44c887490e521d044e783cd069e4524a6f4391933a0e44521894f1262178439c494f8e821ca4521894f0e9e23f442f874903e201c403681f5088a0c6c1e694df0272216c74c499d94860e442fd899d00321d044e9499d87221ca43a788fd10be110400c85df0e3a102c4f389fa929f0e442ef8a430e3a1d044c390c711e620fc39f899d0bc226844a7840b13ce262a4a7c9e71316174c49dc355289d07de47e885f11f622b40fb860101fa1112497c1170aca165a2cecfa32972393a1c8c74903e20e443a083cd0b3a537c39cc73f125d16761c887410e5204e439f899d0b3a27521c8c74107221ce231ec1f520310e463948a430e9207c43a788f110660f3406680db040a1c7c039873d129e246c494893b124218f41a7876f0ee6455409c93ab124a102c1c8909d0c7e42624a7c73d0e521d243a788f1112a20cc479882900320f3438f806f2936529c09c894f0c7a47543b78773137a27244f2c19d13c30fec1f649bd869e056489383731f4a0e542b189618a5208248e6494f80de2644a0689868e73161c0f880cd01b608143a480df00de17e439e8741079a18f44c394b11f4518f6039807100de01b47d190ad20ca393c80c858b02f624ec31e89208b6320fc4d841f183e252bc39c80df01b616c42fc87290e7a1d043a788f311661e142008761129e2794358894b0d5a27841189392929f10043c287610ede1ca439e874f11e620a438f871d12c2175c4898187137a1ac44a78f8b0d5a281a4dec83f0e364d5414e869d0d62006435689571f160a8454f49618802136c2e686a91c0625848ea81390a0606f24b0ca0f141516c639494af148607c439e87410e9e23cc41f87850e3a26f44b085d10ba6435c26d86a9030e16c43be84091362282c4e48a0f94263bbc50786a50d42253c7c58a0692c310043a087850bb61d844eb834f0d461ab43588a7114d2505c4b049bd8f0a1cf41fa84211b721df406f80dd288e1a2c373907b005126c61a883d48c7b18f46c645b181be037434486e683e3290ca5787390e3a267439e8785136207c42ef85e11342174486b84db0d5226f477784ef136d07c639c94af0e7a26742d881f1132d16c63a089870e5252c42cd88990b6152c60ac891aa38703cc0fc91c300f952be39b8a508e7352bc39c8a50a95f1d0c00c8a490e8e396400c872913a60d3ca579149126d52be2498019094a01e452254ad8f164b12a54c73f00e601bc2b985ed0b6d4f9e9f3874ca9471c8c38d83b2a93f0d4444e549d90520d4489b889ca837389c31f8e48a61f00f4a0d930ea7774eec03f54978b1e4c92a49c78328d90e461aa840b07215246a108227053a0b929abc3f926ad5236357823b0c712ac63528ab0a9170c44a1194849c77010471d4e378a3638da716c1cd1c5951ee0bb947aa48f1e14923548181624c7272fc6b11cbd3bce3488ef2950f1ab4543418b87f2062a96cc6a325b1395e3c08e56a1270fdc849425f80d2097a0a8c06702a1462e033918a9b5b019c6d651a18c7e50648d08266a39b18fc8e6801aa8f70714817547989aa00fc03e547790121ecc03d800704c54c960bd8e3709a6440c46f8015000a4c9270ac08b1c293a3674691d4a37b450405391bc8ecb1084236833d0ec9395e39b8777062e395aa35c04f21d951a639e86e50ef1519e35986eca8b7100c865545988061d829b3c2270c591b6636c9366a8a3139c2e8543588d2) (ReplayFast.packedGroup 6 0x39b40ec916eaa63161c2c78e8724da4de4878516f820e05bc4f481732896007c737838906160c5c188831521be39e473e8e771cea3a1407e820f22dd54be2c380e30a7e3a1c2c78e6d02de007c877552d81ee01faa95c2f51cf954a673c82931cf5549e26984cf1b4e49b473f507b8f0641eaa92c2c5064d548e1cf8e7a8e73134c39c55218a6e1232a8fc39b1cf5547687c8e80aa3701a43e79169110e005c27146c387c6034c16c830f05aa1e6c1a5867b0dbe1ba43618e889223023448855199cee545e9cf8e6eaa03017c0e081c9038e07140e18e871cfa39b473785310b4e01bc049812d0bf24ea43b985cb074a43eca805515aa225432a89c0170035544607e830109a637222c9c5210a363a0c74280970b25543e27c8e7ea0af0bcc03491690f9a53bc8b08207041e229473982c31cee1b1416c939d224a19ec1f19056aa1b369c146c28d1cf5542e1fd81be8e73146c39c82f70dd6146c364487da55239ea39cc87d11121ce2a83ce7905ee03f42698dc91cea541ca84c2791cf5541e73c84d30a3603f4739803d00fe1edc4498738aa0b0a0c73d52a9838254147389255025e04b473781cd1cfa113c93a80d1255210e2a82c1c320ea39baa81c7751d1154062418036a9ff006c74054fd853239eaa7cc63f08ea14a425f543b8c9e50eaa7bc78301ce1b6497b85310e194a8e2b592a2a9eb16a42cf8726a38303cc8e054f18b6a1c9aa73c573141953962448584a50f00fc94354df8f064072a6ec2f50c794a1e07b9287130d536629588aea9af261c33e888b10fe137a97ac1cb22061fbc3fc815f25ea0632a68c86d1b5a533e00a84b696cb2f545b28231190553160ee8204a987042ca35500f8bbe403a806c56b201950e600e802d04ae52dca1c54bd8d5a52f2a60d0c7226a42faa19c091012a50caa5ec4a5282952de00e802d296d50e62039438a97710140a689cca973024404a923ca96f0cec12b54b38eba495a8f3c3f523cd48e601c92391dfd28061fb8a00a873024404a94389e6705e479954b181b2035498485b90bf14d26356912a9e030d7c8f3498fa962263a353c6a71e01263e4c79348a963108419b895ea6f7035c06a895f08714d26048809526f6257c1ff833726921d6c174537b812a024c91a534987fe4d22926c095012649324c7c09501260efc4c7923587ea0fba1fbc09501260fdc9bd48ed91da48d471254af806a00cc1b453838d564e0a11dc4a504762a1a838c73d20e152ae3ac8f66a9371cb47e15491893e13ac98e5475812a025c95b46158c2a090c5434f0b894a060ca40852d28ea3c2ca3cc24b150d51d6252818301620fe43578a85033a06ec0ee910b2371513e2f682e6980b307c2a48c04a86b045c0e9815e82c3045c0b054318e2a0dbaa06c08127db48e42c85171a2e218929f3c2f304c54f7600b8262a7771eec6e553ab8a3615429a3c1d1205d4cae07b9478a5db17d497b52bb82da00c413a40c981fa0322951d4710b6d4a761a8926985420f6292ec6090d6a4972923c42127ba3c846fb83f50f0a50d492352418c2e1b7434b5223853a1a1426d9480918f0c84463521187461c9a900c5a321f1123624685c909ed47362c281391d7d46663c283ff084a4d228c8d423057544ee19086ef087e277e35989dea24f08c44c550c9855a443284ec6b31545423e07a91fca11b4fb401b50278a7e50c2810c6dd1ef1407639f85f70ef54016032900497d72d545f582a1187d4016033806b1bd940062fe81fc9ffb10f417a91989fdb1d7c0dd4fbf806a00b4013802107f6425a192c32523f93dbe7bc92c71bed3dae08b81c525393d9623b84df28ea126a7b1c6f910f13d8628f87389eab20143dd880a9e0b0eec9764dc98a52372277fc0eb00fd3bc6373853f0ef53ac618882c09d3f14bc265483da17e102c41e4e998f0a50bc3bd44239426108ca364e11a7ce1bca705caad130a08c44e34db9823e057a54fc401037529c6a1182b894d318dc4a54a41a8464492192d201064928e623c85210971287601c807c87ab0d541ea4a1796b247545bd4a1383ce05ca507c08d01163a7a319c6331295032617b80c89023082c1628810941700d401983690905281e0bb8e7a93ef417c1c6909893e747640ec81b893d304b489d49d7820e08124eac17302e2033c00f90ec939f14d424384cc939300444e1c01722d10e4e3508392937b14ac36549a1809a0a6a4cec12502e126460f281729317262c387908c9317423c3a649878a32154a4a5c05f04ad250e1fb8384926305349d0492f8d464e32494c6ed1fda18921dec35707791b467aa86d10d2924561fe8914924b20c48e7491b8772452a48ac3b925d9242e30388b711825244313490987fe0cfc3c5846c91d3017c81f485b8bda4c7a42ac5c51f9920de15a82ab00511f960eb8093021e464239cc0fd244518f603292108bc7195c87145b180760464079818d273201f22c9c10b00da07a492045918a4211e425b458d8232070c0c6458b857a0ae411186948b13115c2258760896b074c951447d9b964cac47443938c221a5a132c5b110ad0846367869683e30c6c42d413b803228fc09d85bb1cb2535c0ac878103e2403c2ef877b0812290c2f0873500320d3c1c98835106e20fc42c8a410ada174c0c389b113f646cc8a28a1c83ef1aac88541f38f0a435a09ec0f500fd))) (q (ReplayFast.packedGroup 6 0x364487049758eea39f23e2d16d103d07060e08e870f8a369c8c18e8101c6033c8768023254907063e28da714063a149e991831d02541473a81c101c6033c28e93f521da39cc01184c70c7625d498b47c58f8a280c74293d323063a04a828e7501c6135473f90e3266e36ec31d86510b0e16ac7438e891cda493c8fd830104d2385473e81e11cdd1f165018e850f8a1464741851d1d0e460c9008e808f8b1f146d38a031d0a4f4c90389752a0a39d40e080cf27ea39cc98bd4ef2a514bd601190ec92eb280c74293d323063a04a828e7501c6023c04580bd1d0639bc24381df03c239b473e8269122f161c26247c5a9b239c45018e8527a6541473a87c50116000c0068e6f03be07847368e7d02f6245c98b47c5a9b239c45018e8527a6481ca828e75038225d43e28e8705fe39f40f281e12afe39b473793bf01064bd43d954d994063a149e992072a0a39d40e094fd03ae076c6d38e6f1cfa022c17f87c4a7a703dca8f52078c76460c7408a0301c6131c9c393d2a307280c74294d91cda076473880fb0a36077c737808b0382541473a806903ca39f417f88af1112079c74385fd2306481c6d35183aa0a39d40348a031d0a536473681d91ce203ec28d81df1cde022c0e081e51cfa0bfc8d288072346033c8c190ed0712014c4ea8e7f0b0e560e26792c0a9b3280c742851b2a0a39d403481c129b239c407d95830b1e3a1c0f481e31cfa39bc9df82ff071a022c8d2918b100e05ec6d39183aa0a39d406793f52305561614c8a06ab07280c74294d91ce2146c07d93252a3d53665018e850a36541473a94fd03ae07740ed8da71cde3a1c73e80f70b1e23da927c527249e3a028c1c7011ce5280ea8f95051cea01a40e091831cfa076c0f281e103d255fc7388e6d1cde4efc74380f30116280c740924f29b2440c46f8e7b0b0e0a542a58e791cfe0bcc01f88dca9b3460c73e81e91d0e55fc0f081db1ce203cc5018e81249e39bc04595051cea01a40e087b323fa39cca6c87caa49f14ac2918e89249e3a0aa6cd5051cea0bccac14a03a30639f40f08e6f0116076c73880f303d23a1c0f28e6d277e55fca828e750382149c2c781231406440c73c87b323fa56228c1d1832ab9493e2438460a307460c73681d91ce203cc0ef8e6f0116079c74380e3019e1574a828e7505fe01a40e086e90dee240474494d91039460e07180cf230647ec9278e88a307541473a838d05fe561c8c18e7101e637149779584ab130a2c73955878fc245b4a828e75071a0704787870101ea56167399583851639e2abfc1db03ca39c40bd8e6caafb1bf42ae5577a8460b024bad5051cea07040f381e903ba39b44ba8e7ca5ab0b0427b83cf25a925d64ba8e70aaeb03d4a8fd4fd1b4d460e0ec81d71cda460c73753ddaa3e39f28fdd57b00ca47ec73881d903ae07740ed8e6d1cde3a1c73e95051cf639d4abb82952aea55f28fdce7b23f60a0c73a51fb81c655ec0bd8e6d1cf61d64abf8e8101e6070403281e51cfa0c0c0ef8e6f0116469440391a323f64f74ac0c5870b754f769ee84beaaff16ac99b94e5098947ee31d863f23f63a02abec3030116070407187cf11ee23442c3858f0d923a0431d84caaaf714a429585251d023a1c9008e82aaf3163c25e557781c6033c37482951cf21bac2ae8e84aabf557c6d3557581ea39e2ab9c2f72ac155c68fe8e72aadf09f473d556d81ee18f2246d3c5091955ae29e84ccaad307940ba5567807a5502ab2c2f5060639e474481110a66489a385c10d0e15558e28c847709bd558613f8e78aabf0a0473d555d9cf2556e14a8e7aaab30f440c851e39d121bac28f80fd0c760bbc072858723c639b403381d104d239d41868e77283a555e45286c884d30744033838d297e46948df8807002609a2a5fc00d001e52fa887c6eb01fa0bbc189830f1cea39dca8a8e73119a443ca9251e38986478aaaac08d041e5222aa9c2ef060e0c2473a8e7d041e0e34a2fc2690fbe517aaa8ce890a5214ac740954f8b463a1aaa6c58f2a971dd47434ee5825e3b92aa4c1111d0a146428d851d0a3e3a0c7408e871d12121c2d99164aa8f05ec938c16d1cd90a9617882c5064a49c415255318b0e163ca9851e98a3a47a2aa2c51f1d09550e16086a522150c9e3758326a5bb4b7473d55419cf609e473954f98cf60b02146c28d1ce55066a0c94f92a7f543c741553d8026098aa9dc06d0212039aa9cc1c705ea22baa9bc8791ec61bdc08954dd811a0bec8d2522f85e60be473c922f1ced4ede9f093ab8a36146428f8e811d063a2432889cea753121c86e532389064eda1cfce7b073e39b295dc1e702dd45be10482f30a3601ac07e80d30a7e14e47438e83011e45bc73881c90bfa22bc44493ab099e02fc73f516f811e146c035952722de21c48d1916d234a09840e981cf071239b49918e6e8e73549c0358e7901fa00f403f87ad10d2460439c8e7505e60824a8882611d120e2429f85391d0e3a0ca08859103a6073c2c38e6d275239ba39cd5271cf203f401e807f0f5a21a428b87390c76541c744853f0a723a1c741808f0b22161c2c78e6d257627a41d38e6f1cfa0734a6e5535858a39da39cd2171d0614e439c8e88aa67041c9f08da72a4e00f4a96553182ea39b22c9c5270b263a1a8b7c4790a42164425c916f1d1218fca97c2851ce945be2c3952f2a62) (q (ReplayFast.packedGroup 6 0x145c1978e7500d21f2c3f787cf110e1e6c74491a52346034c08a801f00623a0c44182c1079e3894743853b0a623a04742863f242e270e8768da691073a0c28b808b017a01a43e788870cf6208c2e28e870a763a0423c84de9047145c270479b8a2e0454018853d0a7e14e47408e871d06171471284790f3516d61978e7500d204b4737808b025e02f408a80310812073444188cf10461fbc2da85170a7a14fc29c87cf1d023a1c74188870b8a389423c83d12396138a2dac8230fde220c467812d1cde0734204832f1cea022c098812f017a00c42da863b26163a0452a8e771d2a270c33d86911d0e3a0c29385c52a3529560e680bd022a00cc10783d1122223340c88521100a16f474191ab09ee19ec15449c39d2a1a3c91745b5805600940e080e710461fbc44188cf025a39bc0e68409065e39d4098812f022a00cc01889c30b6a29547418a771d2a43dc73b85bd2ab1295601988830b6a233c0968e6f039a0cbc73a812f026200ac01281c101ce270c41187ef081204540188a551d2a39dc1e885c303212956034867b0ede1c9c3478a548b6b220c467812d1cde022c05e81cd065e39d40348033025e04c401580250382039c4e187cf110e208c3f78409022a00c474393bf1d06171471283d11cee3a54347867b0e4e138c23c8e810b6a55aa9dfce6f024229de034867b0d22295653b8e769387270c74385270a463a04741956b277e53c24e1c9c31d02146c7428a550a423a0a52ac55b2905270e2d9956a9047220c467812d1cde07341978e7500d2022c098812f017a00cc3e58a551d0e208c28d85191d023a0c2d9930b139d208e019812f0262220c0968e6f039a022c05e832f1cea01a446787cb005600940e0851701ce29547438823101210240188e8527c2490c7388e79087a0cac37489c31d02148474194830c76233473b86911d29520e37393dd8d1a48be3b7872694ab149c74089c3a61651c2467c0250056070407493d301ce14cc7424883825a39bc0e68409065e39d409780bd022a0094015803103823a244e180e927a6039c742852f0a6214b47408e871d0618fc2e28a55119e220c4de88ff239719ec74a8e7694ab4f4c74285311d0e14b474185c50fde06324e1ce89025a39bc0e6832f1cea01a404580bd245e4f748d291a314aa161c2d58e810c7e270c25f4a55825a39bc04580bd039a0cbc73a806927ba1f34452803314aa3a1c8e5863f09923a028e5c0bd137a19ec8e54a55a7ba00cc9748e8114260cbc73a863f025a39bc04580bd039a29529eec12f025a14ac29485251d0e3a047419115139d48be39e922ea39704b473781cd08120cbc73a812f017a00c48e5522f8c763a240968e6f039a10241978e75026204bc05e80310e4e185c8e5ce951cee24447e7c12f025a00cc295851f0a523a1c7428e81222a437274ac2c129060aea197d523065d1fc61428da70ccb09fca83465d8cba1994393479b89c619861e794f8865f04c40978031065e09d232dd4052a0d0cbe0e081730e86193439340bd85de0cbc32d8e89006202f433086dd04e9198605e956f1cf20bd49ee465baae602f21f9c3e71cdd0f763519328865f02f419795731d110cbe05e82ef022a00c419785330a7a14fc29c8e851d023a1c74183dd04ea0e241ef83f31cda163c25a91050b210fce01880bd05de0f7413a812d02620eac1d38e7d2916472a1efc4d32a3d0f76371832f817a0bbc012802b00620704073832f058239dc1788e790ca60d1c373432f80560bbc01281c101ce02f4019801f00623ed4197833d04ea1b9c1a3842f2a5639e219ec65b0cc10cbe019802b004a007c7da83cf017a0bbc08a8031026215ec09a8e6d09ee39bc741832f0c76198c740833d11da552a19ed48307be0fca197c275085e52147e740bd816e0bbc08a8033003e00940158031038239d418082ff05e60be47448e7d1cf239dc9178e85017a387ca9d8e711b4e0cf41e78fb507ce0f7473787f105761e6c1978e730eea1b9c01e8e870bfa3a54098857b1cda13dc0bd8e8323fa4e647124e95818e4c2c74084d31ca51fc673a82ff1cfa0c04744954b1cea0be473b83011d121a44741867b05fe39f419e83e71cde0f3c06381150b8a38943f8888709c10cf673a82f31cf2070401582ef017a54ec6d382ff1cfa009470f8e7101ce48bc74282f91cee0c0474480c7016e00cc01882c1224a1a3c19e843906c63a543ba94d90dba3a1c098956b1cda525c74040bd9cea0c0474485391d0614f474084790a7e3a1c17c8e7705e639e417f8e7d018202f4177811500621b7c15d82c105aa0f3c1f38e731cde082471287ed0f2a00f4a8f522f86023a240e08533245d53663b8868f0e4d47263bb871b0d29117e28e85df038208341ce91c91cde05cc09785770b0e16ac2d68e810e4e134c22f8e830b8a1644437945f914617a222fd1c9006607041ce8173041a117c73c93bf1d120c0413e8e74a77f14e4346941288bf0bdc1788e8908be39da98bc1d525520e7473e51e9839247a2952c03f1ca5481e180858f0c7e517a8fdc51f0a5214947428e811d06025c472484b9ce207141c480e9019639e40e0807502f6044c73d839b1cfa559421e841910961ec413c9570a3970bec73b51838a3e0c0c8d243a186c604c41d050e18616472a6d6cdad096d280e959848708fe143c959847f090e) (ReplayFast.packedGroup 6 0x39b422d838d1cfa1fbc1c48e891022415c37f808b0876545a408c4630caa192c744845b071200cc00f8025005600c40e086eb1d0a43742bb8e970872550c52046ffaaea415c195800f0dfe20823f7c309061e39e473b95751221057e0af8da708b601a473687ef1cfa0e34a9747ef82be369c28b8033004a00ac0e087ef01ce0c5caa88e8921ba55123f7c10b14063a1428e8e8682bf145c231845b071201a47368033003e009401580310382057c0bd957b1cf639c47448e070cbe196473a838d1cfa0c5c22780e708723a5c9db415f8172031428b84630c7601a473680bd022a00cc262858702be440ca3b8e750cc655ec74447df871a25d23e5c91702bd1f1e73e93c71ced13360348e6d004a00ac0e084cc8cbb440c3d98080899b4b1c0888e7d244e0e3473a44638066131c22d838900d239b405e8115003e00c407280d30a2e14ec29a852f04ea3a1c7418e851cea074c04793d3071a39f473d846310da43b493a8da702f639c2231c0330b0e132222dc0691cda02f408a803308b6145c29d85350a5e3a1c7418e8503a6023c9e991bf0b0e132422d853b1d0e01a4736851703a614bc74293d3017a14d4741808f00ce1f348b6863b0cae099c73a445b803e1f1c742845b21be369a22dc4cd1cf21f1c7428033098a15dc2c384c700d239b408a81c10b463a1c0e98165220619740bd8e7b1ce24f848dc855d08b6118c962465daaea18ec0348e6d017a51dc73a865d0cc604cc7448e6f0a563852266c7c71d0a00cc262802500560704266811121c255423e3c033098a553c9e98033098e18ec26285770b0e01a473680bd022a074c28e91bf011652fc7378e7502661972330c66100fd1b2e09e8661800e0982266c0691cda045401984cd060e0c241828e751cfa39dc26284c70b0e18eca2b85b58fbe207a266c0691cda02f408a8033004a00ac0e080e72a7603a40868da71ce205ec0e2918b011639bc09981352201108eab78e74865f1fb4403820f04df0e341304069865e01a474483111cee03441858e79062e39f473d812d1cde0f44aba81c1051e39cc408843b087a08147384069865e01a473c8305060e39dc73a826f100a108c31d88cc884709bc402832f00d239e41838e75060a39dc10794ff065e01a473c812d061204bc35980e50066133488a934284df04b4737832f00d239e41848e7d060a39dc1e883071cea083c21180e5017a045401991ab0fd60aa40c8867b0cfa16f427b8e8280d316d474080691cea0cbc072803304de16ac26645b580d239d4a7e8da700ca04b4737832f062639f41868e772aea04542948e3e80d355d42da8e870a5601a2146d5750c7e53bc1464069884601a40968e6f011602f48d291a30f9a45b40e086611d0218fc00d918d002e0e2425f858702e5198619780e5038216ac95e45b5806616d428f85291d0a3a042d990dc8b6b55d4211812d1cde022c05e832f01ca00cc0e085b51d0218fc8c68389252d16d62d984c488470cbc07280d1025a39bc098812f0066009401581c1039e070c0e68e871ce239f487a94fd1c3e0c4c7448da71cf239d42da8e812a223a142ae85a723721c14211432f825a39bc098812f00661f1c4e18e81065e073c74385b58b6629da197c02b004a07043e380e70cc239c49f088831d121c2c73c86eb0a3e03a42da8e7d065e39d40968e6f0116295482b466191063a247e7812d1cde070c52a86611d06220c744802b004a07043e380e701d20cbc73a8069011602f408a803300621f2c3e687ef114a24443658e770cf64b5252ac9c31d021984741863b0b56273a4e1c6611d06220c744802b004a07043e380e701d216d473e832f1cea01a40968e6f011604c405e80330c7e14a48e58e7103861f344e188a5024219ec365466191063a24015802503821f1c07380e90b6a39f41978e7500d204b4737808b017a0454018852514aa3a0431f91cb1ce2070c3e587cd138624443f788a51d0e39dc71286610d95472e07494fd27c23a56a938dc91b4d29563e38131025e00cc52a8a77a1fe133252ac8831d121494015802503821f1c07380e9065e39d4034812d1cde022c09780bd0b0e445474381cf0b8a517c3e549c3811646341c4929891470f3c7124883805600940e087c701ce03a42da8e7d065e39d4034812d1cde022c098812f017a045401980310ee21dd43938e87039e208c7418523282217143e587cd0f9e20743f788a322da221c71285e9079e161c44182c11cee2444918863b07121b9c21c86e908760cd41958e78910719ec30b84e32ad611e474048238d1a04823e3c32f1cea29544418e770a2e01a40968e6f011602f43e38e810a7614d429e8e871d063a240e785c50cfa1f3c44388228f8f29dc742832f1cea29544418e770a2e01a40968e6f011602f44e18e890a7e14e47438e83039e17143e349c3841e145c0968e6f017a007c00d863f101a244443981cf13863a1c23c85371d0529de52a88831cee145c06985b51cfa0cbc73a812d1cde02f4015852f24d614c47408e891d0e18fc0e7891094ab16d473e81c127a63a14a7e8da701ea03cc73c8e7108a646e2441c5b51cfa220c73d839d2551220e28b832f1cea01a40968e6f011602f400f87cb0f9a46943e787ef22da468c443879b1d12220c29a852d1d023a1431f95131387034c46989c2910704b4737808b017a)))) (q (q (ReplayFast.packedGroup 6 0x1f74072811503820cf473885e910da237c50382811b4d17a62c385f88b27006c737815f1d0216f42e688ff1d050cf613e8313062a0394068828d1d0e006c73781c1033608144ed85f884fb0a34743801b1cde04d409980691cda02f408a803109c609f42c98e89067a0cbc13a8389237e16d60e889748b27164c1428da702be1994740427d8b26057c740827d0fe23a2213ec0691cda16d40ab85930a820a3474384e3003639bc09a813302be3a0403380bd004a00ac01881c1067a0cbc29f8275115e039c3d687750e824fc41d88e7304fa0a04a9981128b6b557c0af8e8100d239b42c38593051a3a1c27180bd022a00c42f485b5038a07447388e7d0eea196c069828d1d0e006c7378135026600c40e087730e4e193413a8aa30409196e0af8e810eea3a24012802b0cb517a61468e87003639bc0e0808f1d0614dc2e685f88b6b019c8c587cf23f20e24439800904ea18ec4694593851a3a1c271801b1cde057c74080691cda019c05e802500560704742932f0a6239c407381c50216369c0bd85930b0e17e42de85cd29da3a0a2c9c15f1d0201a473680bd022a21b43e4808f09a254fa271c0250056070407493d301ce14c474244b5a73e1e14a20428d851a0a4ea828e74851b0a3473c815f1d020a4c744863f096a01a473681c10b26138c3e58389071a4b7473e44b582be3a040348e6d022a0c141848e771cfa0e342da84b48b27006c0cc8e6e89c7057c74082931d1218fc0348e6d03a6163c05e819085270a3473c80691cda074c0af8e810b1e006c73780bd022a070418588cf065e46fc1498389071a39c473e8453033210e2197c01b1cde00cc018808d011e39dc1978e8285270a3473c830b119e01a473681d302be3a042c780bd022a21b40bd8a070526369a146c28d2a3d118e3488eb088b718fc0c8428daaea01a473681d302be3a042c7801b1cde02f40198031032218fc744828d011a023c73b8e8306220cbe29c86910582067c27b428d80d239b405e81d31cf6057c740858f003639bc0998115038221b48df817b07120e3473887591cfa113c1e6831708720a3c4a14191a682272425f401b8322006c74495051cea01a473681cb0116057c74080bd022a009401581c10616233c14680e72a7604340888da71ce23a140bd851b1f72462c3ef8e86851b006c74480691cda072c045815f1d02019c05e85170a7214fc29987cf1d063a1c74288730519064600d8e8900d239b40e5808b02be3a0403380bd1cf255d419787cf10e6064429c853f0a663a0c7438e85051b11e42c783df096d064673c957500d239b40e580bd0116019c19787cf114e47b48d595051cea0a3473d838d1cfa0e240c8801b1d121dd4743845b1cee541473a820f02be3a040348e6d0b1e006c74481cb017a00cc0e0876b0bd216f42e28e8309ee19ec34482a9079e10e4223876088b7057c74080691cda006c7448e79051a541473a838d1cfa1dd4743858f2aea072c05e808b00ce0cbc3e788a7006617a42de85c51d061a4427b432f80d239b4a828e75051a0e3473e801b1d12057c3618e80851b39e40c895051cea057c74080691cda009401581c1051a39f419785170a36164c07393e11b4e2354738432f9cf20a3473e957500363a240348e6d0396022c0af8e81017a0454aa691be851b0644aba801b1d12541473a80691cda072c045815f1d02019c05e803103820a348f688f708b6118c3f5887f0b0e163c73b83cf1d0e1e6c160867b0d223a0c23c870709c50a360af8e8100d239b4012802b0382145c28d80e71d0a042c9f08da71b8a39c20c8d57500363a24a828e7500d239b40e5815f1d0202f408a803301ca0c5c1888e7d1cee0f44197845b032214842de8e830dc213da00dd5051cea01a473681cb02be3a0405e863f0a52006c1468e792aea20841c687ef1cf90a3600d80e502be3a04a828e750c7e01a473681cb022a070418283091cee39f4107955307a20e34903858711de3a1c40287eb0e0e064200dc15f1d02541473a863f00d239b408a802500560704408801b01d24f4caba87cb01ce3a1473c838d0a6214b473e8e7b1d0e3a0c226928f11d9006e0af8e810a52541473a863f00d239b40e5808b00ce02f43e687cf22da21cc41088831cf20a3400d8da7002e001c25f815911b9220e0348e6d2a0a39d473d815f1d0214a40e580bd0116019c3e6916d0c7e0a1ca3e8e729043057c740852900d239b40e580bd0116541473a863f231920460af8e810a52541473a863f00d239b40e5808b017a0e248c687cb82be3a040348e6d022a009401581c101d24f4c0738e850a6214b47438e2f1d051bfe29885f88d87149caa5446380d239b404581cb022a02f4033917e88b701a4736808b0396045405e806723d5057e231815f0cae39d20afc0691cda00cc0af81d325663a1a0afc0330056009400f80691cda116c1c68e7d017a118c31d815f0fde0e240e08e7b0dfe39e422684391f6a239474293d300ce244473b939f1cde04dc045857722d21f3410488a51ce61b0c26246ff80d239b422d8e7b071a39f4a7e8da708c618ec05e8115006655d437f853d1022113c738817b28ee440c3e5481188c61bfc32c865f0a7a02f40af863b00d239b422d838d1cfa1fbc1c48033003e00940158031038210e474b84c48dff02f4aba815f08c618ec4888e7700d2) (q (ReplayFast.packedGroup 6 0x5bc73681d31d0e49bc37486c8826b006c0e08007800e04d422d44ad8c7e12b222dc45b0a42182c741445b82be3a14aae95051cea0bccaba845b0959182e0af8e8529fa369c30584d12a1d182e0af8e852aba541473a82f329fa369caba8dc90959001e0af8e85000e12b61538e88800f001c31d94fd1b4e5574a828e751cda057c74282f32aea07046e4852908b60064488858f1cee3a1c29890eb278e20ea003ce6d2aba541473a82f329fa369caba8065095a3a2431f852908b625dc8b4918d115e001c0ac8978895b057c1538e8482bf12b4aae95051cea0bcca7e8da72aea0704a88815f09a6146c744860b1cee025418880e700de39b432d890d0cc3019445791a50c7a48843d68807000e020c0ac82608cb707443308e7c8c17541473a94fd1b4e5574a888e89095a057c3058e7d062e196c3308e6d25ca024c73781cf2a9519860e9954a8cb7541473a820f011a146ca7e8da709a65574179957500ca006c0e088af234a48843d688070b0e020c13081590ca5182ea828e75041e023428d94fd1b4e134caae82f32aea019400d81c10c16469491088070b0e09841c6865382de39b2305c51b29fa369c269955d2a0a39d4179801b0382074473685e904c220348c087ad027a00240b7858725fd17a60e88e6d071221f2195c2f7237210ec19586b509bd16d673d931703a639b22d6c4d32a591696aa38e708b270bdc8d244e387120f7e1c69270864b146c267927e82bf3a0473a815f1ce6138c74495112a3d057e179806b27a6145c00d81c12a2a3a2429c853f1d063a1c047847907be057c3e688af234a45b43d691a3096e54c41c486612a19057e00d81c103a639b4a7e815f1b4e1644438887322da1edc192866089c70bcc18d85391d0614fc74383df011e4f4c28b80e5038245bc6d3803d0e7218f4266c1c91ce10e7e0bd839e867b4b84743432f81d201fa192c38902d90c363088638854f556c73c8e7b051a0a0c73a828f0216369c739803d05e603441838e712aea1bdc299801b03821d6418683991d020c9419e863b00fe1b9c33c87ad0cf61844407832f054e39b473b91852a6e122e0478e828733194487184610dce19e424586a10c710cf63ac82f32aea006c0e083250c7612cc37386790c220cbc736817b230a47f400685a4865f05bc0b685a10b5a0e62192c20905e655d400d81c104c646043d691fd02f6551c736839d02de39f42c381c703210c3600d924f1d0e00948f88e6c860f043c146c6f704fb14cc2ae416588fe11820afc01b038204d62c3816e818f450473740bd8392504205cc11121c100967388da702f600944ba80b9018a01c4034cf0f1ce9009603481c1004a0c2c9214069803600b400e802f012e3a0c2908e810ca251ca012ce711b4e39e401285170382039c0348e750eea212c73e843d1b4e05ec05c80c72a1239cc3298325217a54d2034cdc512e9009618a83171cea371473e401b8066057c740801b1cde04cc09a80250a2e14a429385211d123a1c74185cd27ba13da012c01b1cde01a473680bd022a009401581c1051a3a1c183816504fa3a24197853f01ce0c3474293e12492042c7388e791b4e05ec305430d82ca0a34743827d1d120cbc271830702be3a040348e6d017a04541868e71038a4c9443695851b4d0c360af8e812a4e09f4744828d1d0e53f46d380691cda02f4033830702ca138c19785b5244109f60b2828d1d0e009400d8e6f061a39e49248e8502be3a0413e8e750c7e138c18380691cda02f40c881c51ce253f474a430d82be3a0413e8e750c7e0a34743816509c60c1c0348e6d017a00940158191038a39c4a7e932f1b4e54447424165860e09f473a815f1d0201a473680bd02ca0c34744863f04d239f4184830f1cf239dc88788cd1d0a2034439941882cb0394183827d1cea0a34743815f1d0201a47368115016a4f4caba8e851cf21334185830502ca3a2473b87e10c7e1f12186c30704fa39d40348e6d017a045418b83111cfa39dc0e8838d24750c1e13e8e75051a3a1c0af8e810382161c18393d32aea138c7428e7901ca133418583050bf23a2473b863f103e3c442c9430782be3a040348e6d0b0e09f473a828d1d0e006c737802500560c1c0e281d11ce239f4a7e87751b4e3a24186932f1d0a544473c940508a651ba186c0e5033643c2183c27d1cea057c74083071cfa0c34184830f062e39e473b8e89011a083c8a8430d867a0cbc1868e88867b01a4736833d02b20e241838e7d02be3a0403380bd234a1ec42f4827d1cea006c73780691cda019c05e8031122245a473b820907ce4e749cf8e7327fe0b0c21d91631cf117a625980832a3d0cf61838e7d051a3a1c19e9502860f057c74080691cda09f473a8067017a0e34183833d1d120cbc8d287b1100e17a425987010cc2543473945e9817a09f48c68e74867b09f473a815f1d0202f431f918d061b057c740827d1cea18fc359828d1d0e006c7378033011a023c4bb8e771d0614dc2e684f70d263bda183c27d1cea0a34743801b1cde057c740803301ca0c1c046808f1cee3a0c18885cd09ee3a24349863f1dee25da183c27d1cea01a47368067017a469440383071d120c449188e76860f057c74080bd0c7e099a13ec28d1d0e09f41868e77062a3a2404680bd060e39e4aba80691cda019c1898e7d03a21f3c4438593234a) (ReplayFast.packedGroup 6 0x70446e95471ce239ec13c80c31ce504f6a7e8da7007e04f2006c0171cfa00247368007019a006c046808f0006003c73b8e83001a39cc10a88e91cfe04f43d6918104de542473a413d800e03a4a7e8da700360704107807b27c21692006c08f1d0600340048e6d1cfa001c09e8e712a0a39d41c687011012460488187ad28ae54cc2c3951c827b53f46d38003001239b40bd9318802f005c14940c3800e034c061413582ba45dc8fe40c7801239b40e8800729fa369c74293e1022239c473c843d2381030ea9985e31d01005e0048e6d1cfa074400380e929fa369c7878389001239b473e81d1000e03a406994fd1b4e05ec73893e1021a39e400b80c31cfe4cdc74084d30cc2000c00791750279030e01f820f09aa18f43d6800f2302098200bd4fd1b4e001c0048e6d02f639c412c8e7d03a203a400d81c10b0e1d1c47b8269076e39bc31d872506be450400b85a326fd005ea7e8da7000e4f840048e6d01d23a049b584d30cc217342454009800e03a4a7e8da700ca006c0e0845b0b0e0024088810d1d0a39c400b886904ce030caa3839f1cf639d41ce85ab1cfa3a040e382ff09a626ca061c0c7026a39d4061828705fe10bc73e4287826a39d400b9181018e0e249188e77000e0024061845b0e8e099c0868e7101d253f46d3806525de0984739800f050e22bc4dc81c307e5099e00395490011030e09a8e75002e46040638389246239dc45080070012043473881111d0a116c2c380e929fa369c9ff8e7325de1c04aa480c3060239f474487751d0e06462fe85e6826b548c063c0090846116c195801710d2001c004810d1ce20444742845b0b0e03a4a7e8da70036134c28d8e230b2212f47448e830c763d8c73b82f90f92072419e40178012108c3d680070012043473881111d0a116c2c394fd1b4e16ac2d38e811d0e146c0e4813505fe39ec22f8e7c8013116c1958e7904ce39d4179845b0b0e00243d688692302031c0c884ad04c6005c25d419188b6161c00487ad10d2031c73c82671cea0bcca7e80072302006c74281130a3612dc00b826107124952063c0090f5a39e41338e7505e6116c2c394fd1b4e134c74284ad0b4e031c7434009803607040b68e7904ce39d422d8587071200242d38e8680130bcca7e8da7000e149c09a81c91ce24f84a9385ad0d96002497f880c826b001c07494fd1b4e01940c884ad1d0a134c09a426780360704a91816c826b488400185ac818f149c434800701d253f46d38065097a12fc269801127c213344574007800e3a0413380c70a7616d474340c7800e3a04aae95051cea099c09a8e6d03a239f40e081cb1cde024c03981d31d0e43d474480c71d0a1bac9e38e7705e655d41ef87b5104a549473d828f1ce5116e00d81c102dd0f7e1ef80c71d0a001c74094fd1b4e083c99b8e7e87bf099c0038e8107be39b40e9954e87bf001c195c5ab1d010a9e446855084cf031c7428267000e3a04039955d2a0a39d417994fd1b4e55d400d81c1054e39dc1958e7f007e1354107863d0f5a023c00791811d06098429a8389278e0f7c73e432b800e3a0423f82a71cee02540638e85000e3a04039955d03820cac26393c701ce131473e831123c50cae0638e8504ce001c740955d2a0a39d4aba853d0a6a3a2474186eb011e0cac264863b09c6415c73e432baaba541473a82f32aea53f46d3806504ce001c74085351d06023c3e788d1018e3a1429e8e890dd6458416180e5054e39dc363867b0b3e16a48c842a7818e3a1413380071d025574a828e7505e653f46d3957500ca0234488941d234a18ec45287b1041e39fc23f938728e23a0c744867d0dd61b1a107c03f09aa54b2063c2a7000e3a04297807329fa369caae95051cea55d40e0832b0bd24f1c73b80c70c76439473f803f041e22043d8880700f6057c918420f800e3a0429780c70c76131c239845b1d063a240e08073065617a49e38e770cfa099c26f40c788b63a0c74480071d0214bc0e08073065617a49e38e770cfa541473a820f04ce5574179801b119a20148d5887f05520f3c27085bd0312031a195c45b1d06023c0038e810a5e099c039955d2a0a39d4179957503820cac48884e30f8d0caeaae95051cea0bccaba845b1d06023ca7e8da700ca099c3e788871d124cf440e80071d0214bc0e0863b21ca131c74f8e7f08e600fc2d588dd1cda05ec1958e7089c7099caae95051cea0bccaba801b0382138c8c645e99cfa07440ea81c71cda3a1c73892b9107649ba22dc0071d024e1c31d9505000e3a04aae845b1cfa099c73a82f32aea43e42c382690b5639b222dc0071d02121c297826700e65574a828e752aea07049e38e7721ba4e1c31d95550b56480473681d31d0d099e28b80071d0201cc0e0957b1d12099c743851d0a463a147419193270e1b5c2ae4267aaf63a240038e810b46055e3289400826b001c740801b038251fa003c01b038204d40628006826b006c0e08157071249c409a81570bd239f40e081c51ce249cc73d415f8712006c0e0815524e1055e09a815f1d0a53f46d3955d2aea541473a82f3095a0a9c744878f09a239fc133815723424f0a0abc01b0382161c0ab865284cf541473a815f1d0a12b4a7e8da72aba0bcc13391810f5a20344688873026a55d41538e890f1e134473f801b03824bbc03d8e730012540425f8e710b0e))) (q (ReplayFast.packedGroup 6 0xc323e7c5ed29cd1f2e3d2882c8f93146c2a947c7846222cc41494310c4d1f16a10944511891ed60df81b707f64dda19ac3350f1600923cdc5a713d11e3e0a5858323c91ce628d93248b6305f42d847298b4e284a387c351121d1b66a1794df0db11b5e37187768da71e142358469204e1de22cac7310b2a191a365c0731f010036292800c8d934c0426246c78d9e2a8a361d2810ef5199665681f51939198e29193da8cc316b428d94ca8cb7016c02b81bc8caf0a8473346538d9e190639f87830ef1182e6028c168bd31a8ca7945e7806a0ae415f83110365178e27792da8b6b011407693d08b4b0f9c3ab45938d4a0ac41fc82ea8a6b1b3c3bc44e38da64afa270c4031a9d1136253858487a70ff448a805b1235046e3968d470e5e31dc3958d6d089a0f4c3348d6b28da1d74388870f0ea242444798227116620a478286251842124c08d837087a70f4c5d4872b1ada1cbc63b86691ad61c3c8938c2106ae0eec848822706fd0f4e3fe844d0e5e31dc5518cf909c630843958d6d0cd235ac2178cbf1316089c388840909c20f4c14e843f063602c417144e1889a1cbc63b8aa319f2138c610842f197e1024420883f225e215c8ea8441027212ee0f6939488b7101c0dc444d8d66113422d86e50dc61b546b88d6f0a6a13843ad875d0f0a33e425d86408a6b29943978c7714861c443878437084a039c67c853506360c845d486691ad602a42718c211f8a089c171829d1dc61a0229ac72f18ee109467c840927f61bba270c44d08b61b546b88d6f0e5e31dc359870f09c214d437788d911861a0414e8a29197e0a84a2d8ba88a6b1ca42718ba90a6a0c8467c44e38806091c78244e188b61b9422686d51ae2299452186e30e5a351c80e80e71ade1acc3888c2109c633e449986ed0dde150418d8321175202a43348d6b09c21ac417182ed07f23bcc28844e38e5a351c80e872f18ee138c320453587fa0d5c48a83b923a611a2271ca651486039c38788c10d020a749cb8cbf05424ec45d444e1844e3f12266c48109ed12ee3d286ef06360c845d4890b0cd235aa256c75f236d122e1fd83ea88bf24cc376445b8e5635b2226c72b0dba35b2211c0970a6e500a1f9cfa11e7605e472643df83c64ee21d7c1e322810e7e1af934a871f0cf47cb8678867b1e247d6827f08d10cae2f683179722176c5c7430181120bc41639160854b18144944293822243aa143d25b06dd09be35a86ec84d31abc31c42678d660e4a131c40526bd097e202871f0e3a05342c2838509264d9a0e0c6a505621a6a0b1c0370c3e0adc0afc4ef25bd04f69758036818f033483c810f11d21442062c6a30d6200a2061c0ad094e144a05dc6b1157d020e391871b075d01de18b940680d303e42c94025880211b200dc1e12669005e07d92e680270ff448d400d88ee4f52004c059207d001e27483dc800b0a4c73d800505e60a5473c4005800e003400d8e81000a4f849d5851d2a9d001600694fd004a001c08980171d0639c400d8e81001239b46d380131cea00143d69187230243e49c385870c7654f446f4017801239b4a7e85250a46005a002ce71002639d40048e6d29fa369c0bd8025000e044c034800d00363a04074807b027a001473f90e50a9618ec2c394772206237a009d541001239b4a7e8da702f6009473c8069000e03a406881c123fa1eb43da880f104a01dc73b8907002639f203bc069001a006c74086572179009600680c5001239b400380e901a253f46d381c1022204348fd8e851ce23a2428e802502f63a1c73a87751e1e39f2034c00d071201a473a80770a3a3a1c00d8e810b464eaa03bc0091cda001ca7e8da71d0a4f840888e7111aa39e2034c38900363a0406280091cda001c07494fd1b4e542473980251d0a4f84738817b23fa1eb48c381630b0e463a012c01b1d02147428f8e871d12198c9d3401b801239b400394fd0a3614a42938e8527c2005e74480251d0d003600682928027082c152400d801a002473694fd1b4e006c3d987f91cf6004c21d844f1ce207148e04013a9fa369c0e080771ce6082400380e901a2003400d87ad230209841c48069101e004c73c82a51cee098c0048e6d002e4e7c12f81cb1cdd01a60048e6d00ee39cc104801b0f5a46041308e7b001a001c07494fd1b4e01940bd815f1ce222bc2278068803701dc739820929fa369c01e800d001239b400380e901a601ec03f817b1cf639c49f0810d041e16b473c8e7f1d02006c99b847f21c6161c2cf863b220252249e794be80ef0a3c73d4069811a022c0078e771cde0e3c130401b800e002473681c51ce24f840e98e8729fa369c26a8dbb1cfd005e0048e6d000e03a4a7e8da7011a022c05d8e771cde0e3c8bc4013801a0024736800701d253f46d3810d1ce207148bc8e7b07121134009808d01165462009c0091cda001c0868e71038a044474280e901a653f46d38065115e23743d68005007e020c4368e7f09a6161c99b8e80801b0024736800701d253f46d38e7d03a2003473c810d1ce205ec0349561001b001c07494fd1b4e01940048e6d1cfa074400691a5100e1f7445787f30f5a005c069813d1cfe006c73a838d1e1e4634365826f018e18ec03b80130b5a515c74085872521006ea7e8da72ace005c0048e6d1cfa0744a7e8da700ca001c074800d115e1eb409e8e7f0036) (q (ReplayFast.packedGroup 6 0x17f405e44bd8a5212f2716c5190aa2477404d4849a18a16123f5d2fb2119063e0e68e2d07a221243f5818e9cef3e6421e8f909ceb15ec2bc80369ce7147c37585569ce30434229834a9cdf1d3447988c310220b143404e6d8e564972717c1c10a722ac2618c611186138962c6939919f1388e352861f055e1a5a703cf331c89380e1fc82b12479276620189d89bf315ec09b4dc5940e4ccc98a4dbd812a36f26dcc08b243502f628c80fb017a48a26d3c0cf01c615726b7c779204e1dea67cc03b01e605f403d4cbf811a0bc48d24c4782221572622ca0f245a164261fc3bb274130e6392856f0ae2107c1314c31849609a2613c227239d3086157861f275d30763648666913f061c13245618ac2178444f42258c3e0892607c5db15c13016205914497ff38f401b861f28790996132844097db04e449e4bdb82d204da5abc23d049200da1eac40b07a923567e98fbb1f963d6c46a8df885f717b43ff873f0ef60784361418585fe0bec829404ba022404c7048ff3202e061423a804b0cc12ba638f87252aed2afe2fa93e294ef04bcab4490f8dba4f123d3c1c3121d106608787a683ab075420c4a558fc223422d8c1c30b6128a62939578943b10048cb46d18d3e1b42499c0e11265283e29094e8865704441954a078a36560a29ac7830a69280e0ec91b893930efc8cc4633843218ca4e1c0eb143926ee01c8efe84231a7c10849298d5624a24dbc73f25d926ce0448a0e8343077c0d0497987f649824bac5732641250e1b18f7a92771cb47d44933884e4cc2494c3ff203d246e1b09072922f11fca7243df8b9a0f7a488c05b228d243e07681fa920f072c6dc48cf87f6101c8ce441986061062441c3110d224d4a43ec1d51ee521c6a6d90aa903f052c0a285ce888730c44708c47119e3074396874b0bb6309c47988b3120e31143c192c50ada220c0d585850926129461c86250c0a21c44708c47119e307440f8bff0e5a1d2c47e885f120e31143c18409181e1aa447c88bf10fa26dc4dd93e508862f6c18d8741086e10d4a7b855b0ce61c3461c86b30daa3ca461f48cf90fa2384623881f17fe20244838c450e7e1e0c467487d9862207c43e8bfe92170c7c35e86ee920f2ba44838c1d11c2311c618881f17fe07d43a888f911f61e944568c0f0a9218042ef94530dda10243599342920f2384ac048ff8636150437948e18f02238247bc6ab21b123864708677188923be2eb81ad0a21238661890db16ae207c5ff8ae903ea303c2a4940e91a34d6401448339cc61b9a40fc81f188e53846228c310bb6309c2008c0f271a15240628bed11a22364470883f115a20cc30085df1e424e14366840912762f6a468c81f188e1cdc3c294e1188a26dc4dd86ed0d661ddc3bc83cb0be22374a174833903e311c2008737136e26ec0f6883307961b4a419c9b70812109c214842517b60f540c393cb2671207e840856d103d172e392871d2366172c701481f91a230743968c310f0a5384622874b080223cc47c88f111f61d8441f87a5106622b40628bed103e152460748e5877e1b4a40fc7851862538462286ed0de61acc18d88e50bbe18040f68025103e2ba2472caa317b61e143be84090842174c49d8bec903f234460e8409084a207a3b2c78507ea1d92468cc3111a21d0c9fc87850b72311c4b785730bda174c5f6877b270a061c2048bdb218e23cc41f83d491a3234401480c5221523462dc8c4729c230fc8ac88f110661cac4db89bb17da23445ed835511ca23dc204943f11dd23de39f8785119f30c4467877a91df1e1420084270852113c47786e7285e4ce4a2780a723be41b2477c73f0bea1ddc29e88ed8ad616da472c73f0f0a100461889b713761b4c213842911ba039ca2a93f891bb1004469c343040611c2369c7850da523466189385119f17b49fc48cd810618e245cc2151d61221e2f892f691071ffc8d6487d83ea2ba2438c83b187d212e0c385d6905f04e470d4821880e4e0a139c2730449207e5ed881d86aa44f2408d3e90e99203e09c88b8901b183c543480988124d8a3d3c53300ed17be395807909264564479949d11e1165e11894c686e7189c4f6837288f7406c7d2817b1ca10e5635684eb0942144a195c5332af90606277875b0d361a6439087690ba105fe2f78fb0829f0cac0a68b4d0272053c5b08ac923aa20bc3d38827112a20cc1a789590b722e344ce873502b244f41ca84091e42177c0ac87350eb205fc0c0859b0b2e3ddc079847b0aca4c3a3f7d4af26010cae0a68b4d029e2d841a781390fde2dfc1b8882f0f4e2b2440484091e420cac5c6815902fe07d45c84809869e20223f7cb6f12b6255c1e59246871f0adc112437386a20dca0a7c14f029a2d34337873b025604e43f78b950e760f0c40691d506e22dbc1a6842f071e0ec2406c3c30c0a2b2441688bf101a37dc1c786b3075a096432287310b722e32406c82910ae10242128b7f228a2e42403cf952725053e0a68b4d078619d40a7813915922dfc4038409085e2dbc1a88809a7be2e42403c7230e760ec4092838fa3e23c820a7c13915921c8c337838f16de475441787a7084a1cec1d88fad029e09fc8cd817e871f1c8c1fa841d071d20167fc8f7f02f6389a3fec29b0fe30c4c13a43bd880a0ef23f7c67517251b4e369877a8fc31a8ca3247df88421b4c8d9430d8d42) (ReplayFast.packedGroup 6 0x1b2a4f9c9e913e51b2e3658405029a30e42c285bb0e7e4d0c48b90e782ca16da48bd07513e51b2e202814d22a2439c61c8c3f0d8610e406880e5029a161420285bb23b2081483a91d70b6e016448b86cb220145a66098fa71819307639087251839256e893895aa2c7161439384930c06189445d88b7106223e43a88cb51826473c8b0c231173545460f092648db326dc36c51478bb6348a885c3432215212e26d884a90931e0c9c44019803221226dec0191b79397600c8e5c9d1300647444e75803239d274bc0191d2d1fae00c87ea97ff00645ff49118032244261cc019187135be00c8d6e96af00645ab481f8032207a20cc01908311b4e00c86d28fbf00643ef433380320cca3c7c0190f1d138600c84e08847006421145cf8032173a54bc019152d0cd600c833489c7006427146d980321b62891c0192325002600c8008a22b006499148e9803223a205cc019017101de00c8076827b006409e5111803253da7c6c0191f19443e00c936ca217006491f4e9980323a627b7c0191edd425e00c9096a1eb0064a1747e580321f924bcc01912f125d600c89749f3700647cd503f803240fa872c019238d39ae00c8e6a9c2700647094d4f8032353a71ec0191c79225e00c8896883f006420f4fb580323ed284ac01921291afe00c86bea1c300649be50df803248aa862c0192809423600c93c6a10300649f54e1f8032387a839c0192675415e00c9338a04f00649975023803243d2073c01901cd00de00c8036a03f00648624fcf8f0229524a3d4292052124c11389469f9718749884f99a23a27a41d84ab1871a2ac2492c9251175087e10f8f748bc71aa436784ef0bc617a42c5871b1e5b0c3c29a4f1fa1f2199a787c1870ffd3bfe3e388d89dcb08c41b94e598cde34ba722c43f1c0f0a7418d908a91cb1d0447245dd831a1fa42ee4dc988021e1a557c78321b529461608eb1061e1de2526c7831dfd291630b941e9487100449749fb8d623cb24fbc40b255527be35188aa9037206c81448e58032109447249d3903222dc85d8627053a180c34b49978d62255e05882ea929f0a8485d49478306520406e81111e95206e40d88ba8d3b185c36e869c92831cf436e91db115524ae8cf81030695248635184ef0eea1a62486c56d155d23d646c8f52833f2b741188b1a82c7006454e819f02c5125e35282b103024d3a22cc727071b0064931438b8dba253a1a2c3df0d290bfe55c93751ea5099e351944682ab0a7413341438d46435a09ac6a50ec1037e30b86dd0d2e1d6ca2040cda6e206fa039c6ad0a2901c607a813480df00640a4814280db04940b740639dca05ba00cc0cd13de0062013c609092d006652880cd004e0cdc03183c5077e116400c89471cb2274c7c58f0e80c7294401380cd068a0c6c03189411256532437988db11ea1d2c397948f1241018e00c8027019a294419b895700c6114c22494a7029a265c35691271489018e528807100de01b41d689d30e5e018c7cc905b1c8a381c1c58179029a455472c406394a201bc03883ad13a61cbc01380cd068a293406f8c47063601cc03680631f3a3dfc6f48fa105fe03dc6e4881080c7290c0378071075a274c2dd8587121a009c0668345149a037c623807300da018c4fb8155071a2014713906308ca03dc2a39221082a29544fd4a6988ea126209dc47512c1009e0668027003229441df83c513a604ec72c872f0ad60d3c8a48019019a0efc4e983c51cb2161453484a501ba29147c5894694d3033400c83bf13a60f1478f8e58804f01c40368fcb14a216ec2b58fcf05360334013858514d2403e3c290da9f9f161424980cd07fa0e1c1138013049e00644e98a450e5e4fca7e5ca51003204e4038806d0536089c7e589d3218e23cc4148f0d029a39627e5d48f019928fe0a68a3e9f73382472785fd1c993eb69c480289f531ad47a9421387f6084a7cac6e70eed3e0628d84b69ef700e47294f0f8d5a291251fc2630e4a16121e4c6af21b103360668a3f14a20f247874a4b848e098a51fc0191ee628fca548a4b14853dce2c391ac9ec707d43004f338816492c85f4f118e563c42794c6b508853c7e1138f509e231ad44084eeda2aa292609c823a83e30c6c06ec40701621ac417640b5816a01f206dc605286d033606e849310123c7c72c80cd14a20064a5081f101b6274a463c58f202520260a684050b0a1c941c041f180e201bc40483ac81bb3bb4037806d01ba160c72394fb22210376037806d2636444206dc72f0e9e23cc414807100da0d3c1b781f11e2d033606694950e7601bc03883b3069a00643c086750cde29144cb8a49298e08c486d8956819b19bc33a86770f023c7c06e80cd00e201b400c92fd13a6292452288c705360d2c9ac80da9e1f16e409d40db8f021cdc06d900f0d85231e1139393117620c47b48e59048e231c4a34f058a82384277fc6ab28b13bde30b86dd1ded3bce15b83f09d4f01748914a718e4e0fa45384e9787ea108492f87de9d2b408c3164e89a85e1b4a743c6950d360c445384e85861e2ba2741d313087d3a0639489911e411ade35b85450dd939fe21b94de8db31b64a1786409cfb07a4a204e7b9b0e0a846634e5d8126397240dc81b059939e678384389b5b53440088dac873f049c2e6839e891702240478ea6873f0e7c24591408a531bac07e94d6817b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc1008a4307963a242f880cd277a1c9c337912c878f0f1c7be8725156916de12f83cb06150e6608b803b00fe05e43e943178e6e1e147bc8e991cc61b7c37182ff225a1f9a185c25f12aa15fc2f5830b04be0c5c54f8955029a05140a58785201e4a242dd85630bda513ca2a93850ef641d421383990b6d0bfe17f877a862f17ac18b446d884a4dec87a431784be25540d185bb0ffe0534101830b028a10043c287610d46160c18b85f524de143c04b90f71da63a241df94ae8617097c4aa857f08021e1405381af035202440a681450b761cfc18b85f70bea415c87a8779061611b218bc73f0f0a4e143bd8317085245ea4aac4010f0a1d8435189cd12aa16142dd850b09fe1cfc0de81bf10b6080c1009371277a1c9c89686d701ce43d4a3446d78e7e17d436b495588021e143b0856d0ae203342858dc6819b03340de4921880223922b1d06d203a450218bc7850b6e2afc72194f51d3200b41b442ff946241b212fc2ff1f9e097a167cd2f1a65097e17f82cf04be00a469985db121a34a212fc2ff059e0c5c6728ce916fe449c12f8bf2862f0bfc1678029121a00a42b193d904be0c5a2b1cd3d16362e4c696832103ea3c5c395872f0e5a34dc6328d1f0c2e410212fc75111e622cc1ac825f04c6089c848860312ae1c9a167c2ff059e3394674875111e622cc4a3892119cd0b3e17f82cf1a8a2c7c1898c111a6607d42b18c67085e084c69745639ea21cbc11381f11e2d0ef624f8036859f0bfc1de856307f64d644908955112e2a143b682ce92ab4f644c587511a4e089c47c8493125b03743d288ff91fe060a490c38b0cf123867b4913f044e04e43654665892644dc6c6456387f634f4696856318ca0d7c21782cf228d158e1a790c71ea21cbc8aa854f91fa089c09c885f0d950ef617f83bd0626304c3a888f3116602c44a384430b260e2c1139168877b302c189c35914950bfe1de83130e6e248417f8bf319c634ec5bf8c9d06a228842ed8ce10ada3cbc2b1941719cd0bfe49083bd06261cdc3c082ff149e32cc6088d3306a2436c5cc82310bb634a42b68f2f0ac63f146a042ff86260ef4490866505fe0d4469d873711c2176c49681f50b72153a496c92d15922c5c190856d13023cbc15085631639153e18983bd124234ec17f866506a223842ed866f06260ef4490866505fe0d4469d8737181a15b49848f2f2512158c4198d390ada2e545c6895912aa053c5cb85850a9e1ad4249875f054a48742a084db11dd30365c785971a4923865c88231298e39622b2c2a10d6a399c78a8f528ac72a7427786a303360e3474342ff877a24846048add03ea34ec5a6831322ee0bfc3378c0c85ff2ae442b88b30642538c17f88e309261ad42a0911f11c1153e1a894c7046a08b439886b50c0a16145478493030e0a94795917104ca151c2a782a30ac61594207879890673de472b8833146134ee52383128ccb1e0457c8be3195a19942ed8cab0ada436c5b78d3984622ae4315c62b10b1291e3c090da92430c4c58d8ce5077a302c69681f5195e291c2ed8d230ada34ec65787370f02176c86d8d2317260bfc55c86b310ae37dc41f840914824abc49082a11a71291e0fa8f21081209940c386cd228d0ef6189814d077a10145238a8f0eae3df6a5d8405029a3cbc8e88e6b271d291e39b87811e424544361495b881607d48a1881c86270c4c5298a4724ae52ec4cd840712b534be2ed8d2893df13bc4f74313a2fe46141898d2f0ada4f643ab856d062e101c54781391ef934be8c285eb062645fc69781450272160c2dd85ed22ea45e2697c585092616ec2f693d90b7617b439f83171a5e349c203861722da1c9a8c2cc39062645fc0a68585092610142dd916d0bda3d341318603044e18a445b88f90ea24f628bfc3131a5a16ec2f69146a2db2a3c2dd81e30bda4ef28b1c187081209927bed1771d7e32ac2ed8cac862f1d4447991770f8e0c5a365d3951efa0372189c3130e821b2c2dd856b22da458c09c81450b0645d48bc81450ad63cbc189931f09d638f454b8678a2f34f648bb91271d7e2dba8bbd2ad181145d620380b1030652046d3852d2372157462381bb01a20374845914121f61f3c16051638ad63cbc8e88e3d0e4e180c2c2849322c618942039395016222c445b81bd237623e40c381d70ea2081465a8c13021a0d441ec829d211534be03c8d2f0bb634928b6ccaf1a7a34ec6728d2d1636302c3a881f506a223f4774885f044e2ae422281f11725458686991670efd439e10e829a9a63176c6954d278ea223cc45994291a62176c6934c3fa2c2304a4cbc407132d282e10e82750fe20c543bf43138bd60c4c4abc56b0b750c4e1898583062605140a586cb141600dca11821d122216ec33c89570eba1ddc61f877a92af19e406f85bb12ae1dec3bf875b0dc619442db907522f6504c6d3850c92af0f3433c8c3f0eee1d6c4ab916d0872033c1a590e6a2db034418490e7a8d60a6a61fc76b0ca21b0c0f285b69417052c0a294af260216ec2db8a971f9645ec07080e303ca1b9c3bf43138d960f342c285bb0e7e282c8b683130eba1ddc361877b03ca439a189c5bb0e7e161461f917522a210e40688313061202fc14d517582ca1dfa8b7c10921d945b687d805f04ae00dc2039395016230fca3781bd0266440261fc9170b6e16ea365c14d187e) (q (ReplayFast.packedGroup 6 0x28041fe82638da61e1436b87df11a611b2037c56b04c60fdc1ac900d20e218640378e1d051e424a131c56b0e7a098a149d1d10291098ea5d814d0b0a127c0a4856b029a16142498405122e52ec3a888f3116620fc149862d044e0d6c1314293829a1614a5d835b029a52ec1318483083e0a4c4c0818720960e0c1aa8c3e8707331c2ed8cc086b70d6c037844d1cd50de62b5900d20e20e0c30c806e86bb0d6c1ae8379089a474401b4c3f87b20f5461f4ce7886610c48404ce5869a41c2671d3ef17d109561aa9268848b053451f858504aa0912658c0e10bf132be29885331cf10b9e2fb82e6989f1cbc3958c8c870f473c7b48c4c87031714712424d8e5632ba11fc7211e8e443a0a4c149049a08fc1c0437f888608c47a891cf189d0526202837f070e05247354381880a01bc735838090fb14ac43e4caf8e5a1cbc6374c9d880e06644bc81bd221a06e4052845728de4382638c33b18d3092c06e4245848a407a632c6f5142e110c6008c1317dd31166cd8c91178233546098d10987f2e1c68782a11949304e15094c0981b049495d4c0baad64ba43bb4bd180ae016c0df4ba18bda4dfa36dc4350db6524a5ccc56f0ae21faa5cbce750ba11fae1288241006d114625087ea888f111c2284b958c2231c25c9c55b0ab2039a5c8d48700312e36359944c96ff1acca494b6f87ea10747c24b1f9aba2e8465d929d183105fe2b9817e8b17162c34c4b1d82d607aa58dc56d0e4d2c56027858495f3407c7c64af1886a039a215c42b085a039a564c40705d52ad623f9164953f3e840bd8e4c92af15b44ab4a9783d2039a510d3850a7e2a8a498c3b91261282e4f483b6842710bc1094981833637e2372c6e50dc6039a4b0cf2f12b3051401b49579fe24a224aac145003123de20e83bf1eb9231e4a18ff48fd738f43f5482b82ee3daa40dc22703e11f9e27a86948fa752ec61c45ef880e4c3222dc1ed08b5178e19b89a11cc911c678f9328857f508c15f4233a6024402025c04b0cee08ca1a2c6cf0d3e194c29a92030e3e1c6c1a283ec86930d2489c423384665384025423388e208cc59045bf8c0a17ba238c4710466012c2df8aaf159116fe56e9127163511c6238804a8b3b16ec29ec73f0bda1dea119c04b0f0611c447b853d04660fec7d642338f0623dc2ce8ce9173630fc6098d35196a473c1a881f50bb620b44158d2b1182102411985e328da350c35985b7854250822cec78311ee16ec2ce85b707120bec7c591768b6f1e0c47b859d0b6e449c3c188f70b3a1cfc5f98c0922ee2f440fa85e310b6513c2f687ff0d521d8422184eb21a61b543bd81a705424a8c1ce90028b6f1e0c5f18cad0462176c7d38cab19621b54a27459d8e7e2dfc5a68b9116de07d42ed859d171d14f602584710f0633946968c0b03ea176c6918a550a7a32bc63287410b7616762f687ff22c61dea29ecce51a7a34b4657852983ea3c8a238c783229d0f1e359944f0b750e66778877886ef15ac54b43178a82519a185c4db05ff0a849a242f9826e113401b429386ee093411f901f003204dc88a425f865a0ce40734233996a33a42058c6884571c9c9d9857d0a19067e3ae877882b71cf436e877e829f07640b9413b840608048788dbd033a48d2025c25f009603263c28a54817b17d4073404b8616097c20087850b7203242c1815b00962a7c05e83df0a1e0a4c11940bd84be0c2c0ad804b153e03240a28a431e4241b433788328097097c18580c9029a10040ad942b13f6052c39b857f2512053c2c1814514861e143b080a70a061424026804b23e216dc238846b1d120c6c3ba853b04fe02f40cf822b100a11ec7248e4702763862115c17b29f640547f990132036201423b8960833f08ac6f68def1bea37846f1847912c1012e064857f0352097c20087850ec2140c2eb830b009a1424053814d02b650ac4fd814b0e6e4a240a785830b72290c7bc8f21270a458474c89910dc614f450583cb08e20c6c02580bd95f22c6c58e819f1035012e2ce80bd00963ee47258dfb0b8a3482025c17b118e012a05ed005045637c46ef8def1bca378c17c80bc845753ec01f87d310ce1edc107807f01e63db20adc0c90616097c4fd87370b06290c20082030402068c0d7815b24de52c42878e6307963a220adcf791cae3c8436685bf08da14cc28740c986161cdc12f84010f0a1d844e680c9037e06e4056850b0a0600642c280310eae0bfa064c25f0f0a0c2c39b83c7080227342dc89fb14861d8421d8203040217ac18b855f0e4215b42b8857d26ee018ca3180cd084a113c8b3846d0a061424026851704560fcc3f391130eea40140ad83991bf638e4728808b039603221ccc0f707323cfc7938f351e721bac943415b82b637b46f38def1bea379423c85288fcf097c1858a4313f616e43c28737078e0c5c2af82010ada518c212844f045610042b880cd009a1d842848503040611b4390806326ee15f42b78f790dc655ac3f3422b96362b7458a8af1163a08ac56447e787e625544ac8e4f1c8e1f9c6e18dd312ae37523f3c0491bf61f9c725495981ee0e6479c8f3d1dea3cdc4abc5c50b1e31124aac15b1b8237ac6f98ddd1bde01243f3c5c51c65056e72080f700fe1ebc431815b0fa7126453484771f6517ae3c284531add0c5e12f830b0802273410187850ec2161428581bd062e) (ReplayFast.packedGroup 6 0x9143e98493235a1d449d1837e85270c4c1498247005246b42b589a10ea223f442f845b06b231145798c8328922d9a1acc75111fa217c47988b320520d645b28ad7168e51245ee445b979e0d6462c43138ce646b42b5829300520c4c3a888f3118622cc123837f20520d645b28ad7168e2f34a2982a108125084359864086ff1f7c82543598ea223cc45987c728522d7424991cc86270a4c1238bcf16be449c3398c588527101c92b8269080e495c12382930ea223f442f88f3105219945eb8af3190607d48258445063602c406e84e1292205145ab4293848e0a4c62f875111e622cc5248c5b128e19a462c4293880e19cc62c86070e9218b48484247848e0d64397874b11e622cc8d6831305260c4c12383590e5e1d2c47e885f11e620fc41491ad08863da489f813915a50df623a86608627091c1ac872f0e9623cc41f837d00de09140a6831307aa3c8c0c3845a86fb091c1ac872f0e9623f442f88f310522382160d12d1e99091e1ac91ad048e0b0468785690e5e1d2c4798829159e110a160cb890e5e1d2c4798829005215a41bf424786fa0d6468d872f0a52091c1228d0e848f01bc68a82470e9623cc45994e30926037416081828a530d642218359235a101c397874b11e620a46848529194e473c2ed822719fe03744cb83f702fe515486f45299a121cbc3a588f31052176c89f882f19fd0df68d683590e5e1d2c47988b3149a2e845f482938ad609140148293167e361c2948cd285271f4ca5d814d080a3cbc149849f06fa353a5f4cba106b215a60378d15048a1f4c2b48d0e9743293439783590e9623f442f88f3107e20a48d68443069e44fc1b7813917422b4e0148ad31eea3ccc49e8cd295a72ee45698c0516f12e862218b891eea19cc6874a4d949a2e82189c7d30626124c669807919b12e86203872f06b21d2c47988290e92110c7b4862d844e19b43164acf97da44fa4d0c029159d0d661ac824513412d2e2a4826e934326841ac8029235a2b3e2b594bd0d5a24f479784a5028a41a488783691e9926861ac840724ae09a2316c3cd1341107e0fa81f108890d661ac841f218e23cc41f88b313b201bc8d687d3092600a4a14862d095a0e0c609840b28a62ed2256c73f174241d43ff441fa35a1cbc037874b11e622cc0a687d3080a245c24994291a0a176c39f8ba119f50e1e3a4867886b30e1c8d684ad0e5e1d2c47e885f11e620fc20f802900960d64316cacf1bb22c021acc62d16ea0e0c1ac8c450fbf1e0c17d462d9826102c8a28bb4883f15ac397874b11e620fc4599429083e00a424987df0b0a04e43168b511bb22f9a316c72f0e9623f442f88f3105207d42ed8f23088a2f945a4832105f61e0c63244ad8e5e1d2c479883f095a2fec5c38d050052176c6528cfb1e1e4a72256c72f0e9623cc4599429092615ac46188290052161409c913f16962fe45f085db05422fdc9a284db10b50e1e1c391ad080e1cbc3a588fd10be23ec45688f3105212b4316866d0096495c6718be915c9338e203925717d230ec616854903ea3d8c79185df19c6413a316c4ad080e1cbc3a588fd10be23cc4148749079a18b492b8be9186e292461d4be9a27e04e4270462d8e5e1d2c479883f067626848458227053a3d4485f904917d112b6397862c817b17dc05e4387a35a34342b5872f0e9623cc41488b31e5e12b4113823d20522fec5178386895b1d2c47988c301ba19b418d804b095a344470885491a0934362b584070e5e1d2c479882911661d241e68f2f1a5e34b452489471a1934be4d09439044e08f48148bfb070f3c341c3813906463e6a696c9471a21268619d86ab134132266488b671f523232256cc890c0e12b47e14d298ad21f4a316c62d0e9534963038d249a4f124c3e9c7d324093496256942884d31294357824b04d25234834861302962562691c607095930fe7b4824f227d292e0fa8c2e949339b47038f1093430b9417690bd13412386470844282e305c40b9812f03252766a5d814d14960d744ec4a019ea21bd4127c22714910916127824486931aa41a4446d884211b207ec0fd1ce5064628e8190891b14dc24648238e42208a39cc0fb1401100e0798738848b100ca5d824486130c247384abf8e7e2afa61cc10f2989122e045848a983b0f8c7424a77874a29da3c7c57f0f1d0cf61e0833c818f029c063430181de0c02477c75f11dd19862698660947f03e4a9c40178392005a0c8c1c90321208e24788229403072480048d3a4be425a013c731004d2026396949c8fbf2b146ec8ad88ccb1d44316c8f3118622cc30cc6072852160681484ad8926089c256450f991e449c5b544e1880e1b2c0588227049208f40de8387033204f2256d223132d107e3a888f3105222cc303866528510f160a694bb078a0a4a201d4bb1c250ff638e8c1c87ef1ac40548e5485830c6c782414785da0bac19682c080df01bc3589433048e051c51f435d8e4a0d720a3c403028e127c2538e6b212a1604270406f8cd201ba1ddc0ad00c101be336806e86fb089c1be8e9486f31574287406fa35a01bc1ab9133077609c439e83b302d20de4048809701960364984855d095a143c2c1914a86f3107c1bc429398720a4a0a4d4bb0292127c404406f80de46b21adc8fd10be23e43d2913a86b31cbc3a588f90f4a304c8608549198d01be037873d078a))) (q (ReplayFast.packedGroup 6 0x394274858b1c631a8c27485330a192dae79891408583403c1604abf9da643b22b1c14b288511b680f845885831e1452a895f08024b343a4862308da080c16091ad0e7e1dec05e84278fa619e2160c46d040608043c28a5512be100493d8623084e43d48d6873f017a2afc16088ec88db11b420087851c6111b63c28a55080249ec3a48623084e10a48d68f0d0dae11b482b8751014e23cc0df88c3027205142b1885b289e136c359860d08863bbc3e3872f16d53c3620092cd0cf13c2e28590589e0b17c4a284ef58e923bc631186789ddf110c3e3915716f10b060b6812f05811b8e2f886e328810b0636b82c09da7042c8ad4e9583664f1415b8036901f475440789b09a9f3a544bc4bc58b7e2f12686cd4f0421339e191856d089a058a054c6a307f20ac42c980af015231940488fb511a6343467386e109d21a62758c593031602bc7da4e95856e234a742c84b268939ce3c18e58871f0d941c74e7188121f62735c2710c41399621b83329cb31a7ca1344718e821b7413884709cab44d48ac418ba6ae3e7c0c54e478c2e3e324c7c69f01c20c3c696433186860cc44c780e689e300bc278438f8c3e0e3a2b4c2210ad1390e4d48f0a84e7186c1394e418c2e243a3b1c75b0ec50d263c58348891b1c8424648238a72208a64ec031193908ae58d822a827714fc09d42f986460be23c7c1450f1d38e60a4928890fb0c0c43e4b9181f647a21cfc1e3073d16d60e185b48d3b16140308b908d1722ac345869c9c673d6478349ed93da5352716ce1909a241123cec2f70f393896a578f5e9c3b4c242b68f8c9c270fec87e4b97a07e2e5a505c35f14160fb2704c0f11c59381e135838e85271c84149858497db1d1c5f64df9803e052c066427386c209ca6fac3b702d216ea54dca9b25760eb26f9c5ed270937c621287410da537be7da80370b063272499c933057937b615b8f9a9bd707b404c91d69bcf17b496843938d9e0e4a1a2c3f508420d121b4c73f0bda15cc8d983689bcb078c0734de39ebe52026f0c4831acd377e20494929bbb51d43704af1886e2bc218cc43506313756067920e9ba71d041db91f10ef5370e9c394710d3111c630b84709acf43ec98340df81be29040ad46e18dc21b7c0734c75a84629423e9c785084e51a23d4c72f06aa1ea2399c4ef153a175439087690bd110162028c750e62325a202c7330e6a359a1aec6cf0d3e4b6c34a871b1a9d05260a4828f080a52ec1ae87d29b83176c5da45738ae63d326d8c0a70a25143e35487830d9e3b245c9850e9b1b12cc7ce4b1d81ce02f421b8b1c9abb12a431c4d4f8f0634e479685ac9a83395c3734d3d819643b2321c4b30c8516b63c186cf0b5a14d2653cca71b391fc6359921c862b1a6c34a86e127f90b062bb82c085cf0b9c199427584ea1fc418a4d3b88162df269cd0d322ce1de268ac43907311d8e38d87630d291a2e3458d149a6f1acc3774d338be63ec22d6d2cf0eed00f601e85ac9a5f2e4c2864bed97da0fb2696c4e30d2d31761c68c5c8fcf2d9404a838d0fce00da694c10b0535349e2fc8f949a37124ca71479f813a1e7c3e148e9a85a23a2137c26f22ba3bba68aca410ef13446351873d0dba0f7487c8a4480e715040394d0d87d607841f84d09a70e4a1434a4ce38d62051a62ecc5d006d336683a87290d99329e66b82a1178532667a58512992740cc73a85d2990f38246439010991f06742bc84f50bad190e30286432722189a57ac72515e919862c386609913187462ec5e718b9321e268901298cb187462ec4ed25bd25d60d7851289e305fc2788974988b176c6be42e385c60bb43529576870b152430043798122025c06580d906f10d762c1835d0709192e32594f49827140417486931e35301630b900c97db27a41d64be98d46144a278c4f101cd2e865d08e2697bb05e47ce4bcdaada18f40758eda9743417c269906297130c4415c4b658d2e1a6404b838c859340ac76082c920a52d76843908509a238e2567c6550d912b0685390288ffb1ff4234487190e22b3c5608e4c968f08247aa93e695eb1c8c2484af3a74a50047bc4ad38cea012a567d4cd099e391a526c1591f4a3e843758f90949312ac0a59378847f52f4252823e93b33eac3a649a19166230ca1492f90c19173e9da85cf1f19251e06e899711ff0c14abb48e990b61ffc275819b006d238606e908b030602ec10a809500be1204474897913563c6a151c2a31b61183e3a0860e85f725bc17d482f844e0b4218ac3150ef10d4e1a98f448fbf089c4c546658476129430a82530031190604a809105d5116e249845a8b03181c2c08fc28c5b1cfc307c7830ef515a638f8eb1183a1de2294c0f700f9143e199870c89c31d2c4798829187d116e113837e883f183c806431384762a1c149c14b028a443a123c23b150e052c0a294bd221d09160c1903f017501be1238293062601bc64982450ea223cc4598c8f1a4e538a1bfc8ff01b90c4e12382930626326462e8af50ea223f442f837f16d62ae40fa8c8686ff091c1498af5083e31743a888fd10be092c1bf441f98ba110c3a888fd10be323c287898b044e0dfe20f8c8686b3124c09c92c2862719cc1238293191e2abc287844300de34a46494293848e0a4c03782450fa6124c18989d90ea223cc47c88b30f4a50a46448c588627091c1498aaf0052) (q (ReplayFast.packedGroup 6 0x2b4c6a2804b029230441678cb306a2203469f872b1dd90b3e69e804b15a6351452782cf18ce01bc6dac611150d319e1fd842f223a43f41098199095232c415b82ad00510b3e5698149182235141138f5118ce084c1674d3d8096349e3c292789a3f390c01444a989520c348184cb18d5a443c95a8978990f3bec8ea4b9997321c9a5edc3c11f552d764b08fdf1a3d2bd603791171cd92a6e308947891eb1f1c47a49618c46012a0cfd0fd085e067a4a5c01d1a79094e1298243006d213608b884c919f3c045ed42bd80520af241bc2c100dd1f9624f8491098616ea368cf2f1c8d0b667258e4f0b8a37ea066c9050d3e0854368883300be015c55492d90a261bdc06682d9119d033602b805b003e2f4432d80cd106e1f92467c55925b20fec4a546d1920a085431b91a90c621e0c82486cf062a233c16c86d112970ae43298cb1109d241601490d0906708540a48256862b243427794810629070652d87230381185605883950ada199430a89608f931bb47b5867e8c7b08c41a88607030e4ddc94e90251081149e20382ed0e06311a28cc6f71b4d0ece06880cf08710ec60778cbe8757146448243a7899e1f221d1c8610a850e668c388690b1e149ca678122861300fc03e932b01e63ffa136c1db03ba3c820ebc1bf1f6606f20e8c4cb0992034c97a400d801a014e33785ba801b014c2dd87411cc2003433b8f5d0f022bcc0e88583086e10d40a5814500da00dca5184911cc600dc57a84eb1a4d020e1958f6e80a71d04730800d124216ec7ae81d1086e1614041804d13ae014c0db89e92946250c09e4083801a16ec0e88f5d0cee1d047308921148e0c8c226813d129638f4800829b07661a8c041830913d206da0e8c74115363c82006c00d0cee16ea0b3d3a528021dda006c00d148e16ea09bc1d10c7901c63ae91d7037a075c4eb400d84e209b41358921050a09fc13d867915e6012c3c0873b07763cb480f82b900e216144388b5d028a369c62e8037075646e41cc8c87074603e47af81371066175c3ba81a920ee0bdc1d3800d02ce53ec0bd84d11f390e9e7169042801b0bdc006908f02cf36d471a93d71c9500363d687af10c21eec4058ed91daa003476341378f021bfc69385331ef101c679682b90776407c3c0873b0712127c2c180371c7a401408a86a30e4e19ec3b7927b02ce04dc17c83b103c2069c98d83a70dfe3de437080e91dba3ab40e48dcd06f63adc7498ecf00e236d26e6c3891b9a3c2479380711dcd3ab68048ff320063ab417892369dbb3cf476e837b20310e9e28881131f71059e1d3816728c540161cc862124210eee0a583baa0030d8c8984ff5970e4eb45da4ff18e82109454d938498d30cdc6344fdf8cea16ea463c71d118d3df682f852720c90eae1d58f7c962b43b405f8b1484ef09dc1744fb99cc6039a6a0cd411ef130863908e5f203d114661086111862397c2284fb383ae4bca7c2c7471f0915de1b18576939f273c74f87190a190c563568611061a13bc18a4fad8e9623e43d2826e9f5710046f84fa5892642e2345c27108e21b7477b875b288214ec3454f99991200dc3f584a9061917a630885e89f2b18bc1494f9397f607d45724f9186be3e624a5c73b0b7239847ae825712963f7a798cb93243d34b625084a91c79274e3a28f308b430ffc6f8430b861623ba2c9c9d31ea50ea62d083a8885b0d7c19d86ab1c064d5c52d82b1014a10b42c98d2c9f1701b44f945938c3a06641c68b570156164a7c2c36328153df6031912d02dd0cf61af841d07ea0cf2610c36118413a9e0a58ea70b0908961b0826b21f6508c1124ee58c0a3b927b6c617098613b424f84909ed7150426d91f49ebb1cec463c7210e4a231a345c2710e8211c477b86dd0d4a43e41fe868a9eb313b4a404f4b9e5e3e6a1b9c60506e53d1e83982e89e7f0d7c9ab4ed39e7e2d2a734d2d91da639a488f4f3fa5c6009a4dcc74113713ce61af842f26ad308611e8c208777129c1dd4f3589d2162a798cf93024a3fd2796c74106be0fec2178f9893a71acc4e94083820624ac98180829c0f0d7c7034bdb86be173a2bbc57717b53cae04a809105d13c8e21b8b929bf302ac6fc4f1f852e0a4406e4af5a03e00dc22c849f036613b4a008af49e37319424f84ed05b6144a72cc7830d9e396429a877703d22e4a4dcc42f13713c3e20e89b89cc300c41b0826b1fe906067308aaf030139860c08783159a060473082c100de1a8c367874906ba13e46868f2f0b761614329873f028a29045b24d0d8e3a1c846864ef58d46127c276850c9cc31d24160806f03020b9e17385ba901f20a441f880e85cf1e0c72c86cf136e3b241734aa9815a3982522c2af132d22ae2c181be8fcf095c10a9292826f187c3918721015a06b40da813718b91cce276803683030b04522806f1156030e27786a321b2030c518873303021da40cd82af0fcd22ae1608a45080e495c058806f0d463bd430b88ab07161b7439e84ed1bf2388c01b901f028a2aa2778c23d049225545ab4deda3c226ea6a7ce950ed6353a522c2c10e9201bc3518a4507f6495c77888ab1c8213b46f6906b0ac634466d391b8948b0b040378ef50d4634442b5874301bf1b7406f85a314891dbe351856d121a13bc7978a9d141a066c1c685e90ede3a1a160c14905813c3635181f29ddf15b47824ed38d46) (ReplayFast.packedGroup 6 0x2c76080ff0202193c71380651ff2088c831851d045603a444483b11b7220147068fcc8c9f08ac11190630c9303a42a843b180ca223444487b1002e000c03e400b8446418c832851d045603a4044800b1efe019c0e990e88017088c83190650a3a08ac0058ff9020e3dec71343019c4e00e411190630a3a08ac729400b8112088c83190650a3a08ac06883010b0e0ec4430801700ca00040058e270212415487c90611c12137c16182cb058e19ec815935320a50ec6115822320c603a49144301a0ca0724044822320c6147411580e921d208ac2d58a3c8567019c7bf422b8456088c83180d30566055c32885870b463114832810901fe041c82a8ec11ff213fc3dc88a103210ace115822320c603a4069906707624194159905d21c611fc99b863b0c9619542c385ab1efe019c0e98649060241540868ff9100a17f4638917d28f50c0606780d101960c0476080591f6a38f473c93428603088c83190670dd60bdc83281d300ce147c074808928ba21f4452905b0d8a19ec60e830120a5192611190630a3e03a408480ff20aa3b0417b8089231213fa159c3b120ca088c831851f01d21354713810901fe041c82a8ec11ff21bac27f85fd05650ec611190630a3e08ac07480d3019e36ec90085a320ba418426284d5011e00cc0118e2721de042407f947f1ff241547608f7f09fe0bdc03381c5231108ae111906301d22e8482f810901fe041c035851b099e41547608ff920ba022427f87b90f7608ac83382f723da005c66d422b82124154035822320c6146c0838ff901fe3b0404484ff0f7228fc82d83b10212415407f8ec10446418c0838ff909fe1f0c449851b01d217f40e485550dd208aa27fc80b052240aa115c22320c6146c0358d7d20c203fc7608089020e3fe4084905501d20a448158043059608ac3dc809a8457088c0748a3f115e416c17890530d2221e427f8c1d0c9e19241154d7d81fe3b0404481071ff2042482a822320c6146c03580e901a6034423c82912056010c40582cb0f72027c4308a3f05e2137c82d90530cf61b9c60e857d2875088e082810b1d82389c1118d7c87631dd4832432f8eea416a111c10b1c4e01940828ec1007202240878ff90222415406780cb100a05f46218f1300da04942c385ab0b4e417c7be90650392366419787ad0f6221a451f83b1258212dc82d905320ba11cc1d4822300ba00da6ccc10b1c4e043c7fc8805019e05f4789806d0b56363e2c19050981b20140be85a7181a3c4a6bed2d70f5e1eec0858e27020a3b0401c8d6781d202726aac3e720a534660368f1299b7070c0e29065192f3f343cd8f7e98e3160c7894c699b963c4a622ce2720c62e8426a90e320b9310e7fc8e27100a05f48bd8f12978f1e0439b8f79259e1de2492c231124a4e4a55bc32111e623e447e835b102a1e9442f875b0eba4d747a990c1157210fc04c86b30a8207b420481bb1bae1dfa528c423204e02ea4fbc1bd053a3c6240dc98b103624a22a7c3510ea23afc2a78ee89253259c2ff8eae91cf475441391bb06a2101c4cb80dd053a0c6c1ec8e8d030e07b49864569881615a245cce751aaa00da3e2c7cf28aa17b46a0457b833615ec54e46f1921a00a2313c26d0409185606e88b92115128628085d6873f38f48fb42699bba1b9a129c40704a64c34049826884a70e7c30a81450942184472f947504a6291401b44a189423d6230ac39f28ea19921cfcc7118d24d24a37839f0c4e185427b462781621abc01a80330046128412283f1a0f232621cfc0bb021e157405d407380e6336c1cf83f100510e7e3e28d8f00e60e7c66d43f19b1e01cc66d85db121a35f21cfc3fb156e02c42ed8d7d033a15b444b949107e20ab47a5407380e61f1468c839f192e102c0a4856918850e7e03983cf01620e7c3a08ab71b1e176c6be8615292215b479789471c7a359a2b4c5690272475441388292376215c72292ae8ad302c42039395037a07b444f439f80e6363c0618c4480e7052462187c51a322f1c0398d9911ce473c416882910321e9442b85691b460c8485d8ab9059a0b4c4fb843f053a07b46d08099192e10241cf86b30de217fc6c7439f8e8251b43bf875b0eba475c34c839f037515a60a48c4300e6366447391cf104e46ec5e387830c4e24a46d082a10ad22a4495749298c4e1b6c3a08783079e1b3c34f85350b17162c3bb84370a6e143a313c149188601cc6cc88e7239e209c8dd882d116e2f1c3e28d19192e42fc6ec829d1b420844301862680e701cc3398da280e72f1c3e28d19064212940a48c43156e0a4c5438227239e20b440c87a505a6430404c80728f8b403c3e246d9854209549ad8db686931b6436783488f8b363c55b85db1afa1dbc1e28d8f0bb635f43e28c971b4200a466d89291a4e3662494cbc70542310c1a7856d0c0e239c8128841118a3a1412a47c5956e24822b4cbc70542310c47387c484371e2c10d86db0ad228849c28a511a720edc0f38215121241cc4944dcd88ee198c866809c952f14c454b4d4597f230cc1908b5094972ff45258ae69a7f15047b14cb3852e394431f827f1c4d32c633d84de98cf51d44904c1187ea0d7c8f388e490a30c0c295885128c10cd619a820301cd2fb62548cb0883b10741fa835f17da3c3a527c73f1e0d0b3e5698d45029230441678cb306a2293c1138ee8949f)))) (q (q (ReplayFast.packedGroup 6 0x1f043e187f9104a224c7b090670eea416c21e82f503fa0ca42a380630566027a004c00b020201647fc81370456088c83180e90012389c08480ff20aa3b040448dbb20be01ac28d85831e2606dc020823301361ee41d888af0602416a09bc1c7038a416c53b8f7e80d316c47e6400980b23fe40ba8f7f038a01d409480650016088c83180e91b76417c28d82db0206415409b87b1197e414c1108069011e022c8308fcd02660022034c07500b23fe46dd905f05b6040c82a806502ea3dfc0e2822320c6146c09481370f6201a403a80591ff236ec82f82db0206415411190630a3604a40328a3f0f5a0ff20bac0750252019402c8ff90202002c115822320c603a40678a77025e05d482d8361065e3c4c01d8dbb00fa417c3d6851b05b6040c004905520c2023c51f432f80160404067812f02ea08ac065805d1c7a128c025412980b2040400587230e3e033c031880480b3040400587230e3e033c0838e2700b241740948063065e3dfa094c05920ba032c06980d1218a415406790731d82041c713822b13861ebc3dd800b0e3e1c9406880cb11d6202c16182c72056414c10b805f1c720ae42518fb480b3034c06880cf20e63b040838e270446418c70b80cf01a2034c8398ec1020e389c06590c520aa040400587230e3e1c940318f7f02f23c4c6ea812900b20b0c16582c72056414c10b89110572323c482423380161c8c38f872501a20b0c163840282030df408085a320bd0406080905d01fe3b04022822320c6161c503886b0f7608ca1bec5870202417411190631c4e168c82f803f06f9040611190630202146c6dd905e880729c482943fd9c4e04de11591fe8203161c005822320c6033c08085a30b4e417c7bf83fd0806389c71b9103026d100e1fe905f045603a4084810720aa3fe40e28dad06030bdc18043fd8806041c1fe8ff88807389c197c17918e104de48393c11f99040682d80cb01a603441978ff9218a415417a81011d82041c7138039011208ac07485a7026e3dfa197d05b0b0e08ac07481c7065e389c084905505ea168c2d3905f1efe36b41fec17718e10cbe111832f20c50406111906301fe04047138ff9065f168c201905e846703fc6b38ec08017002c119905f07fa3b04233822320c6042482a822b065e419c7b0888b0f7613fa197c06b0446418c28d832f020e3fe40849055011228fc3dc84fe8937258424d446787fa3b04713822b01d2119c4dd44bd8b0e281a233c03924190b6e7608e270446418c28d822b01d20b6c4468551044617fc83143fd801608ac07f81011c4e3fe415391ff0446418c119905f0a3608ac07487ad0f6e224c1fe85528807161c2d384031efd0ff6005823302023fe408190550446418c82f851b00d608ac3759067065e0ec6204843d147e119c50f406980d2416c180c77520cd0a9e7fc8c0d1c4d08ce00580d30b462b3c9d2400b81a6002c01e905f0466055c26583fd21fd08ce2d4859f046500f6832803d20c2033c06880d30446418c2fe8ff920e63b040838e27021a415428e82a705860b2c163902b20a6220c9a990670cf60bdc3758e2b25362242153c0cf01a2034c11190630bfa3fe48398ec1020e389c02cc22b1bda232a01ec22320c617f47fc810d20aa033c06880d320e63b040838e270a3a08ac23c803d11961ef43dc91a310c216442f084dc807b08ac06882c305960b1c815905326a619ec26f84c71101002e832800b20be00f476080591ff203f6083830080b30224035822320c6147411580e901fa016411190630a3a08ac1538e270212415417a82f120b6414c327888d1116468c43f87bb0762418423c85910cc613742c78fcd0b7a3dfc1f381a0876303a40688691101640ac9a982c301410a9e11190630a3a08ac07482a705b701d40f6822b0446418c06791a30f62270c402817d1e2601b42c38a070257160c82e4059a0ce016482a81091c4e04347fc806b0456088c83180cf02560b6c481888d11121ec445089c3032220140be85871a310b6e02c9055021a3fe40848e270446418c28e822b01d21af4153822b019e468c3d884bd1452270c2c38f7f02fa3462095cff90112088c831851d045603a407ec01724510166044806b0446418c11580e905ee1bac07e8b9111163fe43dd81072792389a01ec00b20be01ac832822b0446418c081810120aa3fe40959061011e00f483382f70dd62e4201ec0ff1c4e088c83190650456016401e905c80b31474952403da0c2023c0808ff90392040c82a80ff1c4e01ac11190630456034c068803d20a60bc47148b910c761ba437392b7009500f602c906102023fe4081905501fe389c1119063076200f416d8637106500f6713803d20550ec623c808f00d6088c831851d045603a406980cf01a21eb43db8869147e224c90b84b720b6155c31d85870b1e1ba43738f7f0ee21a3c031412b82561edc449822b0446418c28e8648825703fc713822320c614041d8400ba0ca04ac00544c78f6226ea095c22320c6147411580cf0c9e223444587b10f7604ac82a8103021a04247608ff91c4e372c4e18f13100a16ac036412b8456088c83182f705e2419c82986c51d82202c81582152232417402f89bb1c4e041c0958c691ff104ae06980cb08fe00dc26391070cb204aa362c0ff1c4e419c111906302ca0ec6107905c8017088c83190650a3a) (q (ReplayFast.packedGroup 6 0x417401f8015002e417c8288a6910ce1edc4e181af1d81005e2978eeb03624b1200ad05d2986389c00480011ff203cc00a90510a5e157495386f70e12419c82a82f7002e161c2d190650a5606ac2d58fcd1c2a3dfa00bc5bb0cd63a7a005c00b1ff20004a6185831c4e417400a90510a5e1c142ae401581e600fc004807d0f5a1ebc8c3886314d2126482f8473002a14bc26285870b56237c7bf400b8b061d743ad800b254e3baa005c52d12e900260048ff9002e418c07e81a303623f342c1905d254e008c760809b1c4e00e4075801720c60004875855d20ca14b400540fd80123fe400b90630136389c78981791efe280c20080fd295a3baa07ec40100123fe404d8e271e2605e47bf81d90046005c83180d90a6214b407e931f037a04b48a0841d20e9040650184011b8e00f409681bc8137008c00b906300123fe4000915f29860146042801f1b8e00f633b8d1121d615746d384010f1214b40de8a5514624502011c01720c600247fc80ad004602147134023802e418c27e90610a1200247fc81a51f9a06bc789811902f23dfc501809b0142162422e906520b6415429185c505ea03d43c940178046417c28d80170a8200247fc8001035e06947898fcd007a389c5d0817900763dfc0ec82050136014482e847503b200ec330809101fb24840b940a18b4e3fc4394409b80123fe400081d9040a073c0e6906520b6109439440519c4e022c285858908ba416c82a82f52ad900f602680168047005c026801700123fe401181af1e25008e713802320ba00247fc81791efe07642d580591c1e00cc0b988c709aa1324965804a804700240118ff8802f005c82e80091ff249b400b905d1c4e00f476080392a5a1ebc3dd8e20807b15040048ff9000202fc7138ba1004711fc2be85831e2605e47bf80590b5600f200bcec101e2000400b84cf09aa417c713829121da0a5c815802320aa0b2c40584610f82419c41282f7064d005e76080171c4e083c3d787bb223100f687f84c8802f3b0400b802300a200f4815407f9c1e3dfa01ec045052e415440587bd0f8621944498f6120ce1184534905e801300247bf8177007a3c4a004c0091c4e01fc04d9063000202fc82e89e90b0e3834148829720be013481590551d820b2c6e2409b80fe024c0048e2700020a44026829720563b0482a808901da3ff4405905b0f7238343cd926b20be41947be906700d6072412d407f8012389c01e8043808604c400080bf0b09010e8f890651e26000405f905d00923f349fa804d20563b040768dcd20c20a5c82a8ffd1016416c3dc81e502da05bca3f83a920be3df4411806b1b720bdc833403d8012389c0278017800243b2004c1ed00ea05f44028f13024a002400b85ab25e205bc4e980e30995005e0be8f1300ea160c82e905120be00fc07980170f5e01fa00bc86314d1002e6e69060801301d40f682a720ca07240be8f13100a0494079806500021c9438f872300123b040448039007a0e241d2835f06c2416c2c1905d0142010c82f8f7d002e002c7e680930342077c4f4931f09e2448c2c3809b1222418c1648dc4801700e483281c901e637340059060802f03841778063234a161c8d192c08017416c01c906500ca002c04d9053030a005a04dc0890572118c161906701360c0c8c440a18b06417401c807520a2010e2d590f913d241846e68fcc807b0024760807503da0a9c0be8f13100a04944ce92f10b0e417c7be8d8f001704ac23a9239096d002603a81ed054e41940e4817d1e26201409280f300ca00240f281df1f9a002c4ce92f11efa417c2c3808b20b6038402a8091000206d40218221006e11cc01e84b72346469417a830320aa419c16b86fb25a20ae2021d05f20a638fca6e8015234612dc01ecba10a0e4142005c1df1f9a022c0f2905b01c20154048906503920e241af83611c7a05ac2398c930b06002c829818507a2005c65b85c520c2121c82f8f7d20a2509200bc3d1011617940c7400b9e3a0ae2004c05501221c8c38f82a7100a310c03183a506be0d841cf85870b56416c0d4847320be3df47e685830f1e022c82884b7234653748d290530606118c833400182ea0024832800b1ff2088c83185fd0a3a08ac07480890aa2222c444888f0f761fe439c809d0002010c01c80172056389c1449055063a0282005c00920ca002c06980cf01a241cc0868ec120aa0404789803d0fda03f416182c70466414c7e681cf04420ae408c928a81fb00f43de80cf01a2034c8398ec1020e389c01c80e9013500f60808f13019e034406990731d82041c713800920ca002c11587b1138605e47bf805920be00f407e4101801241940d18fcd039e002c0808217019e034406990731d8202240838e270072043482a822320c60024832851d045626ec5e687af05ea0bc43dd905b20a60f8c15c82c31195040606780d101a641cc76081071c4e00e40869055045603a4815825d1375016609785ab1c1d002600480590446042408080ff1fda456a080c1091f9a002482e800b020201647fc81370456088c8318e2702520c2401f8e170f5a470c76087e90206415421e8dd520b616f453b818d023e3dfa084c00920ba088c83181091c4e04a470b8175814e3b02084c00920ba002c08080591ff204dc391871f0456088c83180e9019e042407f90551d82011488c82330f7e) (ReplayFast.packedGroup 6 0x418400480230135010e0058f13020e4174024803f002a418400480431f9a04642e2806980d20502021c043002a4184083905d08ee002c7898049007e148c0e4808f000201d42ae852f20be01ac05b91a523da21943dd84991b9600f482840b781da03cc760809b809a389a03ac00b1e26002403a81df1efe045c1bd8ec1013603e482a81ad0e05026e0058f13022e010c00a9061007e148c0e4808f001221b42c3858f016d01d6083800b0b0a41249bb40698d761632021c0691c4e026c00085870072417c97a90dc807300fc00580390b1e010a034c0750136161c083801500d2414429784cb0ca2195483383dd0d920c0c17e905b183a414a034c1070136161c005905d007e01a405bd05f06464372034c00900163c4c02480b700fa1eb4177801520c2148c0009327073218ec7bf80c120aa01a407e85330dfa09a402540fda0ce1af400b82ce80d3005483081df10aa01a204dc0b700163c4c083905d00920054830800901363dfc07e8e27025e417c8288128825f0bbc000852f0b564374265802f25ca416c328830320cd03f604d8f7f02da030600082f505e20bdc82d905320ce0254935409b81820bbc00a9061020e417423b800b1e26012401f85230392023c004811728f61e5c3ed887f0136389c07e8ec102f2415400b812e82f3081c00a9061051240ac105905305ae32c415d412f80020bdc13e90668137440c3d9809a802f1c2437b8016820f041c00a9061007e148c0e4808f00163c4c004915f1c4e00ec079812f1f9a077c0bc85bd034247e4049800105de039c299906706060bf46aa905a82f305d482f915f1c4e002c789801520c233e43d68861141d05d62d5854a825f389c0058f13002a41841c0803e810b141c760403fa0ca00fc042812f02bb047c01e8ba0825f419400a9061007e417c23c852100d6023c0058f13000214c42ae86e9030a1c2437b905520ce03e417b91ed0f9a21fc3dd882509be372c33d903d1d824a9c16e89010052459c82d4085a0ca0214252804a820f141c0838ec0810b0054830803f20be11e4290905d02ea12e40bc808501e603e482a832b196502160bc8531002a418401f905f0a4211e4042905d025e1fd43ed800b1e2601ac0478009000206148f682ef031a3dfc08b815d031e024454b905b082207e20c7c00102f214c400a8d910ab906360f3944a82f30054830803f20be148423c905d025e222c0ba84b900d6023c83180fb130e05e48f681858386071464b41798dd218ec0058f130092005483082ef0d7a419c29f86e70cf6012c3118f6482eb0054830803f20be11e4435812f90c6002c78980490935021601f905f002a41840058f130b0e169c2c881751efd00fe2d1853b098a12240058dbb0b0900560428ec1002a3fe401f811e810b13f483180151ff204bc832808520be05e42c3810d0fc6229c0c84179810a0632097c0852402417a042c00b002a3fe40c78fcd0386022c042817909fa418c0978097001200040c181b907f606c417780e703d2416c181818520ce1a4486941b18a3601ac07d85ff2541063e042817909fa418c097905d099e146c00a8ff901f6025c004800103c6039c17783df0b0e169c7bf81c51b59021627e9063002a3fe407d8009010905e627e9063002a3fe407d80090a6e02168328085039217f40fd4175a20a51ea042c7f302ea06343f98175010a0024097905d0fee1ec49958e272346419400a8ff90016281c01c83990087010c7bf4085825e4174267818c802b005476084fd20c605e4042818da1f2417a095c5bd09ed0216004812f20ba0214713932b0f6e224c3d688690f6203dc032817900020c940c68f7f025607640b98fcd0116063c0e781cd20ca416c21a8422831f146c097905d012e00048d282ef01ce14e483386bd074d063628d817900fe0024097905d010a389c99587ad230e1ec407b80650002048c83283df08463f34177808b0396469203fc00b1e26045408b807e82f304bc82e800902ea1eb499580851c4d05d62c3812f20ba21a48c38a0720be168c0869064810b005401ec04d1d810056097800b126e0264097800b0002047c00f801521f2414200ac001001604bc04c8f13023e007c713905d0092005200fc085003e00f42dd416d852e415209bc1230b1e1f8c43992c0825f140476084f9023d04ae0968e0e80d3002c78981d903be01a47fc4129a7da01f208fc12b023e04a2095ce2700163c4c83180f1008200249584129a0c6002c78980410012417488c87bd23461f540a0800b1e26045c08c8f7f1f9a38344f484bd20bd00560048014823f000405f410d80163c4c00485870b5650d47bf41098b6643e2083c00b1e2601040048f7f022e48940058f130f7a372a07ec00b1e2651ec9dd87da807f002c78984f909fa00fc82e8ec10f7a1efc3dd808901da1f743fc81071f9a03f470693a91efe161ca3d410780163c4c00481190f4e176c2da40fd80163c4c07e81e30b9a1bfc2c385a728f63dfa07ed05f00d6002c7898009000241947be81c9007247b481782ef1efe077c891409b801633e4789403f80163c4c27e8dcb1d8100e62c3858f13d23dfa011d32b24160eaa00bd06705ee415200ac9c301d64832005c00b20c6160c82e801500120004a358e27007e4cac3d7886312c2127200ac00109aa51ac713400b80160024a6185831c4e))) (q (ReplayFast.packedGroup 6 0x864021c8e90b7500f62ed8ae1123e1bc43b7803d08862bb47bc85ed15be010c56d8ad9158a19bc573856500a319dc575404395ba53845758ed3007f19bc573403d8bb62b8448f876f007a349c551883715c900f62ed8ae10de215b448f876f057e3cbc037803d15ca255c016872d0e562b7c573827311d100f656d85db15c2247c3b78ac508861bc456c82a10ea219cc55b8aea805b1d3447988c30886181c0378741158a00b4359803d0d0a0a74150819f15b100f656d844300de3f0c3a688f3118623e43d288fd10be2b1401686b3102a124c48e8919123e136c292867d00722bac964935d157243047b886b901e2071c95040398db6524c35484371a5d00b630385b70d022b6414e8e128047101c05889f7132d007e39589d90c8900760168095003a025c12b86a50d35005ea0d8e50802b10bc505400b867e1aac1ff842514424e143a086db0d8e24240ee821b1e8d00267bb8e1902f63fca000c03d1c4e007c00a9061011e002c7898009000200e482e80230b0e00fc83285230086135483185ab0a5e3dfc2ae811703a6005c384886d01ea4152021c03f20ca008c0058f13007a389c01d801f00121974086403f8046168c00f4023803e008c26284890072002c2c240238072417401e8e27003e005483080090a5e14ec831906509aa4cac0118b5d0f5a17841d14039803e11fc01f8587098a459438c80391ff201fc0218059029e231c87f4043803e14ec832803d1c4e161c2a5906301ee419c28b863b00163c4c01d801520c2023c0048f7f03a60144021905505ee47e2028c03d1c4e03dc833801520c2023c829903d05fa517445289bc8087007c29d90651efe074c01e8e2701ee419c07180e500ca00e47fc801520c2023c0058f130012010c3d687b1230e1fa48c1884d20b60e2422984b50872228c7e64043807a389c07b800b1e2600ec004807a807f010c01f803d1c4e418c07b800b1e2600ec00f80091b764194242810c8087007c0298718807f007c01f81751efd00fe00f85071d820054830816520ce149401e8e27007e01f4832403f807a389c075800b1e2600ec00481d3205e48243ed403d807a00e47fc800b000249b40268050803f00e47fc800b0002007c021803f22be0134080403f808600e47fc801f03b2002c78980011c4e00ec01f905123720c1ca5a843b20ce02042838ec10a0a027405081bd0b121ee4832907520b6211c1c481d4810303ac042403f80163c4c01d803f002a418482f80092819010e01f905f002a41840058f130012418c0ae859110e61edc01e8e27007614a201ec11f007900fe2c380391ff2007c0ec817300723fe40008ff10409007e01f80430b0e013401c8ff900160004760801f023d010e82f801520c23dfc02187db10fe283c01f8291205602042e18fcc810301ac00a9061011e002c789811708f2011c3c8800b1e26011c8b987bb00723fe400481a5027e3b0411480a280eb0f9c7fb4043802a418482f8f7f08f2148401f800b1e26045c03580391ff2023c00481610246241c9a3838920ca3f3482d82912056011c02184df11021e54103820b20a616949cf830f07ce4e74229844b08ae1dcc17182df05c1010e0008093204600e47fc80150cf640f42d2939f07ce115c3b98c74807f3dfc82f801520c2002c78980091c4e00ec03a8043007e1642021c0750086002c7898e2700763dfc08b801520c2417c23c852100d600e47fc808f00122e84183906700fa41940e981230f2e1f6c3f1820710fe21cc26f84bf0cf640f4360886d01ea03ac82a8ec105ae454a03ec0391ff200249378507254e005c76080eb1c2a069c7e640758086389c7bf801520c2417c29080391ff2161c2c7906500ea2e84259926f21e61ba42de8307002e283c8339557110901d601c8ff903ba002c789803b002a418482f84790a420024040906301ee01f43d687b710d221844498a39141e137c03a85528103417c01c8ff9002a418400490f30b7a141c5078ec111021ec44e1404380163c4c713803b1efe045c00a906120be148401c8ff9001241748288137008641942c3809b20c643cc2de8a0f11021ec4040409b80723fe40ee801520c21484004932b01ee1eb43db932710c2224cab18543130e01d635a85bd267e419a021c049258200fe437887322061edc05a902e8073010c08f8ec10072019404d4039807e010c83185fd01f6005483085230392023c00492a1008601d482e803f20c617f407d801520c2148c0e48009016e3dfc060803901f2419c17b905501fa1ba407640398086047c760905f007201345d04039802a418423c87b12346010c83180fb00163c4c0048f8100723e0c71340f988fe16ac8b240c1808600fc83185fd01f607240048106816f010c01f90630bfa03ec0e48009016e415407c86e901fa419c8be80c0820f1fdc0fd40c180163c4c08b807520ba00fc00480c081fb0bbc021811f1d8201d482e800106060bf482d905305ae142c224834a81f3010c01f90630bfa03ec00a90610a46072400480ed8aaa223c3fc81fa816f002c789811700ea417401f804320c617f407d801520c2148c0e4808f00121e7483380b70aaa22343ee80c1a8f6048c2c38ab520bd02de0058f13022e01d482e803f0086418c2fe80fb0392002418f81ff02ca1fdc82f87dd024501d6021811f1d8200fc83185fd002a) (q (ReplayFast.packedGroup 6 0x8207bc5351f3e396201fc021007e30b435780f7186a1cac2528fad1862110a07bc03f0cea30b201fc03f116e23e40769159186903b65238020807f008452394e309264e4c1138021186a00fc8ac407984a600866048079004230d44d680ed078619d400640ed804230d43c080ed0e6e059c6178c170966001c5ea8e8102b21d647ce40ed804203363378c3480f300842dc8c34804300846178b51135a033461680ed00f245645fc849311e623e446187a501ee110c41b80291f52027461982a10b6e4d1435984db007103de0108c2f019a30b48ac88fd10be23cc41f8fa701da2fe45a883870f061b3c34f8acd013a3ccc5ea86db29261d042c540cd804230bc3958b5101ee18443508a8703e6089c5fc80cd186603f63a688f311f220543d280f9a17605547a940cd819a0e4a07bc021185e2d442218029013a0a847368673186503b601082c1182203b2010c669185a0604010866d01ed008630b8271135a3bdc07c868b0986243c07e9125004200c45ff40fd84e23bdc0ad9201128103e636e8ef70e8a10bc1af8efd128204241db40f7805219a4616844318662d4407b8d4517f21d1404e82a10ea2259c479835b0a8222cc40a942926ba124c04c8a6081ef26b449040f58dba06ca078cc67088503b604e8c2f0e562a8c35989c916a203b43638443269a16da076cb510c0a1cac6198f0d1f4e39bc22140eb87860032024c2310c0e0d4415091cf1d163e1c41688270092206446091bb1b6e0b343408685255e03bc1818525039a469a061c73f25460306a578fca814716dc4ef9194813b0274667800b02922f9c0518a011895028e00586690016332405186731999028e04e8ccf0016028c65c872b0e9623e43d28a050d5a12941379069199611445ca8f9881470274667872b0e9623f442f88f1112a23e445f88f3105220541c4814917ce002c65684b3004e332c3088c67150e328c113824b06de0dd45b9871706422ae42cc847d05a5027633a800b8292331c04e8ccf17ce002c65191270ea22dcc47988f911fa22cc41487a510be028c66680b79316089c05ac37f06b21b2a051ccc702922f9c04e8ccf224e2abc5b9400b81460524663809d199e2f9c0058b730f8e23cc336874b0e563322005ccc7013a333c0058180814702746678149198e06045f3912716e61ac41df898b044e178c1388678813b052404e83c3140a02862dc800c813b05245f385b90eb22bfc0508cb9189605647908a13013a37da050ca8b15fe312c65c81590812264489e88391132028465c8f79013b32b40ab809d1f3902866258cb90e6a177c2cd8cad013b12cc3378cc8810b2db469d8b8a81032f2435a8bca80fb3ca462440598dc22ac2029c5db167500fe49688f8807b0524003c053000e2bb402c808515c9001e01e800700a500f633a8ae4805b1d64809400780b22bb401f802d00b22bb43c0927b000e0fec56c4007805a001c573805915da2b8c03e8ad706aa181402c8aed123e16e456e8adf0ac200f2003c05915da1e0481086dd13de001c2dc85f91cfa37da016c05915da2b6c221802d15ae2b8c56e8a4700522b1456c92131bb246ec46b402d80b200b457640598e92020402c8ae715c6027435986d515d62b742a4845e810302044f78ae700f2124c028808195c2176c5714051a5b215b49bc81a9153900fe56e803f0f0201449288ac480a301445218ae30586110c040802915b100b6016844280fb247c01684430bb600f65708a470edd00b657187410cf600b403e86b3007901f6571878115b201f456d80a128422324461885f11b2014c86d8f71158902861508a47158901f648f8bda805b00b43c088d0805b016457388f7085e0164573883b15d62b8c576809d0d6600b43968adf12de303a016c4430c0e01f43a6802d092623cc47c88c30f4a1f2204ec8370e8a00f4571405995da027422186070e56433c113802d00a63c4473686b506360a7402c9252813b2bb42218607106e456447988c315461acc340829d272e2b642db89c91589026e60882c0810b1d4447c87a504a61ab448f8669094a3e54573826f0c7241a42218251003205147cc87eb1d2a0c5c77a40818cae3c545a5407f933a4cb40b8407d9f86110a032cc3300fa270403290db0ede45aa03ec07d185201fc61d844300ca436c5ac8a5517de1d243a888f311860f1c2db407f80fe30cc252875111e620544e08293150e089c1298b59088600a45f782a10bb630a41689379013205141ca87ea80cb30cc3c280810ea223f442f88f311861d04600808500fa3dcc6148c1f0ada17b457581f528a61114204831b00c902160408c33042645aa040c78500de060461d807f894a0c54614807d8bb630ca032cbef0efe174450686b30c2a136c221868316b101663ae875f0802436ca328adb158a2b642db88c311b23d4c029caeb0cee016448f805300f61b5457386b315da1cac032407b8db61e0c354870d1e4651b2032c0590e82247c02986db1cb2110c3048aed00ca2b7c49d8adc80cb2bb402c874d11e61d0448f80530db6396422186a9136e39fc5c99111014e456c4d0851115ca1204696862f0ae613da02cc67700b1014e33b805300b32bb40c0867315c9014e37c831b0f0619dc551946d15da39c456d403d923e176c570856d1e5e00f48078a4701622bb4a4880c300de38f41098b1b128e) (ReplayFast.packedGroup 6 0x1cfc2b587cf01ba3cbc05890fb1de200dc2c181bd026604347a640c182920302057c0750d4a07cc03a82b10d4a1cfc203856b0152319442490fb1fc244ac7cd40758e7e15ac03a896f1e5e251c87d88e880eb2abc807807528de344435880b10a2213340c1407580ea02bc08f8aaf0e7e15ac6d393950bde422c06e81451222450424f83e91bc5047e55780af02221ac405893950b063262057d3950b06060a03ac407201e495a02fd1ef05d9017601b8fb52191015603a805f00ba015400e87470ad650f487d8de11eae520203ac05f049209c42b58055276a1d1c02f90fb287a101c35890cb00ea05a47c283b7088e05a43588055028a047c4c0810c80eb101c358805506ee48cc79587032255017e35880af080e017c320807505ca0154a1e864d0e8e15ac49b844d0d7e0a547c24075880e19040578055287a19342b5891b00be007403a844d06ed01d63a381690aee01d41db40af880e015402f805d0b72007433c86ab06760b943a3856b287a508c31084830b09017e358805d00aa00743a3856b287a02bc02f821d1cd5017e057805f026a0154a1e801d00ba192c310413580be0154a1e80af0b06186c22a405f80be1d1c02a83b7080e4a7c47640af80aa1d1c7af85832901017e2c1814b290202c40b4805d003a1d1c203856b15920bb447f9041119e0ab47ab405d80aa50f420386af049619047ca4055803a0d7c1b0836300be0154358941500ba00dc243948080ab017c02a836306c20d7c391801d0ad61ac4a0a805d006e15d42f784eb0269017e02f836106c602bc04883bc815f0d8402f835f06ae0074203858319c61ac449e83231c7a44aca5b8f2a80bf0d841af801d00b9015600e835f06c2015402ec4070ad61ac4057844d00b6051a02ac40721961d6c20380551c7a3cac232925680ab0c8c3ad805508ba0d843c5836306be00743a384070ad606bc174957701ca3bac122405580aa1d6c1af801d080e017419181af00be03840b581db15d209dc1d6405f840a4bcc06881e480bb0d7c00e87470ad6251a02ac35f003a1d1c2b5828f128d007602f872306c20d8c00e86a500aa1a6c04a8037093e520202ac0970e65007600e86a500ba016c02a85130a2a13a4293401d8ad6113400e413586c60d7c1d78abd2281007602f836106c6101c352801d0c8204f200ec05f0e46052409a9475003904d602f836106c604fc01b405f9e7207f44e48135287a187c352856b0b0a017c3e7810d8ad6161420380b114fe4e5409e819323724bcc086851083fb272409a86a50e8e101c2b5864103fa11649ca80dd03264bca0fec1350ad6113209ad43d0e8e04d40fe8583066e187430f86a5080e082c02d805515921a4c98e420ba4ae00da0fec4070ad652e40a58458826b101c09a820b0eda50f430e8c050d4a3a3c0fe8dc2841705a43a3936903ff0a0c1db41fda87a1a4c2c186a50a26160ca1e861d180a1a940fe84551d1d07f616b943d0c2230140fe81051ce616e433c41fd8b0650f434986a5080e143495390ea83f7421c84c843d202507e6309857483cb2ba417441df8f0a0d0c50e4025840200920eac0d123e5074e4f68f74839f052460d41cd9c3e35ba0e4c1490245070e8ea809c836315b42509378834309b48dc419f9f423444a55419184da275a0c7d1cf013906368148442830b066463287e1071a1a8c469876b0d2d05ce3e3885711b23dc207ac09d02ca19dc07a818d02ca1f140b940f5830a2c140b28781031e2bec0c68b03030a2c145838ac701ea15240b28a4315ee484c2ed88db15fa21dc7d28e68831f101c09a4185831a0614581418d8cde05920c2c1730c7619ec0b2818515f6216c2f68e630cee35020c2c18f030a15e4019803502ca249c27585d7027a06ac07a87870319063e2b68f2e830b06140b280f50ce206367698b06830b05943c0818521b62b1a0c2cb0102ca1cdc2c3863b0f02302c398867b058634e40c28149000e08c44ab80f50c8612cc826867d206906160b287370b0e18ec3c08c0b0292136c1618b010e62059439b8007046240a456088b111761acc4ab889510a622f44188f7901ea4d142ef85cd0966166c2ca8fc71eea49da0bfc149079905965848149000e16ec0b28b01224e2b1c4c58227080e249c0c08aaf01ba265c1fb8921160e0c6c1828af7017a1d443ec88f908121e9469b934282f326dc73f86db01cd05965848edf02c905d6397936082cb2c240a4800702ea2bbc1a7872f229205920bac17504a62b1a0bac5bb02ea2bf42f6938b1be62bdc04e88db10b2249c7b88b07094a05940bf81a90db63cc20bac5db013905ce2ed8afc81430f0c0a480a082e319cc025416d844e2a1a07acad3007a012c59080f5162e176c58c40f5949208fc25280f5150d059e1a2802882cb12946e34161861e03da0aece1b0de1055e764834882ab15ac7b6413f8d623c6a09bc61f1c0d035e06b898e8203038c080412fa97a1992094c24d0809048e0328c48823f00ac64e410d8d62304a084cdf306d1041e8198b968203039465740f5844e0d4a076d01f06ea04e49b740cd864224a203cc3c10b4100fe01f8c2f019a04040768c3300f230b401f8c2f004226b43a888f90f4a23cc45980f5088650a422d8b8481eb27bc20386dd01ea0e2c3688e231bf2407a076c079185a03b40c08c34807f00fc6198101955e))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc40a808d01120b44113883f1b7e01dc1608829010e36d44f18a09227e04e4673413b9b6a29aa081c5db1b6a2a02078c077058223cc40a8089011a26bc4178db4818b01dc05980c5007202cc1df80b311e620fc0628013010e1682009c62300ee022c044808d013625446df894907a60ee448a801310663b1c0d48fd4818b052447980c5020603c447980c5107e36fc09d8c67142104ee04383f511c9040e03b808d1cda03fe3348976818b20fc0a489af1b7e304450440b38276040c51a80c512a601dc044808d224e28b405988f3102a0b44113880d12ee39b46da8a32816703fc059835f00ee1d34396872b1446107c4bb40b3818a254c4fc8149016503160a388f3118620fc20380ff020628d403b8087029203141af8f391c2628cc57a82ad26a225dc5168c212595051e03b80ff0e9a1cb402a8a2281ff04ec4e8807700de0224046814712a603fc516861102ea205c0b682d0828f051c1298a2c828f060403b410380ee051c3398a2d030200e44a9814900ee021c216866d0205051e519813511e620fc4619351145a347c0a480c4826b1d4403b412187f646a2081c9771caa031207fc089011a40ea062c9931b7e27e203cc78126b101de03b8a99026a01dc07f89f500f2084c50c407980f201dc51d8149138a040c4c1808b011a36fc0628e8b107e04e411388570d95040e03b8a99026a01dc03c8a3b011602240468149138a040c50c8dbf1d16210c118881915564d743398ac282070b0c37840ff80ee051c03b8a99010e03fc4c181031432176c53c80b11c3652440ce814b028a0172081c07700f215a451d40ff80f201dc51d808b011a03fc50c883d1d160c841188ac30ce62aaa07fc2c300ee2a6401485db121a29e203bc0791f9e01da059c993011602340628e8b046204e4113823b145901de5238087011602340a487370f0205a473180b302d63c847bc8e571046040c7ee80ff0766389403b8fbb03263d3c09041939366022c04686890d9e13f44958fdb1fa617f4515896906422a4a07fc43701fd040e3488d3881ff021c0738389011602344d98fd520e603fc081839d073623520b5c0b302d2291c3c0873702d6066c6fb8193011a022c7eb89b30d1214d434682e109fa24ac7dd8fdb1fa610f42ff8a2a832726cca908192833702cc523816902d626cc3ba848d0f02064e28185010ec206d42c2416b9cc61e0439b808b0112374469c86930d2237dc0f48a41211a172405385f91d3a3aa42d78f491c023a92059c1690f021cdc52380b31a721a447bc8df70b4a2902059c19302d205ac3c080b30006022404687610356069c00285b91d560f7c7908ecd0bf620ac763820d1d21064e0b4816b032616e41ef41938ebe398c0438089011a3c847bc8e5703c21a2421c83b516d6066c76383970f0e3cbc2e786e682d71e040d694d282d31cdc52380b30006023c04681690326070c0d681a9034a07842dc93770b0a3e2c52085071f1e3c940b590068387023c04587591fd1064e52381690f021cdc0a4808b011e02346fb81931fb23fbc69c8b8921aa37f429a821505c224ac7e48fc11fc610f44a98993046219d451641939bee3c8452381690f0202cc001808f011a06b40d481a503c61d5c3b090d51e4a401c2dc85851f16141c7c7816ba10617fc41541698f021cdc0478089011a3b2c2458d3902d23c846fb875721aa37f474341698112023c0468ecb09164e7c1e18ed882b7296c158836707de10cc02c413b8292264a03fc3d5131101e603c813b00fe04d62ed8a7880ff05242ed807e818b29bc6df407f9346022c046807f13fe36fc74588411086089c89788c123aa04e4200892f047629cc9a88a6a80ff1e2452a407982762a640a480870116023401f807f067a0274745813500f225a203fc4010b72295c49a89dd02b202349c683cb00fe290c4fd80c512663e220a3c149138904ee0a38149138a04ec50c8dbf10862064044808d1a4e2aac6db900f130504ee3c283f50842172c6f3819d12260e444f38d3307de1de46de813b0d221d920a3c7850292051c0abc99921ad051e0a387370f0a021c045808908022f6c3b085b90ada33646938fcf125e31d40ab815b01ea24e449186d9127d056e045808d02b6272c4f182311d15056e045808902b229644fe86d914bd055e0458089011a3d6c7858e90828f07cc0a388c9108a36fc4fd8fcf12a1051e3af89fb1a4e24bc4b8935112f504d61188675150104ce0a48bf48073449c09981490ea223cc47c88fd1166230c3d2885f0bb604d47b880650f062b340c087410db600e476480f6807306040a48443031a50a4249803909b64d1430682c50d66377c21f40398d525054966814900724a5435985b717c904d609985db026a05241618749132a2fdc378876f17c2110c150934509b6216c2dd41358ea20b0455181490d66449c47988b311861d24a70812311f21e943778f0d08863ebc0c641338292449c01f411f8f16009419a410d82ae16ea061c1c3007d03060588c99030502be20380750d4a07cc08680af0162075a057c0c3080e01d435281f324ae015405780c10e7e15ac0a581450352082c48882af1591030e20380750d4a07cc92b8055015e030439f856b1d4e030c0a2820b12222912061c73f0292245c8ec8a8f22a2056c061877e821b101c03a86a503e6495c02a80af0182) (q (ReplayFast.packedGroup 6 0x1d7c28588aa8007000c4798134800705240028227001e000c054809a800720fc009808b0022000c03f898c80070044001883f00ee36fc86389ca8023003c001883f00ee1d3439680111b7e02bc4fe4011813600744cf40058022007c04d800f105226a4002401f801e3ce404d4011800601dc008874c801f0524018800f000620fc40a809b00ee007c01a89491b7e45644a8874d12ee1cbc3968617129a41044ae403580260224046935d137e08c4552401f902a007a018c8150136184454382270292007e0818003105201dc8618948802320fc414808b011a1c441ec836f1319003e001807722b202ca002c0770302055a001c149001e000c002881500260224046894926ba26fc4a48077007204844d7400f8006001404d8149007e125c6d540038292007c002883f0136004c043808b011a26341ea83d913120d343a08003018a18445438e5f0e4e090c80f40038116023441f801307ae0f541ec87110e2a00144c480770136433c4598625015e267c35282c311f222fc008800f000611c411b89770ff620048c088670e02191c2598498803f001441f88150136004c0458089011a05244a4898d26ba0f541eb89bf131210243a08534800b20fc40a809b011202341b58dbf000a007c4a88db701fe18440a38a86803f00141b5883f0136007c11380311b6a03fa018c09b00ee1d240c0801d0b75007e41f807706d620a41ba836f02721c54388812f219e03fa002c0f106d6026c044808d0d46001400f84a7094a1f9c4198501051e3b1a00fc829000a089c1ba81391ed2021c0af80f10b0a15c4390871d0646026c351808707f6519400f91a91a9e015c55483f10ac5007e04d8031003e05b2018c6a309d238c434a401f803e20cc709401f87f6026c35180130876021c5548563021e280c21593f0800b026c351801308760014a32814b015a01c41dd4005810e20a40af809b0d46001401a80330ade06cc276861d093e1244236865f0b52273a002c0871052004c0af80f1107e36fc44d88151166026c33d808b011e0224046816b0e2a1c5c1a7801f056e407c018823b0032124c0b18127000a0db43148ebb1d3625c4535869107ce4d742e38ebd10a23ae2093c0870136007c15b8019203e022c047812d0a023be41b68fc88063021c04d801f056e256200fc34f0e2a026c0438031030a05d44d98127071a00dc543801f02d9061604d80870116023c0468fd925be049c1c641758136021c280830d02da007c4ac416d82ea01da018c34f0e2a01dc043823b006205b42808019003e05d60c089e282db023c046903706da3c92018c089011a3ad41b68004803f01dc04d808700620e3c30f82731d2a09644bb86b3003d05ae0788829102a026c0438371027208ec0b58721203e0adc09b809b002601dc044808d030225c49ae8211154905ae414801300ee0dc409c808702be026c21d87490b0a05ac15b803702ea14040c2812d02fe15dc2dd412d810e026c15b80370a0206141f083e7025a49ec0b681930e3607fa0c9c09b0ec61c9a0c2c08b011e06647f44175810e026c15b8037011602240ba81991d4505d6043809b056e00dc414801300ee0dc409c815f08761d240ba82f909161a4c1d0817e82eb021c04d82b7006e20a40af83e7025a05b43a081fe82db004c21d80770e9205fa0b5c82906e204e42c28087013605ac4d983fb030905ae04d80870116023c04685011fb24b7c0b4c1990719057e392834d06e204e4191844d1f6903c600988fd10be20a404d808705623194758809b0026089c1ba836f02720d349ab840909761102062c14901fd026e04d8077018a3b8c9a840c5813601dc0628abb00722abc4bd40c5951a01dc04d81490886449c4bd80770136206c009409b818a026c4bb813511e6230c40a80770026022404680f126ba39b4129897a81e319cc047808d1576182434240c5813625dc09a88f3118620fc0a48077002610ec037808f011a2a8407f8e6d0c1210bc5528b7f0d0d026e09a88f31186226c41f8077002610ec03787410292022c047808d0cd22a8407f835f085e0d043598685018a1dfc389809b14d5031609a88f3118601dc009843b00de1d04047808d0ada2c6c96586030d0a2a82059c66d12ed026e2ef85c6802701dc3a880b311e620fc06280f10136052441f81f702be20fc03b82c10072004a0afd02d01fd055e4f18f69135d03fe6e789ae813701dc3a48aa5013628546df81c881e3052407888f3118620a440a80ff0d4e26fc61f89f081ff319c5b78abb01fe094c4bf40ff811e0224046868505a21824113880d12ed03c607f80f0828f254440a8089011a20ba07fc14911e620fc6df80770e92048c479883f1b7e1e2c0ab40f18ce62852062c8f3016601dc06282c101e203fc3c282c31b66442209dc16d1ed103fe461808f011a1a1473383410e2a25dc3598077058220fc045808d0f0a1cf43bc840908420f6c1e48a0881e301dc16088f3118620fc045808d01e2399c1a089770d6603fc4f1897104aa1e1439e8da9141103fe461808d1cce03fa081c089011a0b42078c077058223cc41488150112023407889eb154225ec0a48443227e093c16840f180ee0b0407889710c222a1c08189630bb625a2081c6110bd2057c18893fd0f0a099a078c103029203c2081c077058223cc40a8089011a0b4411381030276) (ReplayFast.packedGroup 6 0x1844543822704963d4407e8b4c827705c40a486110316063c4798829019204ec5f9418f82e2431c0c5c0c918a506161fd81bf0372529404c819926ba0b4c14e82271f7e2fb20b8c171196a012c1298d350de234c20b8c04b0cd2012c12983cf14a601cc0b88d43191218440baca87094a094412089550fd505c60258253173634f467481710aca0b3a059c2f3016505b61288d5c82d71a8c37086911b61058e1b28ef282b7055c02cc2b107f61a940b182eb1c060ce412480590382025c0ad405985620fec352816305d609247018339012601620b1c3fb01220294055815b00b306640ca805880c306940d189d700c1057e35186df1e6901c61a7807082af032403741518b4e018a09acd9f0246337c14f837281c3362c04e8ee5007d035639f91ac8193349c06487850292100409a82c102a2038407184290402035439e927b259a1b9c0ab877d0272078c0dc40d5829204d416081510402032420080e3019e035474c81e3037204e40ab415188021e14962900f026a3c34014895f019205443a4815f084e039a0afc4010f0a4b143a486790dae16ea0abd04b0dea413a0a8c401040646f489441478ef614fc3bc41358ea223e43d28aa30d66109420080c90f0a27241df88e51f2e11a408d831b0dde176c53a40c98192044e2f691ac8193403c3c290d7270a03242b685d11e0a257c09a819709f6140c8858147022643d20a3c7850a7a46b2089c7850406237414c8112826b1e142e98e330baa1c7429c877b225243d2097ccd519a2426c6694129831e00fa093c7090dee01ea090c5f30c1d04266208b55136a00fc2ed8c25094a1bc4189863126f20144113814517d604843a8808d11e6205485d824102122ff2090c72d0ea223f442f88f3118622cc221812117fa292c55c8b550b02094c61b412182422d5401c8d27186d04863c289c907920b0461b408d839e04846ad808d024e20c447e83c90eaa1d440394127811a04846ad812f0272475465e91b526b10486046812700e61d4447988b31186048430c8d628243049c039875111e620a40948cf10292306c0468121197a04b68e791d5044e008e09c802282430234090812700e61d4447e885f025233c40a48c1b06be1f7c0c54127824205243118a5d01d504860c08073148e02360e781271aca04846ad8ba3025233c4893808d00e5049e33b81211ab62e8c01c807282432e8c0908b27174619dc0948cf10292306c6a98135024e31ba090c0730242073a094c12d00e6051c6ad815118de04a427081ce82a3051c6ad807304a62e8c09089311835051e0398039174627240c0412d8f0a29745ae89210cee31bc6b28401219604b45d14135869e04d41b783711eea089c09c823b1ab504d60fa8831105223f442b90c7157201cc33b8d64825b354c2a4878907120b0c52e8401148629546b18cbd05420f2c46e87370da634e4744810120f9049e52e812717b633c2093cd651aa60c84593803716b904861618a5d140231bc3a888f310520c4c11391cf197a03ec01440a988de02a208dc96b00722a0a081c6ad250503fe7af84830a2503ee16187410c2251d4120828f04f626e44a18f9881e344bc9fb40b381661e82001c0030f31031600181508167000c3c840ad80061e32054c0030f99026e0018794811f01542dd408b84623a847b4408983c2078c790407f8cee01fa043c07f0cea35e203fca470112021c03f8acb01162c2c046c3210f8e23d442b8e828117015c2dc8b2b164619bc5978ed314862cc2044c03d010f1e040a48087011216e460a925102922d3c1e5840102921cdc74b8be5134a1e043698df108122f4c40e8355106a20fc93d919508850226043807f02922fdc02b8781007e00dc19090db169d021e02b807f0eb216e4044808b011a3a043378af3011e021c6758c551ff633f2047cd4718ee3fec6b6408780fe015c3ac85b90112022c0468e810cde2bcc2a481f5006e067c190808f010e291c5ce408fa1563444809408d8c460524006408b80ae032c06c8a2714ca189c2ae81f51e8502263118089270a52c405040898eb21e042dc807f011231ac337834f1a96165c20090cb173902262dc8e8100ae022463b866f02b22bcc6c68d6c811316e47408057011205643378c7b1da6290c63e408980ae152439b8e970b723e846d386ff13f6518c7bc8fa312be10642fd94aa810f05642598c7a80ff188c53a80a1166616e46a68c7f029230a46b8834f0f02436c7e78bb11986505c4ad8d7f1486340202bc057009619cc167407798522ec48938d7880af015c129804a8047008c3d586ca80af2b4c02b8d2a80e30a1c85d40579a7a015c5c7405f80061cbc190912714ce0f3c7a887a30dea1d344088e1104520c0c209813911e623f428f881510be2ae40f680fb0f9a204c154935d0132542a02bcce1064224a46904053a24e33ec1908cfb125235aa024c0fd1252046a01bc54903ea238a01ac4a9047e2a1a018c487091e199a00fc7850fa61b8c073401d8a623792009c00300910046008805316690046009801102c9004e0098b410292001c9b9813923aa209c8dd8149000e129402885bb168a1ffc0578187253a2b52009c149000e004407a8eef0ada25147978d3329d628c450686cd135613ac5a2863d006e2b5420386b10162097c02f4011950a225c52a876d13c9003e09c8022800b))) (q (ReplayFast.packedGroup 6 0x3a1c9de80531b8e476428084f90eba06dc0e68e730cf1014e02581390b06030c55f8d3f10e10126351873f0ad641fc0aa8c051f6a037a01ac5db004701240118053006a01fc67d405790e2012a029c0230b72012c52186750cde372403f80871ad635246bb8ed31ae900d6011807f009200d40118a471755012633a8022806b008c33a8035010e0c8402b8d6b006e2cb201ac6770047033401a80230ce6014c63c875111fa217c47988c3107e1d0436d818f19f62abc5d58a6d0292308c02487830d52519407b8cc11aee0a8430492af15221a02029c0cd00462abc0a4818f00a62e0c8938bf680a703340118aaf0ce605240858049019a1cac3a688fd10be00d40118aaf0ce6449c4b28b6300ee1b6c3a080f68093008c0668aaf029201243368bad224e3092024c0350046033455786730292063c6118cfb18f22eac6ba8751107623cc47e8409085e20a441f885f087e48546604035819a0e240c08023019a063c1c4806f10920fec3978aaf0ce605246118cfb175633041a88f5108161ea48aa822f238a4d940bb811700d1009e30e8f4a804700d41298027006a0334011875111e6230c4598149088601846928c22804f00d4066818f00461d4447988c3116602bc0138cfb19fe33ac3968580804f033402f803500461d4447e885f11f21e9447988291166014c066805f004600d40578057080e063c037875111f222fc0548d49004e35d42a78049198102a606680350ea223f442f88f90f4a23cc41488b3016d0126217804880bf03340118035015e1d4447988c31afe35e46a6949b1a462e12029c0b71aed012613887451415003e8e791d5044e003a01ac0230092017c01a805300ef2ebc066875111e622cc5d594290926181c41488f1226e00a45b891d5293e04e4396893702c1014e066818f00a500d602f8049019a063c3a888f31052061402b803500ee09440548321144e03b2054c03504a225940764077819a1d4447988f90f4a1bcc85a854d175220a440a82d306ea01043cf405f80be089c01a80cd0292042a030c18d1845017e02f8049019a063c011875111e620540a48bf708862d3c4a78be480bf0124066818f004601bc3a888fd10be23cc40a83fb06be05245fb80fb169d012602481491851012601180cd0ea223cc414836b00ee00a46618c270069008e06681490092008c03b8149004630a40c78d01019a017c3a88f3911e6330c414812c80bf008c0248d7903020332011c0f1019a01240a480570046042c0a480cd007e07c485a4023819a008c0c7912700be2e0c3528059015e32840c085bf08e233f202fc0cd0046449c078818f016a259402f83fb03020d7c09b8741223a07bc0cc846d094e01842b1405f819a2dc42df8bad12ca0604345856b1c82179c368402381e203340248149031e33ec611805700be33040118bab064242d46b5405f8292308c0c78cfb0cf603341e780591756017c0548c7881e3089c0668049031e03e4078898b19f503c606680491ea2262c63c875101e223cc40b88591052473c1b78cc1069a0fec79c8bab01f742ec9cd8d5881f3089c06680490292063c6118bf7134a3e9c61286170d4603e43a888f901f608f4124813f15f103ee3d28c230b262d3a07cc0cd030231e47a88c22809305240c780cd04a601245fb8b83006a089c07d8f5118a9012601a80cd00921d444798829029230a4350861102da51d40c5404981fa0334350861102da51d412980f9006a089c120901f00922d8c3a8874111e631843934049819a0c8402440f984a605245a7875111e623e440a87a5030a03e207ec0cd04a605243978035044e064c07e8f51169d064e0668035044e3d44614418f819203320c5c22701db09040764185844e00d20b8c3fb06be10ac1f589e1056a065407340cd819a2ecc0b4c0af0b75033602b80cd2092360c52a8d730a921e1468181490eb630ac53d832102d235ec252829324265024471863911b210240f68227102a20a46d7818482d33bfc37940cd829230ac662835102d2360c3c18673155e1aa46bd8bb303e608c468191cf105a209c41488b7118246ec42b939300e61cf406680a31b0105a60a48c2b198a0d440b48d7b02e22ecc358900f015e340c2b48c810046089ca638fc500e611c46c040238046239a0b8c1691af635cc0a48c2b198a0d440b994171a063c346c041699ae633140a48c2b00ae29ec12984a50d5a349c1498bb30c72340c11392130f96473a0b0cd4900722e72054c0570ea223f442f88f90f4a0e248608f5315723564909851f0a9a0c0c0e3841b14c602a2085cb4f0072308a066ce410e7a1a8c83f8161107502ae08590ea814b042c146404b95a6012a04cc0a501563cfc1af842b14b605a4717404b8096094c066804b02e21d444798829013200a4a5e84a503160a4c2ed8a87184e02720c5d4bd094a0a4c5438227239e0d4c655409982e2062c3a888f3102a052402580cd133600fc5a684430bb600a42528c0717c60a4c52482a1150e16ec11390e505a202641ca418b819a055c0b840cd819a012a09dc00f23a902d63a888f311fa217c47c87a5105222cc05a40cd819a04ec30880fb150d04ee066861128ea04ec0b8875111e620a43a08a87044e0dbc1a68b9882770524308947916990336339813b02e20b3c0c58c63153603345b0418b827605c416781490e5e) (q (ReplayFast.packedGroup 6 0x20a4478804b019205240138f9b0236176c0948d05007e29f46c4809d018636140238229121643046ac83510e5615142a6840f113a159c001411b8032009c6e04111800e03f42538225012a042c08d811125b639cc29a84e91cc9046e2538095000e129c24f8e3d01921d247cd811a8223129c04a8007093e38f4351874909f2156c2ac81710222046e6e891251be9044634c851909c5025635180190ea223e43d280c9004e02540158a2f12e648cc5b2854121821bdc55340fd800e46b405789370ad61d1c0a5814501fa1a8ca0a810a81fb46b449b8139015e1d444798829029200a40618035029604e42b58019000e1ffc42d88e90356136c48d92cd01f9042e112845906be3172084c56d0045041e3a888f3105205240148035025100663a888f90f4a052412982470d5a19a42528227048209443398019027201a47a28065088609bc08440fd804e1d4447988c3029204bc75f80650886426c61b40138ea223cc41481490e92004a03bc0c90ea223f442f88f90f4a009c5df80771a1d03ee0148b7481eb2bc409080e681c326c4220818703da0382078d4e70045037e06e86b1269e0fe44cb82ad016e060c0888703018102de24f80b68033505400c40cd8292021a013c0270e9205a2013c0c9004d02462e8802280731b3401140278072009a03ec31f0819009e3a48027012202742ed802301be01f43a48149004e02740c087510bb6008c2b68b4916f61d0447c87a511e620a44598b7901da012c09c8f2f0b762d2c1b888e919ca2dda048c1810e821d4447c87a511e620a4459814900fa009c3a48091019a008c2b680f1009603b409c8a171d7e152422186ed1e5e1ad45aa85bb123623a2076c56d26124de4191844d092638f4076862481e31d2406fc7cf0b7503362ed809183021d444798829116623c43118149004e00fc08d80c3025216fc09c8bb7064602445dc80cd0c0e124ca4e89370e5a2e7a048c6d10ad61a2a03ec0df201622cc03e9309012200bc3548f410072124ca14897c80fb060436d80df201622cc0138623007201f40058b792852176c24980f9004501f606f8181201600e4354866d0db61e0c0a4875111e222cc31180f1092603d407c807d1f6e05e207cd2cd0ada4de469981b51e6103d65e2844281e350a485740138026030a06fc181004e1e0c36786db28da057c21b850e804f188c0c0802901be046c3a481490042262c11381370b7615ac013904081bf176c109802280270084014809d06a204e42de801301921d449bc88f3092622cc414883f239e03345da8d871a0a4a748ca840f02321772066c23128522ee2053c8fd10be23cc40a8029176a34146c48e7b15720d6c6f5935c802700a404e8021152a364c5dd8013003f41bc2dd801f1a26052461e85bd12de17b43ff8d8b19ae061c05384090c5a367c0578bc300220334a2440a781be099200fc149201e007c3788cd6803f007c6f985ba803f362c02594e11b3e0f3c2b68401187a2ab43b787851a663c141988d9d194e007c1018a1d014e10240df8139190d007e3c28aad003e43d4039853d1da63582076c603163503860d881b6819b362c01180cd01bf07d45a040cd819a052461e40cd90ba22b442b883f1b16335c16183510ada012c1c285df0d9a28340c38ca707b101e603c808e816f129c6f740b58bb63542054d0a5214217147f240999356041a028c133016a33d40548cef013202dc0118051046220845c040b78bb633b2028c0b519ea02a46779049193e0d443878fc50926014467940b5815233bc374814917ea33b405a8b810462176c01186f1193e0d443878fc5092639a467940b5948e0262054c675013333dc0548cef0e920262054c75111e620a4512814917ea0c4c1138375094a04e4149921902e902660998cf7144a00e40c08b810ea2101c4798829016a33cc35280a91566473c09c8c9f056202640eb82e8815333dc3a888f31e7202a464f40b599ee1d4447988c3116600e430c8b80815305245fa8227107e20a409d40878bb600fa03fccdf013a32a45be8321046218ac969407d8046176c52a803f176a2e7c04e8607101101de6cd8f711b0d01be0a4813500fa020435a80e11a3a05cc6ce40618bb6030a003c00700c2055c034c4a5297a0a4c0ba8ef5036631946d3816a80c319cc003c181019201bc0038d051ee633bc01a89ef0959001e0a4800717ae012c641806116ce42dc648878300d22b346264069809603240378149000e2f5c03083cf19062d9c85b8c911a1a0d743a88ebf11fa04e442f85850cda14046278069063613e473940698d9e10fc78b840903da194c42783df036d01860ad854f1899001e0648749000e018420585bb015e3fd49f24061800e46b40578bb516ea25bc01a40538bb61dbc01140078e5e05243a788f311fa20fc42f8053000e2cdc37a8f5102723ccc07a815d0069014e39780c90e9205243a788fb115a23cc41f8829058601bc8d6856b1e5e014c39f82c300921ca433c86cf082d014e0bf805280bf3f8471c40538d46014c764912a80a715ac79787cf0e7e014c92c8fcb08b2187c0a28f9b05f2061c1ea838280a715ac79780490d461cfc391805311da34249c38dc717d21a5434d8e87035206bc1f181eb02d5014e2b58f2f00921a8c3e7873f0bbe17d42fb85a300a651947da87690365014e3918f2f0d46) (ReplayFast.packedGroup 6 0x36a00fcaaf2092009c339800300ea08c403d8351009602b433680730c0a1d0400f94e301da124c011893700c9007e3549049004e2abc0a4867300ea0444093906b064638f40018231015a01ec07e866d0db61d043c188b1117646ec42f85db01ee008c00f80e1027a10241358dd280eb052433680732092009c33980fd00064b3435486db0e821e0c9c988bb10be20c48e7812900ea176c09380f7004600dc07c856d01ae124c477834709b61fc438640fda0921e0c86d8677020e03f40a480d50cda01cc0538673124a000a083c78303ee059c01387410db619cc2128aa314421b1c03b86f9023d03d60e9807c80cb158403240ef8bb602b206bc741110e1b6c07a4077829200dc001809900ea01dc08540a3843a09d2013c677004e00dc0868027006e0b9c5578027006e0d746868ec90ab613e42dd873f0ca616b406b87230c3e1614797814508d9009ea70802680ef08c48e7882d104e23048dd83510145009e3c1802700fa176c01182fb0b75009e03b812d0ce605a433680730dd203bc05680a7010a009a077c003025e041c00186090266008c7e8812f04620a841a88817108223146db82cd04aa4654a1082ff01de062420a8ed0826708c41a8856d204a2104462825510960bfa097c21f1bb104b60a48673000601dc0b4866d00e619ec01f80c9008e045406a90bf1082210c45a88c10bb60bfc966802309b6346c94a407782d205243368073019a01ec03b8673000501de03b8609011504861a8834f00ed04762f68022804b475403c401f8ae2400200dc01b0049000e001801e80ff000c03f406f800601ba08dc0030269020600180808023000c008408580060212039c00300e504560018eb28227000c14f41118006382a085c003138d041e0018a3681fb000c65440fb8006342a06ac003180503360018bf08193000c5ef40b580062f2a056c0031775029e0018b8a8133000c4c240958006365203ec003191501ee0018b7c80f3000c66f40778006314203ac003143501960018ba6808f000c5ad40378006019468e8047006d019600187850802364c0238cdd0292110c69390db259a007c5e48da50462473c41685db0f4a008c0258549078e1bb2023c0031f7a067401485ef0006084c014907b1b4a29544b78d69033a05740018c9b0f0a499c36685f30ed2004461c817f25e6293201bc0470006364c3398da504a6012c5e48321006e0042023c00319ba0524221801f1b26011c2ed8409004616743c18da502e62f2403a85ba808f000c6c981490886009e2dd80198006176c01180110ffe07d444f40138d5a0efc13f828b094a2332007c4c109ca15d2005c4a50d5a4e1c26091b12241001e2e980228007035400180fd093e129c00c8007009603240138077001e0b0c014800b0bb6008c9848e3d1636180c0098ca5216e335400c80272612001c02585ed0be617c43368cbb0666334403d893a8027035403e800f0032009c00387510016176c01180fd094e127c9848e3d1636180c2b6804b00ee177c478889511e6230c41f814905421a1426d85d71172061c48d935507b230dc38b885b229a3062005c07d0ea223cc0648019004e003c00182c30052035441f8829029200fc00580c3253a0d4409c80a7002619b401180cd1b09003e0648019004e001c0a4800f1a0a00fc5da854f00f20272007c0190ea223cc41f8829019205240138095008e2fec0078b86808f0254025807d0032009c06a800301fa127c25380070ea223e445f88f3107e20a41c4814900ca25cc5a9896d1c7a473c1a88ebf0546011c04c866d177a1cac3048f030abe04743938621040e08e43fd9181015a38142578646813300640138095009605240328b531d7e04e403b85df0ea223f442f88fb115a23cc41f8bc10bb60e144948023087a0382032c04b00ee177c0648019004e1d4447d88ad0292153c55780651f260e1204ac0030032032401380fb080e495c03e80770bbe03f424f84a70032001c3a888fb115a23e43d2804b004e02645578cd516960e1466881ed012a387440f9394813301e4003407d80ee01f4089802280fb00640018027013101de00c8027000601f401180770133176c6c340778006026405780290032009c03e802300ee1d44479883f029202d42ed8087070636141a8929d019b170478140b5813202bc03e811b0045026603e80b5004501f67b980d5000603f425380190ea223cc41f8149004e15b454286cd0132061c87d8947163e2a1400c875111fa217c06480270e9201f40668165194a02748a284090c5903362b685d109ce4c247d8807d0666001c06a80fd094e127c71e8b1b0c062a14001809921f6251c26d86cd030e1d4447988c3019a032400c802700061d4447e885f11e620fc41481491a1e110c6c38bbf167e473c9aa82c525a5033633f807b8d6601ea03ec07700320e1a03bc0fd094e001c03b856d1236026203bc0c90032009c001875111fa217c47c87a511e620fc40a804b004602d40578029020e37fc06685db070601dc6828a7d1b122ed435b807d045e4a741508ab91dc24d7205acf730032009c05a40958032009c0018007070601e4014408f9356008a001c0070e82000c2be80fc8007001c3a4808f000e089407e849f094e02540858e3d0da215ec39380230c06044408a80fd093e129c00c875111fa217c47c87a511e6)))) (q (q (ReplayFast.packedGroup 6 0x491200cc0030b75005e06d8510802703dc0254011828e1c1a007c57f034604bc048400b820e2f7479b4009825e0b640838007a15a3f9c2e290a8800702bc00780030ad61cfc02f4003829202bc2dc800f003e004400480030016001c00980f9022600a40914011803e00242dc800f0006002c2b58493126e04e479780af0022181c3028037009201ca008c0b501f202b401f808b00f900260a48017003e00240f985050a1213ec49b814500223bac9378533149d00466d385b9000e15ac00840098b72005c2b5801f000e0024282850909f624dc6d38d11028a00467f680ed023a0242004c56b1e5e005c004915f157d002600585b902fe003c00b80af003e004400380031b4e344400c8ff31c3200240be917b1e11005e00e85b9001600840a4800f000602bc0038401003e1cfc0f987850d4634e401280170226011c056807b00621024227880f11b21bb43598a4f0bb60472018c785003e003c2dc8007001602bc4af89db03be40743728678804b00dc81c811502423f12010c01d029216e40079047015e100408894ad0cf21d0c2008262803b16e40a4800b02fe411c003800b0b72003c00180af0033005c02380ad00f6029c0428018802f007c1188020802700fc07a80ac801f24f4a5e85b9048e016c005814d047e001c0ba94af2621002e2dc800b080200741df84250f0a004c234400b8016052c005801d095624da005c01d127a051409c801d0292015400f94bd0d5a0c4c2528007047e2afc019803721a21fac334827b05160a3c0078073001618240fc84db00ea005c081915b035206bc58e83190d6619fc4628031225e00940e4401780e600443a38d110aba369c08280d101da1b9c0dd80170eba00d43bb4027804e428a019c0690039009e726810b215500760a485b9006600740a58145000e1d1c02a856b003e009c64486a322562ffa013c01f0022000c09c80370c0e0164013807300de046c0188681022a01fc8ea87cb00a500c646288c3225e236402180c2804f052c09c881f04e23e340188027118a01d4897806080b352cc03b40318296207c7c68027171a00c2029c003006e181c03989a700de046c056804381f21bb2019c033077e1004a5683791f5500ce2c1801d8b72007c019805500061d1c2b5858502920044249801d008e026405680f9000e01ec02188751152236409486ed1e5e0c8c71e87270c06189445d85db106247540be86010bbe03c404780810d7e01ca021c8b329c650a4039803706461b4200ec14900aa010c003801d0199010e00182310f8e23640038003006615ac2c2849300aa1c3c008809d00fe03e484e86ec80670154001856b0b0a052424981230226001c014c70f00f1007602383cf0041005604b8022800f005400386a30051005e23d8001002e18fca4c8f9c802b00540038029003e05240f9801d248219a400380290066021c0038003053a00a401980430462176c04a80fb00e201f2021c007005203bc019401d800e00a40f9803301de001c01481f3003a007c00a804300d2000a021c073000e00a401985db270201f2019c3fb24ae014c084802302c63a9c0648f9a803b001c0a481f3003e011c091803f01aa0c8400881f501f2238a00ac3fb223a001c0148e13056e3c040cc874106be11b400e842f002a3e441408279077500762b58f2e800f001c35880b121b61d9c00e809303320f9c1f28042803b0fec05881bd0bde1ac400384330862108400e925701be0514073911b018d00762f78007084251ba003c01d000e0b5492680de800f007415682ab249a016433d86b10162037400385bb0e7e02dc02e85f5006602f205bc0b10d620ab492683fb0bde2f441f480ff12f100ce81380c70a2200cc095405d91c2436c35882ad249a007c08780b70181001e35882ad055649341fd805307da17bc32d8367018e2944003401da1160fec1f5871f07de0654926832d04be0ce400e877f0a7202e405d401d803a14dc05d405980b200da021c99701fe2d5a003c08f000e010c02e412f825e42c205ac0b5134e048a09bc605134d04d676d90890596411a099cfa102ee405a097d0b30b8a3faa096c1dd0e0d035e084809080cb1b7c06b80652391012e26b804a825313640254127895e012a08fc4b100950436267804a82171344025410789a6012a07ec495009503e62a4804a81ef12cc02540ed8b7a4502011c5d7004503862ec802281b713bc01140d789e6008a064c4f5004501d6275802280cb17c40114053833a008a021c579004500d60f38150803b024c00e40278ade1f9200ac7410029008601082c3007e042c0294021824600fc01b80210d661ad4039873d004e3c1c2ed94eb0045009e06a8123006e008435a807305860454066803f0bb6008c02580350086484a010c2c3022a00dc09180cd007e009c06a85db00463d4c010804391b2396c0644027807e349c001804b1d8a5082010c0370586033400f812301aa15b42b280731236009c01185db004100d62b6891b004f15b47978042803f19dc0a480fd0cda01cc8248027155e19cc00192cd0db61d0400f803f019a042c0238127006a124ca7188b11176176c45e885f004603dc2b6830b006d00d682480270292042c01f86db01f200d200fd2cd0d5241240138aaf0ce6000c3368073029201d40888231024e01ec00f8139036a475428a882d0926) (q (ReplayFast.packedGroup 5 0x14028404f800a10e2025c005161d01260028b12808f00145864045800a2c42021c0051a2d01060028c5a807700145af4039800a2f3a01bc00518b100ae0028c5e804f1d6400c401d800a315a007c0050032009c010802b001e015c02681910b0a06dc04487b4801f00640028021005642ac00180271e76003c3a980371c9a00ec00e946f260a010c07b8b3900723fac08c81410fa21f5c3f487b300823e840e5928c8083001453f930528de003c0a480408087001453f930528de3cec01d80030292003c01c8feb023205043e887d7230e1ecc4838fa10083076438589f300c642242038633211e411a01cc003001e27a40d28e5d1f423b6c07481172799007601b8e4d202e03cc0138f3b0076003c00e8feb0232491200ec00f0006405c01380371c9a03cc79d803b13d200747d040378032008401590ab00d6000c0138f3b12960134148829724da3b6c33a8285208e422480b80410142000471d89d504122d1c3de8fa1024e045c04d402b8032000c579402780321d4c3aa80270cde4e9c9f180030995009e855806b0b06428c02b804d235e00dca358291052e3b6c14290171f4203a482381352112011400081c505e62d1c08f809e801f010c01583f30006003c87c8583004d003e00280030072405c015804307e651bc2bf800f034604b4011402b8006006401c901703b205bc0a7802b02620d8c39d87271f2a028201cc0431c9a05f454f8f3b0b06049402b91f10b5643e44f4812f0071010e00c8035008604cc79d804f22de42240268edb28d603a40018fa10b06428c022866f050a0a440e88001208e42ac1048b4705e63d5423a811f018a0982021c0190b7200644a589d50cea028201bc00300da033ca354035803200140c8401581c6034c0728531002900ce00c8759005a3b0c08590108063006457980f7005900a603291b0804b19d400c401b8106006200ad12301ad001600c87890eb2100446e8005009a2c5414b90ed28d6006c4018a5526ed001600c87890eb223743a9867721ae19bc00284010006009400a8029006200cc74f855d0a12050c52a90db09f6039408082bd08d211ac13f828b0d3a068c003c007015100ce00c8029000600143ac866f0ea61e241e28057099229543f74031800a0de2014c0190cee00141bc8920802b00643c4875911ba0052012d0eb274a015a00ac019021200543a980d71cc63a62002c01908024e3400c866f0ea61d642008583139a15f43c488dd124202fc01480250bd60012014c019080218d43a9857d0f12432c02f402580321e2487387fc800f0b64085800680231b0c008927d0e0d00863378018802b024c00a401d822e) (ReplayFast.packedGroup 4 0x3c02b8583001500660098021003200f400f8b3916862cf40b9806d15a100660098021003e000c046801d003200a464a8c8502e601b45b440298006023400e806500b2007c0ac8f9d00523d9c0fa8a890056003c6d381d5003629540278e768057043408381d31bd23c7c5db4029806a01dc6f48107001d006600f80211b0a32346cb81f502b203e400c401d803e05245ec806f00fa056400ccf6700ee003a009c01300060142009c0190042011400f80470092012c07c800f0026124c2ed80148027004c43d94e2802b007c0ea8da700b201540108109002a00740518069005a008e9ac805e803b007c02c86a301b600a200cc587004205240118041003a00e401b801f005603e403280f7001e3e74038801902ee04dc036803a8047161c0108159003e015402c80651f3a03dc021800f1b4e07540388a5500e601a400280a524f6036c084931b0356008a021c04301f2014a03ec03f01f23102016c55d188e34a2008c08d054a2c92002c00500210066016801880f703ac00c4079800a4c1203bc0050342006203acfcf003101ce0028bc7003101c60028d1080df0014525406d948e0062035c26d003101a60028d1480cb2bcc00c40639d020062030d4b100310176002946e80b73de400c40598f02006202ac7370031014e0028d0680a3))) (q (q (ReplayFast.packedGroup 3 0xc00f860b002e03e46a88c6d0c0a022c0368b9e802f000c00f8c731abe1814045806d1749002e00f80ab014a016a000c58700b2015400f801900420004018807900ee01ac02e807520e601a400286a3002d00062c38001003203dc01080651f3a07b40058f37022e0dec76b804d1bb63922005c587003e0084032801901ee016402a80130b0615fc1bc80a30016015c6d3801b002a0a6c0118004801715fc14b8b1503f603440678075009d0006010858700ca006407b801302923e74033815302b2002c018817703ea05ec79b803f190639242c18807050a0a5c84f8235045a000484380fd0165002e01a80771c92) (ReplayFast.packedGroup 2 0x1a005c001029200940064009800205244a5800c8003000c000400580120382000c063004a00840a480130032007c000800300ca005c007800b00e200146ab8b2903ea4c6c2c18032800b01d400f81490032000400b800f00e2002c0ea8da70006016402a8021000a01cc00a86b30926160c98d8010802f)) (q (ReplayFast.packedGroup 1 0x40a4800300f50016003801f012600bc04b80cb01b21574012857d0006018400484c50009001e001800b0006024c017809701b201844a580d7098a) (ReplayFast.packedGroup 0 0x138025000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41292 : (runProg 6 (evenMask 217) (s41292,get4 s41292 0) p41292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h100 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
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
  have good : Claims4 f s41292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7420,(R u1 Z3 1)⟩,⟨(R u78 Z787 78),Z4392,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5349,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6779,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R Z165 u20 20),Z3665,Z7653,(R Z165 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4651 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6894,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z4820 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1957 102),Z5629,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2917 116),Z7076,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4246,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1337 u122 122),Z5238,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2171 106),Z5833,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7219,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3547,Z7465,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4424 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1583 127),(R Z5390 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2556,Z6801,Z2556,Z2556⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3750,(R Z7742 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨Z1032,Z4679,Z1032,Z1032⟩,⟨(R u102 Z1744 102),Z5513,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2803 126),Z6921,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3990 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1197,(R (R Z4847 u76 76) u100 100),Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R (R Z5680 u100 100) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7108 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,Z4282,Z651,Z651⟩,⟨Z1377,Z5279,Z1377,Z1377⟩,⟨(R u108 Z2219 108),Z5864,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7515,(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z4482 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5409,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6834,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z312 7),Z3801,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,Z4722,Z1075,Z1075⟩,⟨Z1802,Z5560,Z1802,Z1802⟩,⟨Z2838,(R Z6961 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4038 u76 76),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1224,(R Z4892 u76 76),Z1224,Z1224⟩,⟨Z2030,(R Z5702 u100 100),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7138,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨Z1427,Z5300,Z1427,Z1427⟩,⟨(R u46 Z2302 46),Z6731,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3378,Z7301,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R Z7591 u28 28),Z87⟩,⟨(R Z938 u20 20),Z4610,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1650,(R Z5446 u100 100),Z1650,Z1650⟩,⟨Z2657,Z6863,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3831,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R Z4791 u76 76),Z1119,Z1119⟩,⟨(R Z1895 u38 38),(R Z5590 u100 100),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u127 Z2866 127),Z7011,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z517,Z4222,Z517,Z517⟩,⟨(R u121 Z1276 121),(R Z5210 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7188,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1481,Z5327,Z1481,Z1481⟩,⟨Z2402,Z6750,Z2402,Z2402⟩,⟨Z3428,Z7346,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R Z7434 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4399,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5356 u100 100) u112 112),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6783 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3689,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4656 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1700 65),(R Z5491 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2748,Z6900,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z366 71),Z3911,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z4824 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1966 102),(R Z5634 u112 112),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u116 Z2923 116),(R Z7085 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z615,Z4255,Z615,Z615⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨Z2200,(R Z5840 u112 112),Z2200,Z2200⟩,⟨(R u126 Z3303 126),(R Z7228 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,Z7489,(R u65 Z27 65)⟩,⟨Z869,(R Z4442 u112 112),Z869,Z869⟩,⟨(R u127 Z1589 127),Z5394,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6810,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z3759,(R Z7748 u28 28),(R u102 Z289 102)⟩,⟨Z1049,Z4686,Z1049,Z1049⟩,⟨(R u102 Z1757 102),Z5519,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6931,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3998 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R Z4873 u76 76),Z1206,Z1206⟩,⟨(R u7 Z1996 7),(R Z5684 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z7120,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z683 78),(R Z4286 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1386,(R Z5285 u112 112),Z1386,Z1386⟩,⟨(R u108 Z2223 108),Z6714,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3339,Z7258,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3608,Z7532,(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z4494 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1634,Z5415,Z1634,Z1634⟩,⟨(R u116 Z2640 116),(R Z6841 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3809,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z4772 u76 76) u100 100),Z1082,Z1082⟩,⟨(R Z1815 u100 100),(R Z5567 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2850 u63 63),Z6973,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z483 78),Z4191,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1228,Z5194,Z1228,Z1228⟩,⟨Z2047,Z5790,Z2047,Z2047⟩,⟨Z3071,Z7147,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),Z4314,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),Z5308,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,Z6735,Z2332,Z2332⟩,⟨Z3385,Z7314,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,Z7598,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4626,Z943,Z943⟩,⟨Z1654,(R Z5452 u100 100),Z1654,Z1654⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6875,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨Z1126,(R Z4795 u76 76),Z1126,Z1126⟩,⟨(R u102 Z1900 102),(R Z5596 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2878,Z7045,Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4227 u112 112),Z535,Z535⟩,⟨Z1282,Z5217,Z1282,Z1282⟩,⟨(R u57 Z2102 57),Z5812,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3245 127),Z7194,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4354,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1490,Z5334,Z1490,Z1490⟩,⟨(R Z2427 u63 63),(R Z6754 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,(R Z7356 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R Z7445 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4407,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1558,(R Z5360 u100 100),Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z6790,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3694,Z7707,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4662 u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1706,Z5496,Z1706,Z1706⟩,⟨Z2761,Z6905,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4833 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5640,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,Z4262,Z625,Z625⟩,⟨(R Z1363 u28 28),(R (R Z5251 u100 100) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2208,(R Z5847 u112 112),Z2208,Z2208⟩,⟨Z3319,(R Z7238 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R Z7502 u28 28),(R u65 Z31 65)⟩,⟨Z882,Z4451,Z882,Z882⟩,⟨(R u127 Z1594 127),(R Z5399 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u116 Z2590 116),Z6817,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3775,(R Z7754 u28 28),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1058,Z4699,Z1058,Z1058⟩,⟨Z1771,(R Z5527 u100 100),Z1771,Z1771⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6939,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4018 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R Z4879 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R (R Z5689 u100 100) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7127,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4294,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1390,Z5289,Z1390,Z1390⟩,⟨Z2228,Z6719,Z2228,Z2228⟩,⟨Z3353,Z7271,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3612,Z7567,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z4506 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1639,Z5429,Z1639,Z1639⟩,⟨(R u116 Z2645 116),(R Z6847 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4779 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1822,Z5572,Z1822,Z1822⟩,⟨Z2854,Z6983,Z2854,Z2854⟩⟩,⟨⟨Z496,Z4199,Z496,Z496⟩,⟨(R u57 Z1242 57),(R Z5201 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u38 38),(R Z5796 u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7157,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4319,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5315 u100 100),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6740,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,Z7325,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z4634,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1658,Z5477,Z1658,Z1658⟩,⟨(R u116 Z2703 116),Z6886,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3858,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z4801 u76 76) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z5620,Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),Z7050,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4231,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5227,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5820 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 Z3255 127),Z7202,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z765,Z4359,Z765,Z765⟩,⟨(R Z1498 u125 125),Z5338,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),Z6759,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3449,Z7370,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4415,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1578 u63 63),Z5384,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2547 121),(R Z6796 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3722,(R Z7734 u28 28),Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4667 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5503,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2769 u125 125),Z6916,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3985 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R (R (R Z4842 u76 76) u100 100) u112 112),Z1177,Z1177⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7101,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4267 u100 100),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1370,(R Z5255 u100 100),Z1370,Z1370⟩,⟨(R Z2213 u44 44),Z5855,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3324,(R Z7248 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7507,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4462,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1600,Z5404,Z1600,Z1600⟩,⟨(R Z2611 u122 122),(R Z6829 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,Z4710,Z1070,Z1070⟩,⟨Z1788,(R Z5552 u112 112),Z1788,Z1788⟩,⟨Z2829,Z6950,Z2829,Z2829⟩⟩,⟨⟨Z440,(R Z4027 u76 76),Z440,Z440⟩,⟨(R u84 Z1220 84),(R (R Z4884 u76 76) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z5694 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z7131 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4299,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1421,(R Z5294 u112 112),Z1421,Z1421⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6724,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3372,Z7284,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,Z7581,(R u65 Z68 65)⟩,⟨Z917,Z4599,Z917,Z917⟩,⟨Z1643,Z5437,Z1643,Z1643⟩,⟨Z2651,Z6856,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),Z3827,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z4785 u76 76),Z1107,Z1107⟩,⟨(R (R Z1844 u44 44) u52 52),Z5577,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2859 127),(R Z6995 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z503,(R Z4207 u100 100),Z503,Z503⟩,⟨(R u121 Z1268 121),Z5205,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2059 102),(R Z5800 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7166,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4340,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5322,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z6745,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z7635,Z159⟩,⟨(R u84 Z998 84),Z4643,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6890,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z4814 u76 76) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1951 102),(R Z5625 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2911 116),Z7062,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z548,Z4238,Z548,Z548⟩,⟨Z1317,Z5231,Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z5825,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7207,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z779 u14 14),Z4371,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 Z1535 126),(R Z5345 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u112 112),Z6767,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3472,(R Z7413 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7424 u28 28),(R u1 Z4 1)⟩,⟨(R u78 Z798 78),(R Z4394 u112 112),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u126 Z1544 126),Z5350,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6780,Z2507,Z2507⟩⟩,⟨⟨(R Z166 u20 20),Z3666,Z7673,(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4652 u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1694 65),(R Z5488 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6895,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z4821 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1960 102),Z5630,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2920,Z7077,Z2920,Z2920⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4247,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),Z5239,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5835,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7220,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3548,Z7467,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1584,Z5391,Z1584,Z1584⟩,⟨Z2560,Z6805,Z2560,Z2560⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3754,(R Z7743 u28 28),(R (R Z272 u14 14) u38 38)⟩,⟨Z1038,Z4682,Z1038,Z1038⟩,⟨(R u106 Z1746 106),(R Z5514 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3991 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1202,(R Z4868 u76 76),Z1202,Z1202⟩,⟨(R u7 Z1992 7),(R Z5681 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7110,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4283,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1378,Z5280,Z1378,Z1378⟩,⟨(R u108 Z2220 108),Z5866,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3333,(R Z7254 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R Z7523 u28 28),(R u1 Z41 1)⟩,⟨Z897,(R (R Z4486 u100 100) u112 112),Z897,Z897⟩,⟨(R (R Z1630 u30 30) u64 64),Z5410,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6838,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z4723,Z1076,Z1076⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨(R Z2847 u63 63),Z6963,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4042 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1225 84),(R Z4895 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,(R Z5703 u100 100),Z2035,Z2035⟩,⟨(R u121 Z3058 121),Z7140,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),Z5301,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2304 46),Z6732,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3380,Z7308,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7592 u28 28),Z88⟩,⟨(R Z940 u20 20),(R Z4621 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1651,(R (R Z5447 u100 100) u112 112),Z1651,Z1651⟩,⟨Z2658,Z6864,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3832,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,(R (R Z4792 u76 76) u112 112),Z1123,Z1123⟩,⟨Z1897,(R (R Z5591 u100 100) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2868 127),Z7017,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z518,Z4223,Z518,Z518⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5807,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3242 127),Z7189,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4347,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1484,(R Z5328 u100 100),Z1484,Z1484⟩,⟨Z2408,Z6751,Z2408,Z2408⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,Z7436,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4402,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1554,(R Z5357 u100 100),Z1554,Z1554⟩,⟨(R u57 Z2521 57),Z6786,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3690,(R Z7694 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4658 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u65 Z1701 65),(R Z5492 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2749,Z6902,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z367 71),Z3919,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z4830 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1969 102),(R Z5636 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2924,Z7088,Z2924,Z2924⟩⟩,⟨⟨(R Z620 u14 14),Z4258,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2204,(R Z5841 u112 112),Z2204,Z2204⟩,⟨(R u126 Z3305 126),Z7230,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R Z7491 u28 28),(R u65 Z28 65)⟩,⟨Z871,(R Z4443 u112 112),Z871,Z871⟩,⟨Z1590,Z5395,Z1590,Z1590⟩,⟨(R (R Z2585 u54 54) u58 58),Z6811,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z290 78),Z3760,(R Z7749 u28 28),(R u78 Z290 78)⟩,⟨Z1051,Z4687,Z1051,Z1051⟩,⟨(R u106 Z1758 106),(R Z5524 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2813 126),Z6934,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4002 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R (R Z4876 u76 76) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5685 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7121,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4287 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1387,Z5286,Z1387,Z1387⟩,⟨(R u108 Z2224 108),Z6716,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3341,Z7260,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,Z7541,(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4498 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1635,(R Z5424 u112 112),Z1635,Z1635⟩,⟨(R u116 Z2642 116),(R Z6842 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3818,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z4776 u76 76),Z1088,Z1088⟩,⟨(R Z1816 u100 100),(R Z5568 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2851 u63 63),Z6976,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4194,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1232,Z5195,Z1232,Z1232⟩,⟨Z2048,Z5791,Z2048,Z2048⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7151,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4315,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),Z5310,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3386,Z7320,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,Z7605,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4627,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1655,Z5473,Z1655,Z1655⟩,⟨(R u116 Z2697 116),Z6877,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3840,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,(R Z4796 u76 76),Z1127,Z1127⟩,⟨(R u102 Z1902 102),Z5617,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2888,Z7046,Z2888,Z2888⟩⟩,⟨⟨Z538,(R Z4228 u112 112),Z538,Z538⟩,⟨Z1288,Z5218,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5817 u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u127 Z3246 127),Z7195,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z754,Z4355,Z754,Z754⟩,⟨(R Z1495 u125 125),Z5335,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2438,Z6756,Z2438,Z2438⟩,⟨Z3443,(R Z7357 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R Z7446 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4410,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1559,(R Z5361 u100 100),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,Z7712,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4663 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨Z2764,(R Z6907 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z386,Z3963,Z386,Z386⟩,⟨(R u71 Z1172 71),(R Z4835 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5641,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4263,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1364 u28 28),(R Z5252 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,(R Z5848 u112 112),Z2209,Z2209⟩,⟨Z3320,Z7240,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7503,(R u65 Z32 65)⟩,⟨Z883,Z4455,Z883,Z883⟩,⟨(R u127 Z1595 127),(R Z5400 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2596,Z6818,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z3776,(R Z7760 u28 28),(R u7 Z302 7)⟩,⟨Z1060,Z4702,Z1060,Z1060⟩,⟨Z1773,(R Z5529 u100 100),Z1773,Z1773⟩,⟨Z2825,Z6940,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4022 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R Z4880 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2013 71),(R (R Z5690 u100 100) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z7128 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4295,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨Z2233,Z6720,Z2233,Z2233⟩,⟨Z3355,Z7272,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7568 u28 28),(R u65 Z65 65)⟩,⟨Z909,(R Z4508 u100 100),Z909,Z909⟩,⟨Z1640,(R Z5431 u100 100),Z1640,Z1640⟩,⟨(R u116 Z2646 116),Z6848,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4780 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1825,Z5573,Z1825,Z1825⟩,⟨Z2855,Z6985,Z2855,Z2855⟩⟩,⟨⟨Z497,Z4203,Z497,Z497⟩,⟨(R u57 Z1245 57),Z5202,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u38 38),(R Z5797 u112 112),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7158,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4322 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5319,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6741,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,Z7332,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4635,Z958,Z958⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6887,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z4807 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5621,Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7052,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4232,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5228 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5821 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z3256 127),Z7203,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z775,Z4362,Z775,Z775⟩,⟨(R Z1499 u125 125),(R Z5340 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),Z6761,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3469,(R Z7401 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R Z7452 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4416,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1579 u63 63),Z5385,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z6798,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3735,(R Z7738 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z1017 84),(R Z4668 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1735 u38 38),Z5504,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2770 u125 125),Z6918,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3986 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z4843 u76 76) u100 100),Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5647,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4268 u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1372,(R Z5256 u100 100),Z1372,Z1372⟩,⟨(R Z2214 u44 44),Z5857,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,(R Z7249 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),Z4463,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1606,Z5405,Z1606,Z1606⟩,⟨Z2613,Z6831,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3783,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z4711,Z1072,Z1072⟩,⟨Z1789,Z5553,Z1789,Z1789⟩,⟨Z2831,Z6953,Z2831,Z2831⟩⟩,⟨⟨Z443,(R Z4030 u76 76),Z443,Z443⟩,⟨(R u84 Z1221 84),(R (R Z4887 u76 76) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2021 71),(R Z5695 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R Z7132 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4300,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u84 Z1422 84),(R Z5296 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6725,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨Z928,Z4603,Z928,Z928⟩,⟨Z1644,Z5438,Z1644,Z1644⟩,⟨Z2652,Z6858,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z3828,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z4786 u76 76),Z1108,Z1108⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u127 Z2860 127),(R Z6996 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z509,(R Z4208 u100 100),Z509,Z509⟩,⟨(R u121 Z1270 121),Z5206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2072 102),Z5802,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3201 126),Z7176,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4342 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1473 u61 61),Z5323,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6747,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3658,(R Z7644 u28 28),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4644,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u1 Z1674 1),Z5483,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,(R Z6891 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z3863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R Z4817 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1953 102),Z5626,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2913,Z7070,Z2913,Z2913⟩⟩,⟨⟨Z551,Z4239,Z551,Z551⟩,⟨Z1326,Z5232,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7208,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4374 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5346,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u46 Z2458 46),(R Z6769 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3488,Z7415,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7427,(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4396 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5354 u100 100),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u57 Z2509 57),Z6781,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3668,(R Z7689 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4654 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1695 65),(R Z5489 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6896,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z4822 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1962 102),(R Z5632 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u116 Z2921 116),Z7079,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4248,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1339 u122 122),(R Z5240 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5838 u112 112),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7222,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7469,(R u65 Z25 65)⟩,⟨Z859,Z4436,Z859,Z859⟩,⟨(R u127 Z1586 127),Z5392,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6807,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3756,(R Z7745 u28 28),(R u78 Z287 78)⟩,⟨Z1044,Z4683,Z1044,Z1044⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5515,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3994 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z4870 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5682 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4284,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1379,Z5282,Z1379,Z1379⟩,⟨(R u108 Z2221 108),Z5869,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7524 u28 28),(R u1 Z42 1)⟩,⟨Z899,(R Z4490 u100 100),Z899,Z899⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5412,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6839 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z4768 u76 76),Z1077,Z1077⟩,⟨(R Z1813 u100 100),Z5564,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2848,Z6964,Z2848,Z2848⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4044 u76 76),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u84 Z1226 84),(R Z4899 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,(R Z5705 u100 100),Z2036,Z2036⟩,⟨(R u121 Z3059 121),Z7145,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4307,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1431 84),Z5303,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z6733,Z2310,Z2310⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R Z7594 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z4624 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1652,(R Z5448 u100 100),Z1652,Z1652⟩,⟨Z2659,Z6868,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),Z3833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,(R Z4793 u76 76),Z1124,Z1124⟩,⟨(R u102 Z1898 102),(R Z5592 u100 100),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 Z2869 127),Z7041,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z519,Z4224,Z519,Z519⟩,⟨(R u121 Z1279 121),(R Z5215 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z5808,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3243 127),Z7191,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,Z5332,Z1485,Z1485⟩,⟨Z2412,Z6752,Z2412,Z2412⟩,⟨Z3434,(R Z7354 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7437,(R u1 Z12 1)⟩,⟨(R u1 Z821 1),Z4403,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1555,(R Z5358 u100 100),Z1555,Z1555⟩,⟨(R u57 Z2524 57),Z6787,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3691,Z7698,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4659 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z6903,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),(R Z3927 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z4831 u76 76) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5638,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2928,Z7090,Z2928,Z2928⟩⟩,⟨⟨(R Z621 u14 14),Z4259,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1358,(R Z5249 u100 100),Z1358,Z1358⟩,⟨Z2206,(R Z5843 u112 112),Z2206,Z2206⟩,⟨Z3317,Z7231,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,Z7493,(R u65 Z29 65)⟩,⟨Z873,Z4447,Z873,Z873⟩,⟨Z1591,(R Z5397 u112 112),Z1591,Z1591⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6812,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3762,(R Z7751 u28 28),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1054,Z4688,Z1054,Z1054⟩,⟨Z1765,(R (R Z5525 u100 100) u112 112),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6936 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4004 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z4877 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),(R (R Z5687 u100 100) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7122,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4288 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1388,Z5287,Z1388,Z1388⟩,⟨(R u108 Z2225 108),Z6717,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3610,Z7546,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z4502 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1637,Z5425,Z1637,Z1637⟩,⟨(R u116 Z2643 116),(R Z6843 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3821,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4777 u76 76) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1817,(R Z5569 u112 112),Z1817,Z1817⟩,⟨Z2852,Z6979,Z2852,Z2852⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4195,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1235,(R Z5196 u100 100),Z1235,Z1235⟩,⟨Z2049,Z5793,Z2049,Z2049⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7152,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4316,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1443 u76 76),Z5313,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2336,(R Z6738 u28 28),Z2336,Z2336⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,Z7607,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),Z4628,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1656,(R Z5474 u112 112),Z1656,Z1656⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6884,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3841,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,(R Z4797 u76 76),Z1128,Z1128⟩,⟨(R u102 Z1903 102),(R Z5618 u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7047,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4229,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1296,Z5220,Z1296,Z1296⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5818 u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 Z3247 127),Z7197,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z758,Z4356,Z758,Z758⟩,⟨(R Z1496 u125 125),Z5336,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2439 127),Z6757,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3445,(R Z7359 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,(R Z7447 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5382,Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3716,Z7713,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4665 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1715,Z5500,Z1715,Z1715⟩,⟨(R Z2766 u125 125),Z6910,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R Z4840 u76 76) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5643,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2946 57),Z7099,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4264,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1365 u28 28),(R Z5253 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5850 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,Z7241,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,Z7505,(R u65 Z33 65)⟩,⟨Z884,Z4459,Z884,Z884⟩,⟨(R u127 Z1597 127),(R Z5401 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2598 116),(R Z6819 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3778,Z7769,(R u7 Z304 7)⟩,⟨Z1064,Z4703,Z1064,Z1064⟩,⟨Z1779,(R Z5530 u100 100),Z1779,Z1779⟩,⟨Z2826,Z6947,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4023 u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,(R Z4881 u76 76),Z1217,Z1217⟩,⟨(R u71 Z2016 71),(R (R Z5691 u100 100) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z7129 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4296,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1392,(R Z5292 u112 112),Z1392,Z1392⟩,⟨Z2235,(R Z6721 u28 28),Z2235,Z2235⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨Z910,(R Z4594 u112 112),Z910,Z910⟩,⟨Z1641,Z5435,Z1641,Z1641⟩,⟨(R u116 Z2647 116),Z6849,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3825,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z4782 u76 76),Z1103,Z1103⟩,⟨Z1831,Z5574,Z1831,Z1831⟩,⟨(R u127 Z2856 127),(R Z6993 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z499,(R Z4205 u100 100),Z499,Z499⟩,⟨(R u57 Z1248 57),Z5203,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u38 38),(R Z5798 u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7162,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4334,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5320 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6742,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z7617,Z141⟩,⟨Z969,Z4640,Z969,Z969⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6888,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z4809 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5622,Z1914,Z1914⟩,⟨(R u116 Z2909 116),(R Z7058 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z545,Z4234,Z545,Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5229,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z3257 127),Z7204,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z777,Z4363,Z777,Z777⟩,⟨(R u126 Z1530 126),Z5343,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2444 127),Z6763,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3470,Z7403,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7461,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4422 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1580,Z5386,Z1580,Z1580⟩,⟨(R u121 Z2550 121),Z6799,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3742,(R Z7740 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1023,Z4675,Z1023,Z1023⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5509 u100 100),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2771 u125 125),Z6919,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3987 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,(R (R Z4845 u76 76) u100 100),Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7106,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4278,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1373,Z5277,Z1373,Z1373⟩,⟨(R u108 Z2216 108),Z5858,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7513,(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z4477 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,Z5406,Z1614,Z1614⟩,⟨Z2629,Z6832,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z4714,Z1073,Z1073⟩,⟨Z1790,Z5554,Z1790,Z1790⟩,⟨Z2832,Z6958,Z2832,Z2832⟩⟩,⟨⟨Z454,(R Z4034 u76 76),Z454,Z454⟩,⟨Z1222,(R Z4889 u76 76),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R Z5696 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7134 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4302,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1424,Z5298,Z1424,Z1424⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,⟨Z3375,Z7299,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7589 u28 28),(R u65 Z70 65)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨Z1646,Z5439,Z1646,Z1646⟩,⟨Z2655,Z6860,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z3829,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R (R Z4787 u76 76) u100 100),Z1110,Z1110⟩,⟨(R Z1893 u38 38),Z5582,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2862 127),(R Z6998 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z514,Z4219,Z514,Z514⟩,⟨(R u121 Z1271 121),Z5208,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5803,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u126 Z3203 126),Z7181,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4343 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1475,Z5324,Z1475,Z1475⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6748,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z163,Z3661,(R Z7647 u28 28),Z163⟩,⟨(R u84 Z1001 84),(R Z4649 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1675 1),Z5484,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,Z6892,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z3864,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z4818 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1954 102),Z5627,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2914,(R Z7072 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z557,Z4240,Z557,Z557⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5830,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7210,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z782 u14 14),Z4387,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1539 126),Z5347,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2463,Z6772,Z2463,Z2463⟩,⟨Z3489,Z7416,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7428,(R u1 Z6 1)⟩,⟨Z811,Z4398,Z811,Z811⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5355 u100 100),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2512 57),Z6782,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z194,Z3670,(R Z7690 u28 28),Z194⟩,⟨(R u84 Z1007 84),(R Z4655 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1698 65),(R Z5490 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2745 u61 61),Z6898,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3895 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z4823 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1963 102),(R Z5633 u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2922 116),Z7081,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z599,Z4254,Z599,Z599⟩,⟨(R Z1340 u122 122),Z5241,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2189,(R Z5839 u112 112),Z2189,Z2189⟩,⟨(R u126 Z3301 126),Z7227,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,Z7471,(R u65 Z26 65)⟩,⟨Z864,Z4440,Z864,Z864⟩,⟨(R u127 Z1588 127),Z5393,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3757,(R Z7747 u28 28),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1046,Z4684,Z1046,Z1046⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5517,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 Z2809 126),Z6926,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3996 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z4871 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5683 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7118 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4285 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u108 Z2222 108),Z6713,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3337,Z7257,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R Z7526 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z4492 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1633,Z5413,Z1633,Z1633⟩,⟨(R Z2637 u52 52),(R Z6840 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3806,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z4770 u76 76),Z1079,Z1079⟩,⟨(R Z1814 u100 100),(R Z5566 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2849 u63 63),(R Z6972 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u106 Z476 106),Z4190,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1227 84),Z5193,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2038,(R Z5789 u112 112),Z2038,Z2038⟩,⟨(R u121 Z3060 121),Z7146,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4308,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1433,Z5305,Z1433,Z1433⟩,⟨(R Z2321 u61 61),Z6734,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,Z7313,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z4625,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1653,(R Z5451 u100 100),Z1653,Z1653⟩,⟨Z2665,Z6869,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3835,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,(R Z4794 u76 76),Z1125,Z1125⟩,⟨(R u102 Z1899 102),(R Z5594 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2874,(R Z7043 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z531,(R Z4226 u112 112),Z531,Z531⟩,⟨(R u121 Z1280 121),Z5216,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5809,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3244 127),(R Z7192 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4351,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,(R Z5333 u112 112),Z1487,Z1487⟩,⟨(R Z2426 u63 63),Z6753,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3437,(R Z7355 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R Z7444 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1556,(R Z5359 u100 100),Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6788,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3692,Z7705,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4660 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u65 Z1704 65),Z5495,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z6904,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),(R Z3947 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z4832 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5639,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2939 57),Z7095,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4260,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1361,(R Z5250 u100 100),Z1361,Z1361⟩,⟨Z2207,(R Z5845 u112 112),Z2207,Z2207⟩,⟨Z3318,Z7232,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,Z7494,(R u65 Z30 65)⟩,⟨Z881,Z4448,Z881,Z881⟩,⟨(R u127 Z1592 127),(R Z5398 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u116 Z2589 116),Z6813,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3763,(R Z7753 u28 28),(R u102 Z292 102)⟩,⟨Z1056,Z4695,Z1056,Z1056⟩,⟨Z1768,(R Z5526 u100 100),Z1768,Z1768⟩,⟨(R u126 Z2816 126),Z6938,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4014 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R Z4878 u76 76),Z1212,Z1212⟩,⟨(R u71 Z2010 71),(R (R Z5688 u100 100) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7123,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4291,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1389,Z5288,Z1389,Z1389⟩,⟨Z2226,Z6718,Z2226,Z2226⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3611,Z7547,(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z4504 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1638,Z5427,Z1638,Z1638⟩,⟨(R u116 Z2644 116),(R Z6845 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3822,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4778 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1819,(R Z5570 u112 112),Z1819,Z1819⟩,⟨(R u127 Z2853 127),(R Z6982 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z493,Z4198,Z493,Z493⟩,⟨(R u57 Z1239 57),Z5200,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2050,Z5794,Z2050,Z2050⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7153,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4318,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,Z5314,Z1447,Z1447⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3390,Z7324,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,Z7611,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z4631,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1657,Z5476,Z1657,Z1657⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6885,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z4799 u76 76),Z1129,Z1129⟩,⟨(R u102 Z1905 102),Z5619,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7048,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4230,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5223 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5819 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 Z3254 127),Z7199,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z764,Z4358,Z764,Z764⟩,⟨(R Z1497 u125 125),Z5337,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2440,Z6758,Z2440,Z2440⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,(R Z7448 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4414,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1577 u63 63),(R Z5383 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2544 121),Z6795,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,Z7726,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4666 u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1728,Z5501,Z1728,Z1728⟩,⟨(R Z2767 u125 125),Z6912,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z4841 u76 76) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z5644,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4266 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1368,(R Z5254 u100 100),Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5854,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7243,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7506,(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z4461,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1598 127),Z5403,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2602 116),Z6822,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3780,Z7798,(R u7 Z305 7)⟩,⟨Z1067,Z4704,Z1067,Z1067⟩,⟨Z1787,Z5551,Z1787,Z1787⟩,⟨Z2828,(R Z6949 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z436,(R Z4026 u76 76),Z436,Z436⟩,⟨(R u84 Z1219 84),(R (R Z4883 u76 76) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),(R Z5693 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7130 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4298,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1393,(R Z5293 u112 112),Z1393,Z1393⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z7580,(R u65 Z67 65)⟩,⟨Z915,(R Z4595 u112 112),Z915,Z915⟩,⟨Z1642,(R Z5436 u112 112),Z1642,Z1642⟩,⟨(R u116 Z2649 116),Z6851,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3826,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z4784 u76 76),Z1105,Z1105⟩,⟨(R (R Z1839 u44 44) u52 52),Z5575,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2858,(R Z6994 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z500,(R Z4206 u100 100),Z500,Z500⟩,⟨(R u121 Z1265 121),Z5204,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,(R Z5799 u112 112),Z2055,Z2055⟩,⟨(R u108 Z3116 108),Z7164,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z733 71),Z4338,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5321,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6743,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z156,Z3654,Z7634,Z156⟩,⟨(R u84 Z997 84),Z4642,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1666 1),(R Z5481 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6889,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R Z4813 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5623,Z1923,Z1923⟩,⟨(R u116 Z2910 116),Z7061,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z547,Z4235,Z547,Z547⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z5824,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7205 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z778,Z4370,Z778,Z778⟩,⟨(R u126 Z1533 126),Z5344,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2446 127),Z6766,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3471,Z7404,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7463,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4423 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1582,Z5387,Z1582,Z1582⟩,⟨(R u121 Z2551 121),Z6800,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3749,(R Z7741 u28 28),(R Z270 u38 38)⟩,⟨Z1030,Z4678,Z1030,Z1030⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5512,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3988 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R (R Z4846 u76 76) u100 100),Z1191,Z1191⟩,⟨(R u7 Z1987 7),(R Z5674 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7107,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,Z4279,Z644,Z644⟩,⟨Z1375,(R Z5278 u112 112),Z1375,Z1375⟩,⟨(R u108 Z2217 108),Z5860,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3327,(R Z7251 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7514,(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z4478 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5408,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6833,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3789,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1074,Z4716,Z1074,Z1074⟩,⟨Z1791,(R Z5559 u112 112),Z1791,Z1791⟩,⟨Z2837,Z6959,Z2837,Z2837⟩⟩,⟨⟨(R Z461 u14 14),(R Z4035 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1223,(R Z4890 u76 76),Z1223,Z1223⟩,⟨(R u71 Z2023 71),(R Z5699 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7136 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4303,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u84 Z1425 84),Z5299,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2300 46),Z6730,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3376,Z7300,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7590 u28 28),(R u65 Z71 65)⟩,⟨Z935,Z4607,Z935,Z935⟩,⟨Z1649,Z5440,Z1649,Z1649⟩,⟨Z2656,Z6862,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3830,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z4790 u76 76),Z1112,Z1112⟩,⟨(R Z1894 u38 38),Z5584,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2865 127),Z7002,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z515,Z4220,Z515,Z515⟩,⟨(R u121 Z1274 121),Z5209,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z7183,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4344 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1476,Z5325,Z1476,Z1476⟩,⟨Z2401,Z6749,Z2401,Z2401⟩,⟨Z3427,Z7345,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3663,(R Z7649 u28 28),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4650 u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1689 65),Z5485,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6893,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R Z4819 u76 76) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1956 102),Z5628,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2916 116),Z7075,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4243,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1336 u122 122),(R Z5235 u100 100),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5832,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7217 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z783,Z4391,Z783,Z783⟩,⟨(R u126 Z1541 126),Z5348,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2469 46),Z6774,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3491,Z7418,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41292 ok41292)
