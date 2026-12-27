import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35830 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7453250294686092181516) (lf 90117)) (node (lf 1026915284114751620) (lf 102258474123288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878649892996) (lf 102260219002932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257831) (lf 1130494775330652172) (lf 15638257831) (lf 15638257831))) (node (node (lf 614411) (lf 3342703) (lf 972878684648833046) (lf 614411)) (node (lf 1433647) (lf 10469720092) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 1116992771199778870) (lf 5167947789) (lf 5167947789)) (node (lf 140203773485263) (lf 1103478676735262756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 13422911560) (lf 1044936280431722544) (lf 10134659219)) (node (lf 135802102669479) (lf 17046683700) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933397) (lf 109956934828104) (lf 5704933397) (lf 5704933397)) (node (lf 206716307046488) (lf 134705074077790) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1946329101) (lf 112159514902604) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866543) (lf 16643981402) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 1026943867054456918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 8559982879317617229832) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3522881) (lf 7453160227091591118868) (lf 1597579)) (node (lf 126456052433063) (lf 1144016568389681176) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333810761) (lf 126450682986548) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196222757368004680) (lf 1103473178103300116) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112710479093893) (lf 3449251) (lf 7969786158045244817434) (lf 112710479093893)) (node (lf 12819226795) (lf 1144000075715215388) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 864793388674187322) (lf 5436465227) (lf 5436465227)) (node (lf 202317522141232) (lf 1103478676869480486) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 46730922074117) (lf 837764092583575563) (lf 999906881764573252) (lf 46730922074117)) (node (lf 16644571321) (lf 125356808634426) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348761) (lf 112155958083660) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056429) (lf 1103500669115629636) (lf 2056429) (lf 2056429))) (node (node (lf 1302683) (lf 125353654517850) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 864785690750517292) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 1117018059967332442) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 936849886690279432) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 7969786154746709934100) (lf 9463472261)) (node (lf 129205167022243) (lf 5772050456) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502109321) (lf 1117021358502264884) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245347) (lf 1130531059751780372) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1302673) (lf 9328558104) (lf 7969786163542802956324) (lf 1302673)) (node (lf 97318457409680) (lf 85767947468828) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 1008908577555562554) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1130500274902138922) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 9328836660) (lf 7674755369545411149892) (lf 84023517438318590189256710)) (node (lf 9224218816401005428890) (lf 13422461000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136354476007624) (lf 9372062994310682837068) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358953151) (lf 1130525566756962392) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15101075601) (lf 774704900767711256) (lf 15101075601) (lf 15101075601)) (node (lf 6644392003) (lf 900814489246040108) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 1103463281693196296) (lf 15772475619) (lf 15772475619)) (node (lf 3277083) (lf 8191291192222633558024) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 8560226080294565445652) (lf 40133852274697)) (node (lf 97318390292621) (lf 125351037190168) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 900819986669961270) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1130534358420930582) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 85767946993675) (lf 1044936279760633894) (lf 5436219409)) (node (lf 169328347856916) (lf 128654404042796) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322191048) (lf 105559156768832) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800663) (lf 1130511270421233712) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 102260219002891) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672799) (lf 15033172052) (lf 69823216672799) (lf 69823216672799)) (node (lf 794709) (lf 1117015860944044116) (lf 794709) (lf 794709)) (node (lf 1157564758855778496) (lf 6124985639985762959368) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12013854883) (lf 737304) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1144008871808516140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 1130511267736879112) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326251) (lf 7969660049559096819724) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286727) (lf 3473723) (lf 936849886958714892) (lf 286727)) (node (lf 1368103) (lf 125351036878872) (lf 1368103) (lf 1368103)) (node (lf 13826064578) (lf 1008911876090232884) (lf 13826064578) (lf 13826064578)) (node (lf 16040911015) (lf 138001058463756) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 3457393) (lf 7453367393773962166294) (lf 1663115)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1035927976699183158) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 1130507971080994852) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403111059) (lf 1138774) (lf 7969876242132420296752) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 12214501430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 1053952271081701448) (lf 5704818709) (lf 5704818709)) (node (lf 141303956185273) (lf 138004682702958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 9328836692) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 128657893703776) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862863) (lf 1035953265466703958) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950750852) (lf 3227973) (lf 6493992585651732906004) (lf 873787397950750852)) (node (lf 58827831894059) (lf 1026926274868150296) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399365) (lf 6040502324) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 1130500273425743892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 8560172040397571784730) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 837755298235498524) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 918836584202731578) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 94563637493771) (lf 1044946176573243466) (lf 83418980732527781374738436)) (node (lf 1414164371814629402) (lf 109964048269376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 1035940071327039564) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 1130534361507938372) (lf 2105533) (lf 2105533))) (node (node (lf 10671579287) (lf 139646433181703) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 819749695819005996) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821465) (lf 1144042956669141082) (lf 17248821465) (lf 17248821465)) (node (lf 3326229) (lf 7231979435594699227144) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 936849887495585812) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 126450682986520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 837769592020877366) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 1130493676490096662) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433739) (lf 5637341195) (lf 1044936279626416164) (lf 1433739)) (node (lf 1466419) (lf 11543150636) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9371999934020294885434) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 1130514568553513002) (lf 1859795) (lf 1859795))) (node (node (lf 10604437650) (lf 837769590141796363) (lf 8191291225207982391364) (lf 10604437650)) (node (lf 12685107357) (lf 126457259802696) (lf 12685107357) (lf 12685107357)) (node (lf 136354476007624) (lf 126450683002964) (lf 136354476007624) (lf 136354476007624)) (node (lf 140203773386943) (lf 1103509466953613406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880251736208) (lf 85767544340504) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235326147) (lf 94563772039212) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1130488177992351752) (lf 15772442787) (lf 15772442787)) (node (lf 3227941) (lf 8560289124092278980616) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3457381) (lf 6272631657866327261206) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 1144037459110920216) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 8486421108292781178934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735147) (lf 1130500273828397082) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940557) (lf 1144000075715018763) (lf 7969930279830390702118) (lf 14026940557)) (node (lf 30239992635415) (lf 12482723892) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 1026926274868363328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 1103500667773452336) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897477251082) (lf 1026922976333217803) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 16643981396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 696349) (lf 1144039658134208596) (lf 696349) (lf 696349)) (node (lf 3219847) (lf 7010429355525432049672) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 15704342552) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 1053936877918961708) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041038983332) (lf 1103500665089097736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457325) (lf 6051207673089068548108) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3244351) (lf 8560199054298754662412) (lf 548899)) (node (lf 10847144907794593103878) (lf 100061329932312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15436726466) (lf 109957203165236) (lf 15436726466) (lf 15436726466)) (node (lf 7047274597) (lf 1130517865075179532) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 7969930271034297679894) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 7527046286976412385308) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712428351662) (lf 1130517866685792292) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161240211) (lf 15436177510) (lf 8781623053369664536624) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 125356540198966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1008916274136924232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 1130522266477199422) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 846763051944411276) (lf 125351037141003) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9371810785588483047582) (lf 136354743648356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 139653010940062) (lf 1144050653250650198) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293453) (lf 7969759126551875895304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8560027921910960783380) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 109957203165208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335817) (lf 125351037190196) (lf 14564335817) (lf 14564335817)) (node (lf 136355080093896) (lf 1103489670777962516) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 3383707) (lf 828753601907441700) (lf 253969)) (node (lf 35737416605713) (lf 918820091930968092) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966989007) (lf 102260621869114) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 1130517866820010022) (lf 2023669) (lf 2023669))) (node (node (lf 10470203538) (lf 1053936880133685292) (lf 1071971072872398928) (lf 10470203538)) (node (lf 103916399648923) (lf 12885639232) (lf 103916399648923) (lf 103916399648923)) (node (lf 48933972287513) (lf 112156226535500) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058959936815292) (lf 1130525565817438282) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14966579351) (lf 1053965465221333003) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 7527109346167288709164) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 9371981940512506298464) (lf 6913040483) (lf 6913040483)) (node (lf 3277079) (lf 7969876220142187741192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 1071957876316946452) (lf 13221666949)) (node (lf 26941055131661) (lf 6040502296) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 9371783759039157452854) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 134702523662358) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695919) (lf 10470121500) (lf 7969759143044550311974) (lf 1695919)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 918839882737614912) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1130525563669954602) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 100064886947894) (lf 8560262135479863541828) (lf 13745439023113)) (node (lf 864795044787617948) (lf 13690945612) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6107586587) (lf 123151745499220) (lf 6107586587) (lf 6107586587)) (node (lf 9445881521099197104318) (lf 5460866824533992112136) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2617548835) (lf 1144000075715018776) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1035922479140995116) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 1130496974085505032) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109960827576452) (lf 3359083) (lf 7969741119849947774998) (lf 109960827576452)) (node (lf 130304007577765) (lf 94568469331996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1008906378532257846) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 1130514567479771162) (lf 8523735087) (lf 8523735087))) (node (node (lf 1450129) (lf 425995) (lf 1044936280029069354) (lf 1450129)) (node (lf 11437512784544503578646) (lf 688180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151171) (lf 9371954901322555981888) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 1103512762401538096) (lf 17114783975) (lf 17114783975))) (node (node (lf 102814874558611) (lf 1026926274868150283) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 15301640278) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 1144042956669141076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 6493929528659879837704) (lf 3318163) (lf 3318163))) (node (node (lf 55528357404677) (lf 864785690750451736) (lf 55528357404677) (lf 55528357404677)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 1130531058946473992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 7453160222693544607756) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 6051207677487115059220) (lf 1335429)) (node (lf 127005875364007) (lf 1116992771199516696) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 5772050484) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 1103512759985618956) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293082253) (lf 3252619) (lf 7969732114849716273178) (lf 95118293082253)) (node (lf 11879702695) (lf 864776894657495068) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697804) (lf 9150639002936354357302) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449747505) (lf 1103512761596231716) (lf 7449747505) (lf 7449747505))) (node (node (lf 46730922074131) (lf 16644137080) (lf 972881985465417790) (lf 46730922074131)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603593) (lf 1008916274136957000) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089211) (lf 1103512763341062206) (lf 2089211) (lf 2089211))) (node (node (lf 6375596059) (lf 128649974693899) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 139653412798566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 1117015860944044122) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 7969786148149640167432) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 6494019607249497178132) (lf 4630618117)) (node (lf 129204227498147) (lf 112156226453528) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564270217) (lf 139646433181748) (lf 14564270217) (lf 14564270217)) (node (lf 1630363545429098570) (lf 1103500665894404116) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 3539327) (lf 828759099465662500) (lf 647199)) (node (lf 106114751783085) (lf 1026906483659014172) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1144016568389894202) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130531060959739942) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 102258474123275) (lf 1044957171689521246) (lf 1237015)) (node (lf 102816351084699) (lf 128655746220096) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 1117004865827717196) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563640414) (lf 1130525566220091472) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15101075615) (lf 1144039658134208523) (lf 15101075615) (lf 15101075615)) (node (lf 1597507) (lf 9371783753541599313964) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 9150639029324633423974) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 7674755336560062316552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3277151) (lf 7969876226739257507860) (lf 188423)) (node (lf 1351106279510458380) (lf 128649974693912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 8265006136212335362102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 1130517865746268182) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473613) (lf 837755296490422283) (lf 909828290939273254) (lf 3288473613)) (node (lf 12550824099) (lf 11543461932) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1035933474257272896) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 134702523875376) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853262868) (lf 1026920777309929483) (lf 8781623067663315697738) (lf 1261056275853262868)) (node (lf 35738356211743) (lf 128656551526476) (lf 35738356211743) (lf 35738356211743)) (node (lf 794715) (lf 136347495645268) (lf 794715) (lf 794715)) (node (lf 17249067201) (lf 7231754255613330292744) (lf 17249067201) (lf 17249067201))) (node (node (lf 11476967587) (lf 12885426200) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 94564040491052) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 138001058430984) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3539307) (lf 7969786155846221561878) (lf 1138699)) (node (lf 8707655931444491223180) (lf 105563585773596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996997) (lf 1116992771199762486) (lf 5167996997) (lf 5167996997)) (node (lf 110621361574202983892762670) (lf 1103509462390210586) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1543675923) (lf 12482723851) (lf 7969903260431649685546) (lf 1543675923)) (node (lf 101717107957911) (lf 15301640244) (lf 101717107957911) (lf 101717107957911)) (node (lf 102157552558725185994768402) (lf 9372062987713613070400) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 138002266783818) (lf 2039929) (lf 2039929))) (node (node (lf 837755303000948874) (lf 112155823800331) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 140200686117023) (lf 15033172058) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 126450683035734) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 1008900880973791256) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 100061329932340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 1130484879725854732) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 8560027917512914272268) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 7969759128750899150860) (lf 155653)) (node (lf 125355399856260) (lf 5637570584) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794371) (lf 1008908577555300404) (lf 15503794371) (lf 15503794371)) (node (lf 16040911075) (lf 1130496974353940492) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155211) (lf 3375473) (lf 999900282413105174) (lf 1155211)) (node (lf 3288719403) (lf 125354795368476) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 1144014369366655030) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 1130500274499485732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 688139) (lf 1071957878195994672) (lf 10403094675)) (node (lf 135802102669463) (lf 102266795671606) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385285) (lf 109957203263560) (lf 5973385285) (lf 5973385285)) (node (lf 136905775456473) (lf 138003608961118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361557) (lf 1026932871938015243) (lf 10537361557) (lf 10537361557)) (node (lf 140200551866527) (lf 17046683738) (lf 140200551866527) (lf 140200551866527)) (node (lf 105784551419033653416149022) (lf 1035951066443415638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 6272631650169745866760) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7674521155976508391444) (lf 1335443)) (node (lf 1035927981531652258) (lf 105558753935384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 128649974677556) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 1130494775867523092) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552835717) (lf 3473785) (lf 936849887898239002) (lf 112711552835717)) (node (lf 16040452267) (lf 7084369465202851627036) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 864793389076840506) (lf 6376005711) (lf 6376005711)) (node (lf 202317119488048) (lf 1130500274633703462) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 46732801155093) (lf 837764098019508268) (lf 1044942878038360132) (lf 46732801155093)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 112156226519116) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056381) (lf 1130525565414785092) (lf 2056381) (lf 2056381))) (node (node (lf 1302679) (lf 128649974726667) (lf 1302679) (lf 1302679)) (node (lf 12953575609) (lf 94563637559340) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 1144039658134208602) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 972878683709308936) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 8560081965106489327636) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 6040485912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595131529) (lf 7084387493895012302902) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900137643) (lf 1103512760522489876) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433745) (lf 102258473893899) (lf 8560081973902582349860) (lf 1433745)) (node (lf 864788446912544912) (lf 1144000075715493916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523156041) (lf 1026922976333479994) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 138001058709546) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 6040223755) (lf 7969903274725300846660) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 13422477384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034163400) (lf 6040502356) (lf 15034163400) (lf 15034163400)) (node (lf 141304358887615) (lf 1103509466550960216) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105563720745104) (lf 819740897712504856) (lf 105563720745104) (lf 105563720745104)) (node (lf 1614019) (lf 900814489514475564) (lf 1614019) (lf 1614019)) (node (lf 15504007363) (lf 1130484879457419272) (lf 15504007363) (lf 15504007363)) (node (lf 3293467) (lf 8560226073697495678984) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 8781587009179482718228) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 136347495645208) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206509478091) (lf 900819987072614454) (lf 129206509478091) (lf 129206509478091)) (node (lf 1067481769849749676) (lf 1130493676758532122) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 85771235835932) (lf 1071957877524906022) (lf 9731940489)) (node (lf 1387137825643986964) (lf 136350985551916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 1008911876090413120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 1130514568956166192) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 102263910203450) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 15301640276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794701) (lf 1144037459110920276) (lf 794701) (lf 794701)) (node (lf 3162371) (lf 6272559592575707807752) (lf 3162371) (lf 3162371))) (node (node (lf 15235080355) (lf 15033171992) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1008900880974168108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 1130514566271811592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 8191020978444014092300) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 972878683977744396) (lf 286731)) (node (lf 56628540137507) (lf 136347495333912) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457663258818) (lf 1026926274868150324) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577781927) (lf 1130507969470382092) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3482023) (lf 7674728322658879438870) (lf 1155085)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1053942375477100598) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 1103489671851704356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 1138778) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 12214517814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544182333624451366932) (lf 1117002666804412488) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303956054201) (lf 1130511271360757822) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312397) (lf 6040485899) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588751548590) (lf 139653010145376) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862815) (lf 1117018059967332438) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 7969741112153366380552) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3260741) (lf 828752501322055700) (lf 1089541)) (node (lf 58827831861283) (lf 1116998268757737496) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564270277) (lf 123151745466420) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129425608) (lf 134702523645972) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 8560226083593100328986) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 837755298638151708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 918836584605384762) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 94564040146955) (lf 972891881070067792) (lf 83418980840614172431630340)) (node (lf 1414162721943142426) (lf 112163071557696) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 1053954470104957004) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 1130517869235929162) (lf 2007277) (lf 2007277))) (node (node (lf 12819095707) (lf 139646433181707) (lf 12819095707) (lf 12819095707)) (node (lf 12953559225) (lf 819749696221659180) (lf 12953559225) (lf 12953559225)) (node (lf 17248821457) (lf 1144050653250650202) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 7969849198544423469064) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 972878684514615316) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 128649974677528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906121) (lf 837769592289312822) (lf 128107668906121) (lf 128107668906121)) (node (lf 129207851638955) (lf 1130494776001740822) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695883) (lf 9328820248) (lf 7969930278730879074340) (lf 1695883)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 9372062984415078187066) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 1130517867088445482) (lf 1859763) (lf 1859763))) (node (node (lf 12215050386) (lf 837769595577647158) (lf 8560226106682844512324) (lf 12215050386)) (node (lf 12953559213) (lf 136352864600136) (lf 12953559213) (lf 12953559213)) (node (lf 6376087627) (lf 128649974693972) (lf 6376087627) (lf 6376087627)) (node (lf 9445881521099734106334) (lf 1130534363252768862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123158188507280) (lf 1026906483658555416) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663171) (lf 94564040474668) (lf 1663171) (lf 1663171)) (node (lf 8634112179769926238370) (lf 1103472077786349576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3539301) (lf 6493992586751244533782) (lf 9740205143287027277830)) (node (lf 130303739125901) (lf 1035953265466703896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053955576194228362) (lf 9371864823832450269238) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449960527) (lf 138001058578458) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187977) (lf 11543085063) (lf 8560226090190170095654) (lf 1187977)) (node (lf 34638307581975) (lf 12885426228) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1053947873035239488) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 1130522265537675312) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897410068490) (lf 1053944574500093963) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 17046683732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 630813) (lf 1053968763756265556) (lf 630813) (lf 630813)) (node (lf 3252619) (lf 7674512142180183867400) (lf 3252619) (lf 3252619))) (node (node (lf 55528357404707) (lf 16643981336) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571876035) (lf 1116987273641672748) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130522262853320712) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 6272568601973985820684) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 8781559983183671934988) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 100061598367768) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 112155823800372) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1103500665357533196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 8560262110191096102934) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 774704903452196892) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 8486529194683838267446) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372022478413690945710) (lf 1103500666968145956) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 15704342539) (lf 8781695110963702595632) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 1053952271081717832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445854497302812229816) (lf 1130525565012131902) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 128649974677515) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465621381278) (lf 1026943867054456922) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326221) (lf 828759097586614280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 828753600833699860) (lf 4630585349)) (node (lf 102816082665643) (lf 1053952271081603096) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638077641) (lf 126450683035700) (lf 15638077641) (lf 15638077641)) (node (lf 136355080077512) (lf 1130514567077117972) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647185) (lf 3408255) (lf 7674593222366639472676) (lf 647185)) (node (lf 4362477613) (lf 85767679016988) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 1008908577555513402) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1103500667102363686) (lf 2056437) (lf 2056437))) (node (node (lf 10000416900) (lf 1144008871808172043) (lf 999917876880851032) (lf 10000416900)) (node (lf 105015911276715) (lf 123158187999296) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 1008918473160212556) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 1103509465611436106) (lf 2089087) (lf 2089087))) (node (node (lf 14966841503) (lf 1053965467436007520) (lf 14966841503) (lf 14966841503)) (node (lf 17248559289) (lf 837764094328520748) (lf 17248559289) (lf 17248559289)) (node (lf 7181475939) (lf 9372063005305799114848) (lf 7181475939) (lf 7181475939)) (node (lf 3293463) (lf 8191237149027105013768) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 7969849205141493235732) (lf 13221798021)) (node (lf 24741897609229) (lf 123151745466392) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 7527136373262611120182) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 138001058545686) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 927837191354318986) (lf 774704900767711243) (lf 828759099599880230) (lf 927837191354318986)) (node (lf 12550856883) (lf 112161729380396) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 918839883140268096) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 1103509463463952426) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 100061329932299) (lf 8781623064364780814404) (lf 48929945346069)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 6107521051) (lf 125351037190228) (lf 6107521051) (lf 6107521051)) (node (lf 9408965512754617893054) (lf 6051162634893771505672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2885984291) (lf 11543085080) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1053936877918912556) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 1103478674856214536) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13422895236) (lf 3391851) (lf 6494019608349008805910) (lf 13422895236)) (node (lf 103915460010125) (lf 10469408796) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 1026920777310175286) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 1130517866014703642) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1712273) (lf 1138740) (lf 8781505956480817807402) (lf 1712273)) (node (lf 11437512780695877238806) (lf 704564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151123) (lf 9371981922920320254016) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 1130534360165761072) (lf 17114783927) (lf 17114783927))) (node (node (lf 6862900449933387776138) (lf 918844280247222283) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117051) (lf 15435874390) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 1144050653250650196) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326211) (lf 828744803935240200) (lf 3326211) (lf 3326211))) (node (node (lf 55528894275589) (lf 900814488306286616) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 9150620983040286703660) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257891) (lf 1103512759717183496) (lf 15638257891) (lf 15638257891)) (node (lf 3309873) (lf 7674521151578461880332) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 6272568606372032331796) (lf 1597573)) (node (lf 100067236438178) (lf 102260219002904) (lf 100067236438178) (lf 100067236438178)) (node (lf 57730333745221) (lf 6040485940) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 1130534357749841932) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479126669) (lf 3375481) (lf 828753601236353050) (lf 112710479126669)) (node (lf 12819243183) (lf 85767678754844) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 9371999931821271629878) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7047094321) (lf 1130534359360454692) (lf 7047094321) (lf 7047094321))) (node (node (lf 29139004465171) (lf 17046683659) (lf 999903583229689918) (lf 29139004465171)) (node (lf 136352328261814) (lf 112162668904506) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 1053952271081750600) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 1130534361105285182) (lf 2056427) (lf 2056427))) (node (node (lf 4228112407) (lf 139646433148939) (lf 4228112407) (lf 4228112407)) (node (lf 21475369022) (lf 136355146301546) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018385) (lf 1144037459110920282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 8560081958509419560968) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 7969759133148945661972) (lf 2483200005)) (node (lf 129205167038635) (lf 1008918473160097816) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638012041) (lf 1144037459110920244) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098538) (lf 1103503964429336596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 85763786211339) (lf 7010555471708161441828) (lf 647215)) (node (lf 106114751766673) (lf 1053928081825890332) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827023) (lf 102260621885498) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 1103512761730449446) (lf 2056439) (lf 2056439))) (node (node (lf 30238650343447) (lf 5637570567) (lf 1071984267011932264) (lf 30238650343447)) (node (lf 9224227824150620029098) (lf 136352327729216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 1144026463994593356) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1720444884563640382) (lf 1103509466014089296) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12953297041) (lf 1117021359777448042) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 864785692092792876) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 9372063008604333998182) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 7969903241739952013320) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3318163) (lf 7674755343157132083220) (lf 319495)) (node (lf 1351104630041640972) (lf 136347495612440) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 8633941017687197483062) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 1103500666028621846) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 918820090991050763) (lf 936849888703545382) (lf 5435957261)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1053947873035190336) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 138001058758704) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056275853262856) (lf 1053942377691824182) (lf 8560262142076933308496) (lf 1261056275853262856)) (node (lf 69823350956087) (lf 136353133035596) (lf 69823350956087) (lf 69823350956087)) (node (lf 745557) (lf 139646433181780) (lf 745557) (lf 745557)) (node (lf 17249018081) (lf 7453115184498247565320) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 13690830872) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1008900880974135340) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 1103486371437723656) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3162479) (lf 8560081966206000955414) (lf 106507)) (node (lf 8707709976289488486540) (lf 112160655638556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1144014369366638646) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 1130534358689366042) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 12483387450) (lf 882806693846089776) (lf 1812111379)) (node (lf 105015777091751) (lf 15435874356) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161559698) (lf 918844280784126024) (lf 14161559698) (lf 14161559698)) (node (lf 1693419988264484952) (lf 134704134553680) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 837756402512576650) (lf 112159514853452) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309487) (lf 15301640282) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 128649974726742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 7231817306008113594376) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 1053936877918584856) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 100061598367796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1130485979237498892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 828753600296828940) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 7453277316283856453644) (lf 286725)) (node (lf 1026915284114751620) (lf 5771788312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843529) (lf 105558753935412) (lf 15503843529) (lf 15503843529)) (node (lf 15504007335) (lf 1103478675124649996) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 3408241) (lf 1044936278686892054) (lf 1269899)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 1008906378532306998) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 134702523777060) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 1138772) (lf 8191210149419573297200) (lf 12013707411)) (node (lf 105015642841255) (lf 105565330604086) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385237) (lf 1008916274136907848) (lf 5973385237) (lf 5973385237)) (node (lf 136905775456441) (lf 134705745166440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361549) (lf 1053954470104891403) (lf 10537361549) (lf 10537361549)) (node (lf 140200551833775) (lf 125359358771296) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 1117015860944044118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 6493992579054663139336) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8781325800401094754324) (lf 1597587)) (node (lf 1400875) (lf 105558888153112) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 136347495596084) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 1130496974890811412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552966797) (lf 3506553) (lf 1044936278955327514) (lf 112711552966797)) (node (lf 12819226791) (lf 7527091322972686172188) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 8633941019886220738618) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 134702523793446) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 864785695783780396) (lf 1071964475802632260) (lf 46732801187861)) (node (lf 34638576050203) (lf 128655343566906) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 1008918473160163404) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105589) (lf 1103509465208782916) (lf 2105589) (lf 2105589))) (node (node (lf 1564831) (lf 128652189450330) (lf 1564831) (lf 1564831)) (node (lf 12953575601) (lf 94564040212524) (lf 12953575601) (lf 12953575601)) (node (lf 17248821471) (lf 1144040757645852762) (lf 17248821471) (lf 17248821471)) (node (lf 3227925) (lf 999900281473581064) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 855785094202769428) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 123151745450008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668971721) (lf 7527109351664846848054) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411962059) (lf 1130534358286712852) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 105557411430411) (lf 882806693040783396) (lf 1695889)) (node (lf 105564995960976) (lf 1008892084881145884) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465225) (lf 1053944574500356154) (lf 5436465225) (lf 5436465225)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 100615985488019) (lf 125351036878859) (lf 8560199085085080240196) (lf 100615985488019)) (node (lf 12953559227) (lf 13422510152) (lf 12953559227) (lf 12953559227)) (node (lf 16644833497) (lf 123151745466452) (lf 16644833497) (lf 16644833497)) (node (lf 141304358756543) (lf 1103512765085892696) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123155906789520) (lf 837755296490422296) (lf 123155906789520) (lf 123155906789520)) (node (lf 13624713411) (lf 918828887621337132) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1103464381204840456) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 8560262102494514708488) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 8560262109091584475156) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 139646433181720) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206375243971) (lf 918834385179476022) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 1130494776270176282) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 1026906483658555403) (lf 7674728331454972461094) (lf 1187981)) (node (lf 169328347742228) (lf 139649520484396) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 1116998268757917760) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 1103496269726875696) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 102260621656075) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856891438) (lf 15435874388) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 794653) (lf 1035953265466703956) (lf 794653) (lf 794653)) (node (lf 3187075) (lf 6493920521460625080328) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 15301640216) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1026915279752085548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1103496267042521096) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391789) (lf 8559955859918876213260) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3162431) (lf 1044936278015803404) (lf 286739)) (node (lf 56628540203047) (lf 139646432870424) (lf 56628540203047) (lf 56628540203047)) (node (lf 15436677314) (lf 109956800512052) (lf 15436677314) (lf 15436677314)) (node (lf 9076870068535266394278) (lf 1130514566540247052) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 3539313) (lf 7674755344256643710998) (lf 42334217805837)) (node (lf 4228243499) (lf 774704901304713244) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 1116992771199811638) (lf 130306155323589) (lf 130306155323589)) (node (lf 1076488969238724782) (lf 1130514568150859812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161207443) (lf 15301959780) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 12214550582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 1144024264971288648) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 1130514569895690302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12684861589) (lf 9328869460) (lf 12684861589) (lf 12684861589)) (node (lf 9371810785588751548574) (lf 126459138850916) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 139653010940110) (lf 1144039658134208598) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244301) (lf 6494019600652427411464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293509) (lf 7674584206371291693076) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 109956800512024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 139646433148980) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093924) (lf 138001058529300) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 8781623041275036631066) (lf 7527046286980976582794)) (node (lf 1450033) (lf 864776895999770652) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8633995063081749282874) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 1026915279751708683) (lf 999913478834339920) (lf 85771907383428)) (node (lf 11584834533905444192282) (lf 12885590080) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287332377) (lf 1117004865827668044) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007229) (lf 1103500669518282826) (lf 2007229) (lf 2007229))) (node (node (lf 14966579355) (lf 139647305891930) (lf 14966579355) (lf 14966579355)) (node (lf 12953559217) (lf 8264961094718503436332) (lf 12953559217) (lf 12953559217)) (node (lf 1153045214564909264) (lf 9150612004428334268512) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 999900282278887444) (lf 13221601413)) (node (lf 1417261) (lf 136347495596056) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8633913996089433210934) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234498250) (lf 1130496975025029142) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433759) (lf 125351036649483) (lf 8560289139485441769508) (lf 1433759)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 900825484228100160) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 1103500667370799146) (lf 1728691) (lf 1728691))) (node (node (lf 12215107735) (lf 918834388870463542) (lf 8781587035567761784900) (lf 12215107735)) (node (lf 12953559197) (lf 13690896460) (lf 12953559197) (lf 12953559197)) (node (lf 6376087579) (lf 136347495612500) (lf 6376087579) (lf 6376087579)) (node (lf 9445881521099734106302) (lf 1103512766159634536) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123158188490896) (lf 1035913683047514136) (lf 123158188490896) (lf 123158188490896)) (node (lf 1728707) (lf 1008900880974118956) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1130493675550572552) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9664798852) (lf 3457383) (lf 7674584207470803320854) (lf 9664798852)) (node (lf 103915728511141) (lf 1117018059967332376) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 100061330178102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 1130507970409906202) (lf 7449960495) (lf 7449960495))) (node (node (lf 11879456905) (lf 11543085067) (lf 8781587019075087368230) (lf 11879456905)) (node (lf 65424633159703) (lf 13422362676) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 1116998268757950528) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1053944576715079738) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 737366) (lf 106115691405495) (lf 106115691405495)) (node (lf 12839366270349736509468) (lf 1117019159478976596) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3260675) (lf 7969660047360073564168) (lf 3260675) (lf 3260675))) (node (node (lf 55528894275619) (lf 17046683672) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1144008871808548908) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130525561388253192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178801) (lf 6493929530858903093260) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 8781623033578455236620) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1008906378532012056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 112156226453556) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032807) (lf 1130525561656688652) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136398098442) (lf 3473779) (lf 8781623039076013375510) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 819740897712701468) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027697860) (lf 9371972910223507357750) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449944145) (lf 1130525563267301412) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 15704612970) (lf 882809992917844030) (lf 1220629)) (node (lf 136902151184567) (lf 128655075131446) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 1117002666804428872) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 1103509464806129726) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595991) (lf 136347495596043) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 128658296356966) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 1035951066443415642) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 7674593213570546450452) (lf 1409392645)) (node (lf 129204361732267) (lf 1117002666804314136) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399305) (lf 128649974726708) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 1103496267847827476) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 3441023) (lf 6494019616045590200356) (lf 253963)) (node (lf 4362477585) (lf 85767947452444) (lf 4362477585) (lf 4362477585)) (node (lf 1695947) (lf 1053944574500307002) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 1130525563401519142) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 1144008872681259052) (lf 1044953873154637912) (lf 85771907383428)) (node (lf 105015911276699) (lf 125357211287616) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1026932871938129996) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975096895) (lf 1130531063375659082) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12953313437) (lf 1144037459110920203) (lf 12953313437) (lf 12953313437)) (node (lf 17248559281) (lf 837764094731173932) (lf 17248559281) (lf 17248559281)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7453367392674450538516) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 125351037157400) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 864791189650931766) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444022773874507946) (lf 1130507970141470742) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187857) (lf 85771235524636) (lf 855785095410728998) (lf 1187857)) (node (lf 12282388643) (lf 11543412780) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 105558888316992) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1130531061228175402) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 100061598367755) (lf 8560289157077627813956) (lf 48929945346057)) (node (lf 35738356244535) (lf 125358016593996) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 126450683035732) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 6272523563778688778248) (lf 17249067257) (lf 17249067257))) (node (node (lf 2886000675) (lf 426008) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1116987273641623596) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 1130500272620437512) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13422952585) (lf 3441003) (lf 7969759134248457289750) (lf 13422952585)) (node (lf 6936768500368374268044) (lf 100066027552796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448843) (lf 1035927976699134006) (lf 5436448843) (lf 5436448843)) (node (lf 61030076833839) (lf 1130522264061280282) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202705) (lf 12214255627) (lf 7674728333653995716650) (lf 14027202705)) (node (lf 105015777091763) (lf 737332) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586627) (lf 9150639008433912496192) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 138001461477438) (lf 16577781943) (lf 16577781943))) (node (node (lf 711654513434574986) (lf 109956800512011) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117047) (lf 16643981398) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 123151745499222) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 7010438362724686807048) (lf 3449251) (lf 3449251))) (node (node (lf 10773132750418740527108) (lf 94563637493784) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 9150638997438796218412) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 1130534357481406472) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 828744804740546580) (lf 1204363)) (node (lf 126455515504802) (lf 102260353220632) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 123151745450036) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 1103464382010146836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552868493) (lf 3408249) (lf 7969741122048971030554) (lf 112711552868493)) (node (lf 16040468655) (lf 1026906483658752028) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027648652) (lf 9372062982216054931510) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 202317522337872) (lf 1103475378334548006) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004497941) (lf 17046790270) (lf 1044939579503476798) (lf 29139004497941)) (node (lf 16644513974) (lf 12482936890) (lf 16644513974) (lf 16644513974)) (node (lf 48934106603545) (lf 1144024264971337800) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056379) (lf 1130514570298343492) (lf 2056379) (lf 2056379))) (node (node (lf 6375596055) (lf 123154631229530) (lf 6375596055) (lf 6375596055)) (node (lf 21475369008) (lf 139653681234026) (lf 21475369008) (lf 21475369008)) (node (lf 6510288977) (lf 1035953265466703962) (lf 6510288977) (lf 6510288977)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 828759098391920660) (lf 4630683653)) (node (lf 102816082649251) (lf 1117004865827602456) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455598217) (lf 1144039658134208564) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 1130525562193559572) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 7231916400593078714404) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1116978477548601372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1958095) (lf 1008908577555529786) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 1130534359494672422) (lf 2023651) (lf 2023651))) (node (node (lf 47832447000599) (lf 5637570571) (lf 7969876249829001691198) (lf 47832447000599)) (node (lf 9224227824150620029082) (lf 139650862661696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297449857048) (lf 9150611993433217990732) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1720444884563509310) (lf 1103512764549021776) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15100780689) (lf 1144042956669141003) (lf 15100780689) (lf 15100780689)) (node (lf 5570601027) (lf 864785692495446060) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 9372063010803357253738) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 8560199052099731406856) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3342687) (lf 7969903248337021779988) (lf 1122313)) (node (lf 1351106279510409228) (lf 139646433148952) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385855918090) (lf 9150449851752004452406) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 85767544340491) (lf 972878685722574886) (lf 3288473609)) (node (lf 837769598262853778) (lf 125355869110316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 1116998268757901376) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 1130507971886301232) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275853246472) (lf 918836583665713163) (lf 8781623070961850581072) (lf 1261056275853246472)) (node (lf 34638576148527) (lf 704596) (lf 34638576148527) (lf 34638576148527)) (node (lf 745549) (lf 1026943867054456916) (lf 745549) (lf 745549)) (node (lf 17249018049) (lf 7674476113383164837896) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 688152) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1026915279752052780) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130507969201946632) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3285391) (lf 855785094336987158) (lf 221195)) (node (lf 8707709974640019669132) (lf 10469670940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448837) (lf 100061598629942) (lf 5436448837) (lf 5436448837)) (node (lf 131407411994831) (lf 1130494776941264932) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570207763) (lf 12885426187) (lf 936849889374634032) (lf 5570207763)) (node (lf 105015777091735) (lf 15704342580) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 918844281186779208) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161192) (lf 138002669437008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 112156226453511) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 15435874394) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 136347495645270) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 7674539163777948139528) (lf 3178761) (lf 3178761))) (node (node (lf 94569074278532) (lf 1116987273641295896) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026930679425286276) (lf 1008906378532012084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1130488178260787212) (lf 16577798375) (lf 16577798375)) (node (lf 3522869) (lf 7674593209172499939340) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7969786150348663422988) (lf 548869)) (node (lf 125355869642884) (lf 123151745187864) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503843523) (lf 105559156588596) (lf 15503843523) (lf 15503843523)) (node (lf 16577847527) (lf 1130500272888872972) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 3441009) (lf 7969849206241004863510) (lf 1400971)) (node (lf 4228259887) (lf 128653330300956) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1026920777310224438) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 138001058660388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 704523) (lf 7674728336952530599984) (lf 14161191059)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 1035937872303784008) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 138004280049768) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684861595) (lf 1144026463994478603) (lf 12684861595) (lf 12684861595)) (node (lf 140200551833759) (lf 126458870415456) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658223678075989245982) (lf 1144037459110920278) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326217) (lf 828753600028393480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3195205) (lf 6272631656766815633428) (lf 1597603)) (node (lf 58827831877675) (lf 1008911876090232856) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745161) (lf 139646433132596) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 1103478675661520916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 7674728324857902694426) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 819740899725983772) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 9150449853951027707962) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 138001058676774) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 918828887084204043) (lf 936859785516154954) (lf 46732801122309)) (node (lf 1414164371814629418) (lf 139650460008506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882073) (lf 1026932871938080844) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105581) (lf 1103512763743715396) (lf 2105581) (lf 2105581))) (node (node (lf 1826975) (lf 136347495645195) (lf 1826975) (lf 1826975)) (node (lf 17248559295) (lf 1008900880973856812) (lf 17248559295) (lf 17248559295)) (node (lf 15101272273) (lf 1117021358502264922) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 1044936277747367944) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 882806691967041556) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 125351037141016) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311039013001) (lf 837769591886659638) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411962027) (lf 1130488178931875862) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 112155286503435) (lf 972878685588357156) (lf 1302667)) (node (lf 105564995944592) (lf 1026906483659063324) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395977) (lf 1144016568389943354) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371))) (node (node (lf 100066162565266) (lf 139646432870411) (lf 7969930296323065118788) (lf 100066162565266)) (node (lf 12685107373) (lf 125357748158536) (lf 12685107373) (lf 12685107373)) (node (lf 16644776136) (lf 125351037157460) (lf 16644776136) (lf 16644776136)) (node (lf 140204310388927) (lf 1130534362850115672) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123158188507292) (lf 900805692213133336) (lf 123158188507292) (lf 123158188507292)) (node (lf 14161584323) (lf 918828888023990316) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130485978969063432) (lf 15772442819) (lf 15772442819)) (node (lf 3178789) (lf 8781623031379431981064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205138888510980100) (lf 3424613) (lf 8781623037976501747732) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1117015860944044056) (lf 95119232770189) (lf 95119232770189)) (node (lf 927853687049044106) (lf 918834385582129206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960551) (lf 1130496975293464602) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456909) (lf 1053928081825431563) (lf 7969876236634862157862) (lf 11879456909)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 1008911876090445888) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 1130517867491098672) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 102263910252602) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 15704342612) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 696397) (lf 1117018059967332436) (lf 696397) (lf 696397)) (node (lf 3195139) (lf 828743704423596040) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 15435874328) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 1035922479141044268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 1130517864806744072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 8781316788803793485836) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3211583) (lf 7674755338759085572108) (lf 548883)) (node (lf 10846928735012479320070) (lf 100061195714584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15436726472) (lf 109956934729780) (lf 15436726472) (lf 15436726472)) (node (lf 1908841) (lf 1103496267310956556) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 7969903249436533407766) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 6862963500321660567580) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1144014369366687798) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696787118) (lf 1103496268921569316) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013756563) (lf 15435874315) (lf 8781587024572645507120) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856315822162) (lf 109957203279944) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812360920) (lf 1130517868430622782) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861581) (lf 123151745449995) (lf 12684861581) (lf 12684861581)) (node (lf 9371810785588751483038) (lf 128658162139236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123160269275294) (lf 1144040757645852758) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7969732111551181389844) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 109956934729752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 123151745499188) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542600) (lf 1130507970007253012) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 6494001601647080685604) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 864776896402423836) (lf 4362477615) (lf 4362477615)) (node (lf 1712335) (lf 102260353433658) (lf 1712335) (lf 1712335)) (node (lf 1666396739890462770) (lf 1103496269055787046) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85771907383428) (lf 1053936877918584843) (lf 1044949475108126800) (lf 85771907383428)) (node (lf 105016045559979) (lf 12885606464) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 1144026463994544204) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 1130522267282505802) (lf 1941693) (lf 1941693))) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 12953526449) (lf 7379535393577343860780) (lf 12953526449) (lf 12953526449)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 7674728314962298044424) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1044936278552674324) (lf 11074183301)) (node (lf 26941055131685) (lf 139646433132568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 1130500273559961622) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695903) (lf 128649974185995) (lf 828755801064947750) (lf 1695903)) (node (lf 3557187603) (lf 105564659515436) (lf 3557187603) (lf 3557187603)) (node (lf 5436416017) (lf 900825484630753344) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 100066162565266) (lf 100061195714571) (lf 8191327254005001420868) (lf 100066162565266)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 6107586635) (lf 139646433149012) (lf 6107586635) (lf 6107586635)) (node (lf 9445881521099733975230) (lf 1130534363923857512) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 1116978477548142616) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 1026915279752036396) (lf 1859779) (lf 1859779)) (node (lf 57731139018789) (lf 1130494775062216712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109960827576452) (lf 3309929) (lf 828753600967917590) (lf 109960827576452)) (node (lf 97318390243469) (lf 1144039658134208536) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053955576127045770) (lf 100061598613558) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523735143) (lf 1130511268944838682) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940553) (lf 11543863340) (lf 7969786166841337839658) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 13690830900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619411) (lf 1144019866924826688) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1103509463866605616) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 918839882200645643) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 15033172054) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 1117021358502264916) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 6272568599774962565128) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 94561490010136) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 9150593961442522431532) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012188368994) (lf 1103509461182251016) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3211569) (lf 7231799293808627335180) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 5682272796012252938260) (lf 1204357)) (node (lf 127005875298467) (lf 1026920777309929496) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 1144026463994478644) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1103509461450686476) (lf 7047274569) (lf 7047274569))) (node (node (lf 112709673787525) (lf 3506547) (lf 6493992588950267789338) (lf 112709673787525)) (node (lf 11879702699) (lf 837755296490618908) (lf 11879702699) (lf 11879702699)) (node (lf 936861435992506508) (lf 8634112154473037873206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449944113) (lf 1103509463061299236) (lf 7449944113) (lf 7449944113))) (node (node (lf 29138736029715) (lf 16643981323) (lf 936853188446388286) (lf 29138736029715)) (node (lf 12886417590) (lf 139650191573046) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348821) (lf 1144024264971305032) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854496202495295672) (lf 1130531062570352702) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112411) (lf 139646433132555) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 139652943691934) (lf 1053965465221333082) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211535) (lf 7674638242969750470664) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 7969741118750436147220) (lf 2483134469)) (node (lf 102815948431523) (lf 112155823800344) (lf 102815948431523) (lf 102815948431523)) (node (lf 15638143177) (lf 136347495645236) (lf 15638143177) (lf 15638143177)) (node (lf 61030076604459) (lf 1130517865612050452) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 3473791) (lf 7969759141945038684196) (lf 385055)) (node (lf 11215908654132681342992) (lf 1008892084881096732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 1116994970223018042) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1103509463195516966) (lf 2007251) (lf 2007251))) (node (node (lf 10470203524) (lf 100059182432267) (lf 1071975470918910040) (lf 10470203524)) (node (lf 105015911211163) (lf 126456722931776) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 1053954470105006156) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1130534361910591562) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100797085) (lf 1053967664244621323) (lf 15100797085) (lf 15100797085)) (node (lf 9445602264933595545776) (lf 8633913990591875072044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 9372063007504822370404) (lf 7181459523) (lf 7181459523)) (node (lf 3424537) (lf 8781532959386884407304) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73735) (lf 3178845) (lf 7674728321559367811092) (lf 73735)) (node (lf 1351106279510458404) (lf 126450683002904) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979607107) (lf 864791190053584950) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 1130514567211335702) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 819740903416971292) (lf 882806693175001126) (lf 1140957193)) (node (lf 12282388627) (lf 11543429164) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 105559156752448) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 1130534359763107882) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 100064886997046) (lf 8560226109981379395658) (lf 48929945329673)) (node (lf 69823350956091) (lf 126457528238156) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765570287405265141786) (lf 128649974726740) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249067233) (lf 6493884492663606050824) (lf 17249067233) (lf 17249067233))) (node (node (lf 11208532131) (lf 12482723864) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 1144008871808499756) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603336999258325028) (lf 134702523547656) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162411) (lf 828743704692031500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576452) (lf 3457387) (lf 828759098526138390) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 102265050841116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 1053942375477051446) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1130525562596212762) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 12214951990) (lf 7969876238833885413418) (lf 1204243)) (node (lf 101717107957927) (lf 15033172020) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586579) (lf 9371999937318829768768) (lf 6107586579) (lf 6107586579)) (node (lf 1144050661371723958) (lf 134703329247300) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 837756402579759242) (lf 112155823800327) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 140200686117039) (lf 17046683734) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034719) (lf 125351037190230) (lf 53332690034719) (lf 53332690034719)) (node (lf 3482023) (lf 7231799291609604079624) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923200854310916) (lf 94563771711512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878649893058) (lf 100061195714612) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726957799) (lf 1103463281961631756) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391797) (lf 7969732107153134878732) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 7010438369321756573716) (lf 1335435)) (node (lf 126456052375714) (lf 1053944574500093976) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 125351037141044) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1130488178797658132) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293049477) (lf 3424633) (lf 7453250302382673575962) (lf 95118293049477)) (node (lf 11745452199) (lf 1116978477548339228) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (node (lf 202317522337840) (lf 1130496976098770982) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 46731190542357) (lf 837764092583575559) (lf 972885284000301124) (lf 46731190542357)) (node (lf 136352328261814) (lf 12482986042) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 9150593976835685220424) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 1103496271069052996) (lf 2105595) (lf 2105595))) (node (node (lf 6375858207) (lf 125351037190155) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 837764092583641132) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 1053967664244621402) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 882806691161735176) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7674638249566820237332) (lf 4630814725)) (node (lf 129205167055019) (lf 1144026463994478616) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668906181) (lf 1117019159478976564) (lf 128107668906181) (lf 128107668906181)) (node (lf 1630361895557480490) (lf 1103509461987557396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 94560952975371) (lf 7674638258362913259556) (lf 1187979)) (node (lf 105564995961004) (lf 1144000075715477532) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 1144016568389910586) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1103478677137915946) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 9328820276) (lf 7969930293024530235454) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 112163608428616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 9150639015030982262860) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884026638398) (lf 1130534362313244752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15101075613) (lf 10469212184) (lf 15101075613) (lf 15101075613)) (node (lf 5570650179) (lf 900814489111822380) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3244315) (lf 7969930263337716285448) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 7969930269934786052116) (lf 40133852209157)) (node (lf 97318390292645) (lf 123151745499160) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 9371810780636921724982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1103509462121775126) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 85771235786780) (lf 999900283486847014) (lf 5435957257)) (node (lf 169328347856932) (lf 126455380754476) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 1144019866924777536) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 1103489672657010736) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 918836587893719098) (lf 8560289163674697580624) (lf 1269787)) (node (lf 69823216705591) (lf 737364) (lf 69823216705591) (lf 69823216705591)) (node (lf 745501) (lf 1053965465221333076) (lf 745501) (lf 745501)) (node (lf 17248821441) (lf 5682263782215928414216) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 704536) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1116987273641639980) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1103489669972656136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3309935) (lf 936849887629803542) (lf 352267)) (node (lf 8707709976289488437388) (lf 10469687324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1008906378532274230) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 1130496975964553252) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 12886040640) (lf 972878686393663536) (lf 1812127763)) (node (lf 101717107859607) (lf 16643981364) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933445) (lf 8265060189303468556360) (lf 5704933445) (lf 5704933445)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 112156226453515) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 15704342618) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 139646433181782) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 7969687068957837836296) (lf 3211529) (lf 3211529))) (node (node (lf 125355869642914) (lf 100059182432280) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026932878448541828) (lf 1026920777309929524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288167) (lf 1130493675819008012) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359031) (lf 828755799320117260) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p35830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c7298edb1cd60a3c0ca807d093e016491780e124ef12bc77e52759db649d474352298106062c9145275849e3b0a3d5c8a90f5549ce031922d817a48b43be527185f6086a3e0c87d0f8149be3378b9ca4db1c7438c8227164e19cc591526b8e3a1c6c0ef824a88830b9c1ca91d880e701cc9288ef280e7110403987230e420ab413b82a124963c22933c28500b61c7438c80bd245e1e641ca876b07161f44931c2e7041d11060d28440a4770e8c0e147cda4761f3292dc719245648bc79f92270ed122260ca813e88832224173926300e609bc77992671bea037402b82671dae0a0c92d871d0e3211041c781c3054a062c75e8e45246e00bc3e687650efa018c784815105fa3982934c185249d499e931804b2355476615b91d9041d499645487cca4c701cc930d25124b9497e45587bca4bb1c8c390871d0e3609ec13f80870542495a92dc0730e461c8438e871b0e3202fc06080c3071e0aec072827b24b309fc92bc1d9049549563de925391561e5a928c1a50e3a1c6414d83a5071d01ce0398f08a49f1c74926c08502ed01ce039924b8e3a1c640d283a3071d4926071806ca48706ac90d40738e3a1c6491980c3019223ac76b807305363bcc1278e9b04a2386c02580a7054a3af406682e705fa398402581fd0046486c0c59242a48f1ec443e87d2a48739ec07f819500b639148d58df502a200bc06e923d827e018c3d5923b91521df2911c8ab0f4546f6238845891db22c444748eb8e3a1c6c1c6c087247508ae243846a845302248de42078ee21f52039c71915ca2b6403981b324463d2a039c71b15c21c7456688ef247a3b5c114822b00e60e342d988eb11da2b6438c8ae5040e0d4c220838b071e0b9c06182a505363af4779820f0fa21dac3cc9243017a036406e8e1b1bea4916020806ca487489c22a873f0c7249064598873915a21ca91fc7d5017a1dc43ce52318e3a48c291ec71d0e3648ee15082468ed346347a542078ed239ec0ca8e6124763c220ffc1ff0032081a91dc71d0e320bf4919c3a307151da60c980b501621c740428177030605f40c28e451c3600d4047878b0ed21fbc0c980b701621c7438c9233071e0e541d282b71de548e60429230a46f0754107523383261c6406480d1246648d62cb8f4aa4671c740ce81991cc239ec918c10902f548be15b80bd0fda48b64548794a4571c6c07082b70fda1d943ca80bd09424892914c049014d489e38d84a7244b476c79b52238af62b5a909c0c101860e4a568c1d7043501ce03988898e3a1c641c5844187463c22039c7210d861acc90988891bea4894039844b08821782444cad10e421c7c36186bb0d6622242f185e10e22014c17e8e6103fa008c4e9815102663912444cad124261c3478447778eee2222568cad124462b8a912c7210d861acc02280470bcd488e30792130a2a0d4c910871915c9488636b873b243f45cc37d4ad1a4262b8c7a786b30e421b0c2f0842b15a148761e1840ca42f006c01381fca427484c90b521b8e3a4866042817aa42f3d1c730871915ae14347a581b3242b12ec2cb51758dae45d2909c2fd1e110e365f2855b179d0e2e1c680cd07154846067838ea3f347e440141e383c2078c367520f81361272906c6d70e7947d68fa8802a4170b84904c89d240f22b43fb4775913e1dd4902c81d0731480e1568398a403470c014477b8ef620628ffc6e30e7947f640c87ff91621ffa3fcc7f907361dd440e51fb915e47e645887f4a3ef04f4178489391261aba3dcc7190dd61d323bcc7790f7147d6458889a909722c442551f38e3a0cf419f82d9048947c645087f8a3df008c01285caa3db079c1518244a3d70a841214825853e09123b1c4ed09ee0f84009882511521d8a274c7390d3a22bc458888289c3138406284e8a3d31d543884ad18c3e2b428f3c017004a0fe28f2c1db03b2475a8f1c33d23ae021c0ec82a1048947860ec82650485477e25d91aea3bb0dcc19e5195879646528edc089096a0f2c23747178eb61c5a8ecc7cd11521fb21a0c71d068e0d028ebc71d0681475606080c50b1d2036454880ca3a71c643ac91d186961cc28e7c0c5019e07128e6c0eb00dd472e43e87b0a39312d420591c78be617f436751c5819600a28e1c1db03ba1b3a8e0c4b5081146fe044871b1bda46f625b846ea3771c3c3768410a37303cc223806ea36f03ac0d181c2a36b12fc06951b3820e13ea8d8c4b1235f069c2c747158dda1c528d6c0eb034607128d5c0eb00d90736075844100dd071e0e680c1038d46a62248070a34f14fc38b51a58da21c5a8d1c6d10dd61c4a8d0c5a30962139a664c7190e361c74664519f888601c28cec0f123370ebc1625199915220ea8cbc29d0d21465604484b508cd16ae2d58730a327378c2aa8deca323069c0e181c50ebe1cc28c3c089078a461a8c7c4af085216461e1840a8b1b1644067858ca31b069c8c5c5a30962164a8c4c4af086a102a21ec0ef087a01ba8c3c483095a119a8c2c4af086a102235bc6610d8a1adc8c1c34f0e6146061a68730a2ff0a8c123517d83be090a8bdc6fd0ba645e644e8865915a21928bbc6610e61458e304916289af135c26f80d2a2eb1bf439d9173913645c645888aea2df04440ba516d8dba1bfa8b5c6ff22d31a9c16f516785661a8a8b2c2d106aa0c9a8b1c1df053e088a8b0c2b304ad) (ReplayFast.packedGroup 6 0x49e410953838e321c74647835718954e0605e83690f364dfe43e8812a6fb0334162537ba6be37ea9bcc71b094e476c72b53779dba0bac72753758e321c7414d9304a50703fc0ca807f064a0bac0b2933f25061efa9b9cc5b19494dc63ce822d0fbf216c3ef52578e361c747418ec1010e495a9b6d36d1cf54d1e0ec9346a6df06c40a4536d864a3b5a9b5c11f023a30029b4c10126c120a644c8828a6cf080c9b2c1d904f54d8e14b8e9ea6c3068c0a4535f81061c6c38e8261048d4d7614e868ea6b7205442d87c2a6b32e249abd20926114d5694c80bca6a7012c133935183b207f29a7c7970179495619280bd24aa05928ccc0bd233213429a6c3af064146668cc8794a6973b041928edca693021c98b53478e361c74043825f04914d1602792e8a687015c06b808f00ca4d063c0878ca67f03fc09f533d8ae236ba98fc0f1263d4cee38c871d03560a6c1c7531fa4621b1c35d9251263e0c4a997c0cd265d4ce603f822ca56b22b495a533786ae0e6299ac7230e421c6c38e827f04fa4cce14b824aa62f1c6c38e9316a66320843808823114d20164568804a65f0304162532d808646aa995cb89059a482a994c0f105894c9e257932587861022991c04f02651e4642d8790a64310cc207531f85320b12987c2cd06ae4c3a98ec08301ce09bc952531ba4a239a298cc89f10394c5e0ef829f04954c5614c821aa5f304040a54e6b8d1e39825c4c6d70df92c960d29251248649a4011801724ba07f242ac8ad10a91fde21984e282ef1c7438d8b2502ee2ce438c8b9d06ae0e6c97c881a82ef1fdc0bb8e6d074639aa0bbc71b16fe245438e8176900705540a98dc28fef200c09c871b0e3a2c945bf8719173a245436386bb06a60d7c58a830d062a0ebc5cd8afd0fee05de0d08177037e15645c4489f9142227a3fbc71b0e3a2c941668719173a1b5c39187211cd24c5437f889d115a1fdc40282df065607a4127822504ee2b8298ac71b26274c544f452fb8f3a02f2401c71b10062bf2729ce6d24623952401c71b0e3a2c94166880326260b82401ce530e361c645ce871d164a0b343fa88b110060ca41ab8b3925f62c543fe8823114e0c545cd89e90dae1bfc98ac53316cd4c4e4f4812316cd394e7299311a46239aa97cc8ad100a4be2986c2cd05c14be638d871d25f22c92664c24b1d89316e1ca871b0e3a316c9868cc8a51f016c38d871d246e083c9478e6699ef0e847354c5b8e321c6c62d835506be33da62dc7190e36326c1ab8c5aa61f0ca43bdc3990ef6200a986c35b18994c2e2f58688a6130b3416f53079e1a12a478d5303810a1c6c38e9302a60b06ac1c953038492091c01180cd24354c060d09268a5ff184c8bd5231835248c20c4c0850e3a062297ec0850e3a00b40178e0b1c5e0626081818902f14bee168835f065148a60729228a5f30ca41668afca5bb1c6438d82a9241b12cc34748af916222bc90647a38f4622ac3bf524b8e321c6c92592dd00e54bd673386371ce1464e8c98dc8a4970aa492592f525ef1c6438d84bf0d1d4bd656c871915ca2b5c2bd8f02a5e712cc06952f1897e164a977c4a725a14bb615492eb8e321c6c34752e983ae07f296dc0cf0d1d492e96d82a924954b6e38d8ae100e61c643348ae4a4a708bc05e92530fb11f5e45487d6a4df229c37e4dffa5b637fc701526d8d323caa933c71b23b63b223b5c05b051202f43cc876b0fa21c6c38c81d5251a499c2f5926d24dd4b9e04382a10e3a1c6c123824b049a073c93352e591321f42971ce4d1c4a3744970c151027d4b7e06e80d91b7d4b76572866915c14b6e12a82511cfd4b660d792d785fa05323c0c8990f014ade02d92b6a5ab1a6475852d38c6e3ab2968d1db1d594b3e02c80bd24f6050a966c0e101794b2e4588802a59303cc963c5a703954b1638d91daa587482437e52c18b2e3b4295fc4d9039535ee2868d7aa57b05f40b34dff849e37fa95dc04323994ae638d8719193619bc64b52b7805e018a95ac7f705bd4ace38e87190d8e1aec0d2924b061e0e4a958c8ab0f154abe1739236a55b45c443148ed8d5e23b443152ab8cde4aa63338da8a54f03a4952c04b014d4a8e03f805b03aa4a3411792a18f9e4a7e45587d8a4f349e43e8529d80b64a3294dc4bb25154a663ca88a90f114a5e0418041014d4a5603792938e4601040218190845712b411552918f3202f2947c1cf04954a360ea82108457020c38d822aa5171c642cb52878046092a938c2a1049549ae8ed8ee2a4630214918400980fe094406c8008926349ac92e88eb24e224c47614e09a3b639c2498d28700e649ac938925d054a06944988e08a513018c001813ea4ef01148d4493184a224c494480d30d3249da944c0f30d323bf2498c71b011224c431b8ef88fdf22ac3f75287a4e23b6a942c08924eb12b40695271854a492a935c2a524ea075c93881a524d54a0e44c87aea4f71ebc93cc8990f3149ae15280e524ea020c93580730e3a1c641c7839301a60e54183926924f6093493c47f38d32379a3b8c7710fe54a069408e77033a391a940c1950332397293fc4af1d951d9631b8b7e80130a2438d82b7245e1fb400480590eca39343eb91db045e18dc72b527d80fa01fc733527b83ae012c0fe5275854a020c93580730e3a1c640d2838f07260e5417d830701ca034c934927524f3)) (q (ReplayFast.packedGroup 6 0x139a78bd3b51bf608ac72c4e6b8012033c066871b1cd6476c91f93769cd70684004934924fa064c06780cd00ae3c5c0d181a5034e4ec49c880bd0f2e1e6c455887d0f7a1f644198859247e39ac0b393bb272539ae38d91db277e4ef49dc80ff02d60c9478686371cd54ef673093bd1e354efe76292671c9a3b447438ed6a77b03fc192816aa777059c0b480ff064a39529dcce551cae4ede22b92a4a71b1cdc9c6479f8f3e02f278bc1a100124d2493e8193019e033402b871b034606940d393ad27624eac9c88325017a1e5c45587bd23b63c5c9dace5d0aaa395a9d9cf4b0aaa48929d8d3b1051a0a3c91f8f1aa7634d24762923f251d4ebe2098408a71f4a3c9c75391819e033438d92eb244e4e441cb52258e3648929d6c71b1e26476c2aa8f0ca757499c2aa8ed0a73718dc786539381fe39329c7cec5051e3c6a9c3d19d06194e06060937b819a0b029bcce5d1c7a385407f817f02c94dde004934903424c860bb92f51cf54a9631b845ea51f0a349c3525b85ce086a92bc781107d48fe38c871b271d115e1468325001e00440b5845704613c5e07f855f02c93b0e1278bb89d0f1cdc07f855502ce15942c24e7f8aa63312735c56b08b9317e3ca80bc98934e541438ec498871c6c2538e0895471c6c2538a21a3b63c323c8c79105260a5475447919d7a0a4478d4397a3b63cc20b0c77d072d050e31b8cc48013068c0d380090342064c06680c700ae1c6c38e8e471c96397403e814326f20584726824b004e4e7c73082930f220ba406e80d726f6393a3c8c0cf0d2717ac20842ed8e321a3a174d23f0421058600480cf019a1c6438d8e6b0012069c72e81a11c8e033438c871b258a395c2aa86371b521cdc9598e5482870334063871b0e3a073c0ea824b1c99002636386bb02722884174800906a60bac1898aa31892058406b81a705d61e4407f82eb0522033c06680c700ae1c6438d871d05da0c940a18213041e17ac0e781d10d26092c92b8e7f1dae380c39b931d036a317a0a1c1930faa1f4442d88990f6620440a183690af215ec9d281b9190905861758aa301fe01f4148819300ae069c3c8816103a2083c3ea87d110b622643ce87b3102202f40a1857f06d11e4638e8f031dda0ebc9d287911885312651082e900120bac09c86c70d760d4c1898aa300ae03749cf8c49034e3d2c03e82910e3a3a1c768832516053a1e0c980cf019a031c38d871d0496091c013824d08de48bc2548f309893015c14882eb01ba4e7c551807d0342064c06680c705da312439b84ab2701312638d871d24b64db4126824695470a440d08193019e033406387190e364e9c94787d1113220441b487370d1e39ea0b0c0cd0e320bb4192925718920ebc9d28c5f02c215d455181b718b1312676193471d0d0bb638e8c49189500260d093af1cda288409c86c70d760c4c06681a7275a0ba49d88ef500120bb2664c0cd0d1d0bb60d082ed1cd90f0631b8ec485db1c6c8ed8f0d0aaa2cc2004c1a11cda01f40c980c1019a031c02b871b0e3a06d41d7937701ba0a149cf8f1b095648bc12682471d8a00241278e0b254a3a22174c139034203349d581a705d24acc73642e9819a04e49d593ad1442033c36386bb0e321c6c9d783132726332407f807d0326033c02b871b05d23c3c06f84a3017a1e543cb8799115222ac44c877d0ece1ef441987d1042217ac8ed8f0d0aaa059c0be82ed0772001c1cbc40b0826019a176c0c1018e015c0098459005600b423880a91c150ba69d882ed05d2332407f8057078208443ea885b258a3c342538555072d0f0606780cd0e321c6c2f586931e3617b49908f16877f1c3418d439780fa064c02b879d0ede1f0c05e816701ba05f49cd83970026206c1df83c1112322b444886aea763332407f807d0326015c38c871b2762083c3ea885b0f3a1ecc99f814302aa3c448ed8f0d094e155405e8c8f01be15e478785a719094ec606780cd0e321c6c9c9c29327254ebe09c80cd25654eb69598f12a757288409c86c70d760d4c175831327551e4603e8291019a031c02b871b0e3a0c940b08ed10496091c9af81cf049a385410780d7005a023c3c887d4a7571c6438e8b1727530d5c58153a7834e39da9c5c5a70862139a624c7190e3a31442bd8c48944304e40d080cd0d8e1aec38d8e652566069c1898ea91d6a28849c1855525a14e0e38c871d27060d541ad8cc69443033406787190e3628849c553a58e321c7462b8cef06be328a510c1a71d6a033409c92b31d521b1c35d83130342399438c871d0e6e4e9474f832518a2288409e8cbea74b069c75a80cd02724acc7548737052a4bbc0d08e6500fa064c06780c700ae1c6438d871d0496091c013824d08de3ab42aa8cef1d4e0ebc75180dd245d4e8e027812ca733015c9cc53a1864a0d8a9cfc0cf019a4baa9cec7810fe14e6e06080c7005600b40198e0b27363c2a664c0cd018e1c6c38e81cf03aa33229cdc48f015101ae02b806aa73300c403153979dae4d1c74d5395851a0a0c76e53938d1e3c6a9c8c0cf019a1c6438d84a91e964e3e3048692a71b18dc798538b8d1e3af20c4c02d005e38040c48e22a713015c019841f00c94bbe38d92eea70f0a5476b538583260304066873706d20e54162523d80ae4a2442d87d5041e0034002923ca513015c3c287b32511489e2559226a4f3) (q (ReplayFast.packedGroup 6 0x7d49138f4b09520e5a0fac49f26b905869e584c70a9a002438c871d03ea4d740b08eb51d623af439b80f5198e26b4069832526c505860cb807d00ae131c0fa935d0f2202f43cd887d10b21e5c45588330f2a22a43be854d0e321c6c38e91db0f8e05841928cc5271a331a0b0c71b23b6065c03e800927e24e5c933829702c14fc679c8ed101ea4ff29cbc1970a9a002438c8737135a16142cc80f101a60a5c76593970826139a9cbc5990a9a01f49f8845908e213923e3c19700fa015c05e8797115620cc3ec87bd0a9a1c7479f9397244a03d419281d508ae11644b38169045a11c4046817d049a02b470d41f5832e131c2a6807d00ae1c6438d871d0196034425e8791017a1e5445487890efa1f1c2578f391e7e1cdc66383251d964f649a3824b048e00b474880190046073c126939903ea023c08e817d025a38da9fbc8ab1065131e26380090e324fdc2cb53fd810e0a5c06953fb811211aa9fbc4bb098d32ee9f88458898f153403e80570e3632ec9fa84c71e2606648ed8f0d26ba1e4478d80bd0f2a1e5c45488ab0efa20cc9fd83b9275e4fc29fac71b094612841cb44c799764d743c8871b23b601f40cb8057017a1e5c45588330a9a1c6438e93f527ee131c1928cc727fe065c03e854d0f2e22ac3de832502d603dc00481492779131e3cd887d10b21e5c4558833032e153403e84c7272d4fde20983b908114fd638d91db0f2e22ac41987bd032e153403e87190e3a4fdc9fe8325198e05a40be93f527ff4a949ff53f580124fd478453fd8e36476c3cd887d10b21e5c4558833032e153403e8719272e4ff439b85851a3a166ca02829702c2132c22c5405a4ce3b3c22c842b08e63b1a9fac0f127e9500602b80bd0f2a22a43be8067000a0ba265dc54d00fa015c38d80cb01a2127c65d8f130332476c25e8f0d0f223c6c05e87950f2e22a4455878910664fec00394011d8a500e31b847508b9500638d871d26be091c705824d08ee024a9fdd2a508b23b1423b935f1c1532ee24f854d00fa015c38c871b0e3a065c25e8791017a1e5c3cd88ab10fa20cc42c91db19764fe49fd84c7064a4a9466393ff8e6e3cc2263c4c10e321c849fe87370b0a131c22c8d3b24ce4d7c24c53fd9e623b4422c935f08ee38529fdc0570a9a12f424f807d032e1e4405e80090f2e22ac3de879b10fa216438d91db27f632ec209879911321f441dc8011081a17ac10853f98f2e22ac3ec87bd032e01f4912939708ae4fe29fdc197093e01f475a8ead1d7a1cdc2c285991d0e4fb47254cbb8e36476c3cb88ab1066153438c93f727f232ec39b8da91a3a10143338da49977065c24f80d10196153403e8cbaa7f31e5c45588330f7a065c24f80c50196153403e9225272e1164192847108e611dc0b48f291c3605f402680a8997732ec79892a51da14fde3ca88a90efa4fc29fac3af03854fce39b8b82a7e3015c0038066a7df382c9af8ec4a7db031436386bb029a072c1d7830aa7d74bb478d53e9817a49ec0a053e78e32463478753e58e364f8e044846ea7c30a241498ea2a7bf0a6406953dd8e32463477353db8e3246349ecce1126be3b2a9ebced726be386a9eac41909a14efe044871b08de0f14235872105324eec9df80d2a6bb1c6438d935c8a9b4f2c2a653cf8e321c6c9e753d385324baa6bdc0571af54f4606280d105814f3e153868ea79b12c425f8f3ea517002494553cb80124a6a9cbc79911321f4476b8087262e3af41a987910012015c38d871d272e0a5c0e8824b041e008c17382eb028e39829e4c2eb24794f1e14382911d454f0e38c800927854f1638c93c3897e165a2a6c71b23b615329afc29726bd15362a685531e614eee04493baa7830f149dfc0e709394eee25680f501a53c6e0398f1aa77300b4049537781ba4dda9cdc0c50589058602b871b0e3a021c98b824b1d5a009c0e781d905263a3405e80310f2a0ba445485eb02c14e463c087da9d2b015c38c871b272132ee02b871b0e3a4c5c1258eb503b20a4465d8e94a727037406b8e06943f287c05e5391a6160ba29bbd2511dc5395639187210e361c7404382470496034c0ec8e549e8f12f43474f2f81ee052278bc4b325d53c46154868e9cd703940694e5581d209fa6bdc5eb05d1330638c871b197f0a8c3474cbb817a00c450fc7990f02019a004c7190e36033406781a11cd6035c06f80091bfa39cc115868f26ed002606780cd0e361c740d281a7258a287c975800919763c4c7988f4b064a050a65dc009143e4b140d287190e361c7465f8cc5198e32ec39b939a99771c6450f871d197e331c06680cf1cd6037c97581a31cc23cfc65d850d0af23d1c2d38cc0997f002406680cf25d6287c96281a503461c6c1928e551e363c3431b8cbf1af63c4265fc1a5019e39ac06f8009064a4e447874009819a033c0048e6b01be4bac50f81a7034a068c9a487191d8a39347688ed71d961cdc6bf850d1d9e10c468e8409081e0f0c3008ec7083e3b5250fce6b01ae037c06792c5034e06940d180092692033438c871d275a4eac78b832525d64ecc50f8f310e6e4e4c797850d197d4e4e0678e6b01be4b1450f93911e55287e0d380cd019e002473580d701be4bac9d99349275606949d6832503463c5c38d871d0aaa18dc9c98f4102aa287a9c9ce6b01be069c79c80cf272303049c5523f8b4e) (ReplayFast.packedGroup 6 0x1e4405e879b10fa21640b0854d001226b475e8e9f27963ac42578eb51caa1cdc7948584935b133473e807d00ae38043c88cbb0a9a1c6495389ad010e3a5493580d10bd648943378b82a44b32ec03e8057017a1e54454877d244a4ec4955c0670826103a4d6ce01099a05842a680090e320aac76b927f2796050c39b89ad01e6034a953c7190e363b2c79f92ab24d7021c05e879511521fb438d871d0f8e0ba417381cf2706092412682b69d2b021c65d871b0e3a3a52931c0e9014d3a561259263048d38062668e7d02c201f438c871b097a49ac9ca92a71c024ffc7544e0180fa015c05e879711561f643de84bd1976153438e832512ce05ac0b4800d02fa08b41268251049e3a5470052a7899a39f403e816124d64e5425e87190e364ffc758526b897a49ac6608ec4a4d749ac2668e7d097a32ec1438cc124ce3a7c985841300fa015c05e8797115620cc25e854d0e321c6c3478689018635ec8dec4e3002246f273ec19727ce462a700ce01254e39f2935ccbb099a1c6c38e8eb11d963c3c14880870546092c123819724c7073c12692bc997713340b0854d00121c6c773926324d63bcc65d92a9895e4aa43b28ec0a5530a8472a526ba4c60d4c26681611dce199425993eaa4c713340b08ee70a9a01f402b8edd032e50147798295017a1e5c3cd88ab10fa1ef43ec883310b232ec9319349276e3b02931c4af1dba3bcc0cb854d00124a2c77693970e6e3b042c28e551e53166406187190e3636a425786c30d76139c33384330c1a3692266c4cd094a12849fa93c324493a1e19282eb189532ee38d926a899b4b4426680730d32058496884cd126201cc983807d0012015c7518cbb017a066494d8eec9977002402b87190e361c743cc88990fa232ec76080870542092c1c981cf24c532ee38d91db1dc615343b244cd899a1a649688e8726924e3c03e80570a9a13349f08197017a1e5c45588330fb21ef43ca88a90efa057c65d4e879d0e002438c93d325a213349f084cd0d324aa404392d10f2201f402b80bd0f2a22a43be84cd1d0e489475e93b100ce104c20c93251e514ec603e8057017a1e5c45588330f7a1534015800700060014016845902ce4af470d847102fa093405752a9a5a21e4495484cc9d0f133496893b126924e3c9f0819700fa015c05e879b10fa21643cb88ab10661f643de879511521df49a480c525a215340af80090976050c7438cbaa76312ec8c592d1099a1e449f092d101a2032c38d871d2552092c12381cf049a4af434c8ebca57b01f402b80bd0f3222643e8854d245e083c1739382a55301f402b80bd0f2e22ac41987d90f7a1e54454877d25a215340af86991977489476b936d08ae4ec42648458899b0584968854d0e363b7477992bd23b63b8c954928b1dda065c03e8057052a02f43cd887d10b21e5c45588330f2a22a43be854d0e6e161426684cb19754aa60b08087262e3a8c14a81970a9a01f402b87190e361c7406884bb04963bb40e7873725520ba2968d2d1281312f497652d1a5a2501e25e93cea5a3002438c84bd27a6501425e807d0e321c6c9688ea919820a149ff8ec4a5a301f402b9405050e02f43cb88ab10661ef43ca88a90efa12f42a687190e361a24a038325276205ac007800d099235ec22c92d0a80f1c6425e871b0d121a3c151930b0bf2109476a540582c201f438c871b1dba065c25e8cc1279e3b0475193c727ff07549fccd7b0d114c2e03e87190e363a7c9859400a7c31a6478d53b18a9a01f402b816b0006019a95ec7190e361c749a592bd1de54e5e76e94031de54c1e3c893e100e519de1928b1e82c3153400487190e3605849a48299260e127c9cb92eb27f23c6c25493b101ea034c4d6867713494fe6913854d00124efe94d8142a7634efc7955397893e129425093cf24494c1e928930702c20a649a4854d001249fc97593b1272e4fe49ff53b19e1e3c6c07a93bb2762034a9fcc71d064a500c4b393f8a7ff1c6476b8ec51d961cdc07a89ad01a549fe25d84bd24fe4ffc0fa814328071c6438e83250e6e331a9ffc4bd095e3cfa9fcc0d301ea3cfa9b1c4bf09663ce2983c0090e324c1c9b1925127a7165c8c55363a4a24c1c0b0800926c64f3c9cb929b1e254ec61e08f0ca72f4d242a680090e32165c0a1c71b0e3a3b447a591db064a050c798536380fa015c983816105324ec405e8797115620cc9a4854d0e364e5c9b1930702c20a649a4854d02be002438c871d01e2034c4b389ad0e6e4db29cbd30727a605829c6c47713014c1e92893070976462a983c161269212f49c7854d00fa015c38d80bd0f2e22ac419930726c73b1478d91db28063c32983c161269212f49c7807d00ae02f43cd887d10b21e5c45587bd018a153400487190e361c749fc8e8724f20c9495eccc50cd2331a93cc4bb1da13a1e9a4807d0e321c7439b8cc70b0a0c942cc92671d0e39340a481c501ee4af2097c051025d462e0cb81991e25058692881608f8f49e405e44c7851648da0b0c71b02c2131c24f935d23b64c1a263c4c702c23c3c00487190f8e462c78947c7898e058478780f50a9a01f400480570e3606643e3935d0f223c6c05e879711561ef441991db1e1a0f0406982971d8a18dc952845d001e15ac0b343c18e36021c1e089a48f8f131c0b081f5895e3c3a0b0c0090e32058424f85970e36)))) (q (q (ReplayFast.packedGroup 6 0x4bac1518025278e2a8c2088c4903aa01fc02b85eb1af64a3425387d51cba38f442d82eb02a24a22551ce2515463932660d3c7001e002438c8e711cca165c0078cc11cce07540408e6901ba1c6438d81611cee310c9fc4cc79d5a312672b8e3315470bac0a8923c935b003c00487190b2e05823d8c00924d24e4a235c71d010a00240bd810324623894726846b1d3d11be9ca8c491d8111ae0a892b683eb003c0bb871b154611ac78d81f50c6e28820fac46b03ea0a5c762446b95460024390871b135a1ec49a48299198e3d3c76a84c1011211ac23793c127bd1ec638d91db15461e444d680090e3247646638597052e1c74042800902f6040c07b9231001e05dc02b81611d2a48349338ead1cae38cc0ea82eb02a204fc3d8887d0fa6199c10a520d8e3a0214004817b020603dc918800f02ee015c04084a90c6e3a7c7128e4d02a20bac09f87b110fa1e6c05e80d724d2380a74ac00f02c21c74042800902f6040c07b923100ae3b5c7a5922500fe489c3d8887d0f363a5405e51d9801e05dc00480571cf639947388ed5010212a49a3935f2536398c6fe816103a2035c33382e89d2b035c74a4ed5801e4c824d6ced5135a034455193491e9e48c438e80cb001205ec01186c70d7647627a7c00f02ee00247398e7b27764bd24d6c00f1daa3d3c0b080d101962a8c004871b0e3a1e44906923102f6008c07b81030496476c1e084af135948362578e729e9f0344065800f02ee002438d871d09624f3425b8e731e5605ec31b802304963b2a76ac0d101962a8c00780090e361c7425d816124c64d24947920d246205ec0118103043a476c9a4928f001e058406f849f02ee015c3008ed500fe02f43ca88a90efa3d3c31b86951e693d3e06f80571cc239147a7802f02a210940324ed59dae1a5476a5263801e12ec0b08aa30f22037c06880cb00121c6c38e920d246205ec01180f70206092c8ed83c1893e003c0bb8057078201fc05e879911321ebc91286371d5a395c78b8e32a44b015c7308e451e2e3af21e0c49f01a2032c02b805d07823a7c726808105d602f493d92e2a41b037c24f80d10196003c0bb80570e361c7473d91db25ea39c49a3935f048e02047318dfd049a02f401884772532024a8ecc0d1270e4c528dec19b1cc2395c794c6371c993c5e17592e09d2b49a470d4e7d8e42021404180891bfa12649c68e709cab0a4474f4cc7810a32ee07880d295471c6c38c829d1e8d26b6007800901ae037c70892691ce51d9607893de8a9b12cc9ae41f5801e002438d871d1cda3b1404281f48783003c004871b0e3a39c476481f5a50e05ea0b0c19b033e39749188e76801f002438d854d001e035406e80df02c207d49c98ee7010608ac9bb83c1255201ca1e0c2a925e507d6928816082d31c7458f416183ea153400780dd01ae037c0b081690e360f047058f1b04561d947864677911a208c410839c87831c742a6867703eb153400780dd01be058438c81f527ba3b7477993f31dd907d600780d727de003c06b80df27b605849eb80090a9a1c640fa93f327e107d62a6800f01ba035c06f8161095e05a638d871d1dce3c3c79f93d9064a331431b83c082c305a4259935d001e0374004871d0a9a037c0b086771db905a600780df01ae03742a6871d1dce3c3c33b93d8801f15340fa816903ea003c24f92ec83eb003c24f80090e3207d455188338b2e3c4a3cec17d038507d60fa83250e3a153458f44cd84a22ed21cbd383274907d6007800903ea489c266876909524a6c38d83968ed31c643b444cd801e133438d8f3f09520f068ed8f2a83eb003c0fa9267094e4f0c76841f5893e33020b0cee71d820a8c72a400f8a9a003c0b0816980e61c6438d8b830cd22dfa0b0c71b0e32003c15484cd02c24834a038eb082c332ec0b0828300121c64007871d05520e4c17384cd00fa015c38d92370faa216c3ce80bd03324d8c34741619976133400782a925ba002438c871d07260b9c1c7839500ae1c6c7658087262e23ac1258eb1049a073c14291d8801f32ec26681610a9a01f400480570e3639f40fa9349189202f43cb88ab0f7a1f6441989ad1d2a05a47878f1b23b63c341e08637254a1174007801108e2059c117817d049a094470580e9015905a66248e7d00fa1c74192896702d605a4663800d01f605f4116824d04a2093c78b9403277d3c5e7228e1b1d36013c9314cc78e321c74663871b198a19a479f4e95935a133465d81f52692153476b8ecb24fe380434b8ed49c0310cc300840e935b133473e807d00ae32ec0b081f52692312405e879711561f643de8e011d2a26b47874e95854e13342a6807d0e3a0c944b3816b02d2003407d817d045a0934128824f1e2e38dc7088e91279e013c06280a69c034d2476589ad89664f3a0fac4cd1cfa153403e80570e3638043c880bd0f2e1e6445588990f7a20cc3e881f5135a3c3c7548f1b23b63c3494692a50bd60eec8c78f0a935b15343c8871b0e3a0c9466292c5135a4b4c75e49ad899a39f403e854d064a05ac07b871d0e32331c0048057246e4a34173866f028e4ef20fac4cd1cfa01f402b8e010f2202f43ca88a90efa05842a680090e3626b478781f51d523b148ed8e551e1a030c74a918f1e1600cc9554e95817a1e5c45588330d861aec2f5860d05d210cc8de49ad899a39f403e80571c02) (ReplayFast.packedGroup 6 0x3d2a4a6c3c126421b1c35d81f506261c647628e9f1c9a3b5c175921512971c6476893ab0cd71cdc64743c18d8e1aec0fa831300121c8414e854d0cd605dc7368e711b9239947238e7301da0bac25e80d301060f0473e466b83ea19ac25e929b0a9a0a7436386bb06261c843f680ed01a6020c24c894b1e1a4eb4787938d1c15252e38d871d064a252c4b3896d12be4ed422982eb1d591fb636386bb0626002438e8dcf1b8e37748c98e868cd7153414e86c70d760c4c00487210e3637447628ec91d3e393407682eb097a034c041895b12ae0f0624c8453129907d60fa83c1264219ac3cc47b18f2a46da3d3d29300d91e66004871b0e3a37746f18df5064a18dc662929b232511ae23581468f2b4a4c8d5466b829211ae00b91aa878303c414e86c70d7605348cd830a83eb07d493e80090e3237447648e671d3e03b402d846b1dae12a43358587017a0f040048dd101da1c7c8d58075252610d421c85ad2359161e38c879b10fa216496080091ba23b2476b84a91cce3b1438c87370aaa16142c38a650b3214848d68ecf08724a52335c0091ba23b2476b84a91d3e016c0fa87190cd602f43ca83c1a31a0f047654795801237440768ec90e3e3b442aa84af24fe036c701804100de10e42d693ec8cd73b5c762879b10fa216493c84a90e6e15542c2859927d901de023807688d700246e880ed053a12f4220c0d3003a05221e0c0db1c060c1e020924883eb07d4146828b1d5107d672a8ec483133be42aa8f02816f0a74162400f845a00340ea816b1d5a155475a400983124944004800f07820622004c189001e00249a480b70cd649a492e81f524962c946ff41f5801e06243358931001202dc04282a5249e1c7438c838f072606ec06984bf060e11ac727819d1dd902de0c4800f00121c6438e82a507260c1c9a4846b250220cc76a400f8e36476c0c480090e361c7405b808502f6008c938871d016e0214004817b002e008c0fa8189001e05dc2208aa324d2497492581fd1bfd1e4643e87a68883062491882a9256502de0fa846b016202dc0c4800f0012015c38c871b0e3a39947348791010e23ac150824b049a0e3c1c981cf08811e460c487190e363b541548f468ed712fc9ae43c1878224c2235d2c5031211ac335893128120622335d251031111ae0c486c70d7611ac33592310f624cec9ba83a1061d19ae06e8189001e4c6a235c18908d60a043359231256519ae38e818900121c64140838f001e39941428cf71cd111ae2358189001e05dc3b5866b00e51dae235849f25da0622235c79103121e64150846b00fe0204764446b801e05dc0fa81890f221e6415082a9154601cc02b80bd0f2a22a43be846b0c6e1dac7564799a4624acc0c4479183ea06241a9800f1cd239c47328791093e12a49f54791801e39c404081890012015c38c871d017a4b9c3cc8ed51cce226415487d1255e0e4a0fac189001e002436386bb0e321c7414d838f07260e84988830e83131c6c0c48a21001e06247298e6d0e3a0214004817b020638bc0a880f7004607d43d8817701021e4475493491d8a11bc31b8f1b054e1fb43d7819d1e2620ce25f93ce8f5f015c3d780bc8fdb127c9e747af80ae1e6444c87af24b604fa3c8c081001e06247298e6d0e3a0214004817b020638bc0a8924f02fa07d43d892fd256e1dfc455878b0f22067478993e724d2382c23b80908f2307d40c48edd001e394c736871d010a00240bd81031c5e05443d892b70efa22a43ca82850102015c38c80bd093e129c41943c189724f3a0c4c71b23b6003c0bb89ad03124d2476a9231237a26b40c493491daa1c74042800902f6040c07b8025004607d43d89231251e015c38c83c11cae38cc764802f02a201fc3c880bd093e489c2cb8f308f23015c3ca8799115222643be87af00ca04fc20982e70f210f064d6818926923b5438e8085001205ec08180f7004a008c0fa87b124624a3c02b871901020f0405e849f094e12a491a43c1801e05dc9a48cc100ae01743ca8799115222643be87af078218dc71292e3005e0544173806508261e4610d876981a210221e0c79511521df402b8e45005e39720c4c00f00121c640c4921502c106260fa89ad0f221fb438e8085001205ec08187b12462331c4d6879103ea1fb404292310f621c74004817b004603dc08183c10d8e1aec1898d7b0312129c25484a10ed23cfa0c4d30301021c74042800902f6040c07b87b12462015c05e87950f3222a444c877d0f5e489470f8e490312392c7118e5d82a2018a724c08100ae02f43cc88990fa21e544548789049a003c0bb922f0cce4e0c174821308a600140e882eb012639241338dfa9c3f015c7278e291e2e3a8a6bdd20d25163a523f6c00f001239ec76a8e691ce2399404084a90fda4a6c0b047ed81ba003c0bb8057017a1e54454877d0fda35ec72382eb0cce1f1a6bdc0dd010e003c004871b0e3a35ec01181010492092c70f824d01864adc15b81570d320e5473a92c71ce535ee004814899833ca47304aa39dc63b0431b8ef287831c6c38e80d104960f024d6c4bd279e12f44d684bd00121c642cb8aa298932b3c566835715c92a8e0fa84bd1982021491880090f621c740bd810325d60a8c9e3805715463a7c0c48e4b1c463ad403f815125de49ca551c1f5097a3304042923100121ec438e817b0206)) (q (ReplayFast.packedGroup 6 0x1cdc4d4830706d1256e4ab839500b60da41838009232637b439b871917050da62548799010e4f1c0cb807d0e461c8438d871d08a2030c066836905da253613f894d049119ae12a80d9245d0da60048ded25be1cdc05e879b10fa204c1b482e7029a19aa4abc799072a4f1c0cb807d001237d47a582ed244e203c1838e1a923f32243088c86901f3a6c06c82550f291e6604380090e361c746ea80eb05da1e643f6c01900824cd41244799801201b46ea4169828601bc004843d0fda05a42c38dcf1d3e3ad464784cd001e500a0b4c1430e4601bc36386bb0e4203040d181b5062605a433582ed04ee4a5a2c3c14300de10f43f684a90b0e0394041806f02860aac38d871d01a6203c3cc83250c6e323c0078cc4901f00246e884af191d161e02d8143087a01bc9e3819700fa00240b484cd1c06374406c80eb191e12bc2c380bc8fdb002439187210e3a37d476b936d1e960bb42aa82771d36093c5da443d80123754760843d191d1e5675e805b245d130e38d871d194631a4652445580b6021c38d871d01a24f34123824d2455114604387230e421c6c38e9259048d0ac638d871d15464d2c73f406f85621c6c03782a30e324b6a158c7210e46050c38d806f010e0a8c38e82470496076413f80e503eb12f4069406f8e361c6403780cf199105a60a18169099a1fb421e8a2082d31c8c390827b0d8e1aec18980091ba23b0474f8ed11c9a15541758957175501be0a193c7032e01f4004806f1bc63ab4764805b03aa0c941838ec91dc600246f187230e321c8438e827b1c1a094406c8bb5045a2ee43ec88ab0f2e02f42be8f31231a3cac24c8bb1098611fc5d7842f1e3901be0a1871903ea46343ca843d099a0c1c0b4400f808210f419280f30e3246349e3819700fa1c8c390871d0aaa3ad402d800f11561e5c3e7880f08a202f422a806f056248dc176835b04ee2ee2037c32501e61c6c38e8ca508a6327c95f806e88ab1c648c693c7032e0e549d082e7029a256a228c04123721c648c68f410e361c7422a8451195a10d424792bb1e4638f42838cb4801f01f43de87d918a2003a0b4c719231a00248c9832502d113361928143278e065c03e87230e421c6c38e827b099a313412880d9176a247c5db855508aa3ad405e81d526e11336004871d232613346df443d864a1c648c680090e461c8438e8dd51dda155417682771d062ed41298e07008248a421e91b91c523b84775850719611e5638c918d278e065c0048dd11d823a7c768805b094e155418380091ba21c648c68ed101e601f470180d9017a1e6c43e88590f2a07142cc85a70b063b3c2868e4d029200948c24cc78f3602f20fac14303ea4f146474cc189424b32647c307144131461269297245205f471e8c4581f60592510c7230e421c7413d849914420c946268c451dce3ce4128855517693136391872104f61c747038e150aaa255c5da4c458e3a11dc5d88cab04a215547764a218e461c8413d8ec11c063b44765855508ee2f1c4abcdff05db01148d541f5a78e065c03e80091b9e379c6e88dd500b60384250832503aa02f43cb88ab0f7a1f64116824d04a2093c6df8dcd0106012c91480e51b86029c07d817d02c9050e00486c70d761c6438d871d03ea031c0668193028639b47388dc91cca020402d8291273e4c8473d934726be091c12584a91cc637f41268019006e0bb41e080db1ce64e9c39b81a323720c4c7238e7505d6143464142ed8012372423d84771cde10f47394143828607d436386bb03460c4c77a83af062d050e0fa80cd018e002436386c30d761c6c38e8c450286378c7568f3705da0c4c72b82eb12ae3b2412580271982183479a91891441255e79b87190e361c741928c510cd231320a1c1f5034e050a4a5c63726e51dae02d928282871b1c35d82ed062631140fa8193019a031c361871b0e3a050c112934726be091c125824d004e1dac3358cc10c1a4622335c0090e32373c6e38df5232637b4175866a8ed701f436186bb0ed6330430689568287252c1928143191d252e76b8e9f1c9a0bac4a54c8f8e361c746268c4b18d318dc9d94c45a73e07d24b3c71b0e3a3134625845318890bb60d181f583ea00244b38dc883eb07d400489671bb907d603e82ed0e3a07d438d8087052e091c126935f268e065c592896718d1288634a8f2a92af1c8424c8957191e28841758eb10d2a3ae2510ca210cce4ae2647cebd05d6323a660c0ed0032325e21d8070991f3cfc9eb93b308ee319a634c0090ed6378a592c0f5095e034a4b3c1f5010e1c7438d829712ce092a3b5c0091bea12a46e7805b0ed5288638d8c89192e114c63449ad81ea12c625880d292cf03b44a642ed83ea12f438d829705d9255e39084990e321c749da8e591bf611dc6558d3b06be319a4a6c01900d91dae0048dcf1bce37346df8291006e11dc06d83c1a6aa024a0fac1f507824c8494d918a87830f04736876b02c10f063b5918a83eb00240fa83c1264225344ab8ddd1dea03b41d787a78f4e070a4abc6c70d760c4c38c871d064a255c7568e571e6e0bac6288737242a3cc24abc3250d8e1aec189871b0e3a255c4b389ad198a330431b82eb1d7926b64ab87190b2e256a4b3c6c70d760c4c25d814392b6050c1cb9403075e3c224adc555276a0bac75a4957864a1c6438d871d189631342aa8637242a) (q (ReplayFast.packedGroup 6 0x29e04180a6815b020c05645e18da617822f4c6d30bd1179636985e48bcf1b4c2f346518e36194232ac71b0ca9193638d864c8e231b4438847138da21c4a1a1c71d06850cfe38e833e86771c7419d4967810a45ba0bac08502e905ce042817282f302140bc495b889e0da20c4c0870311255e1e591c0929b03bc93b41cd808e07324a5c0091be921660048dec907300246f548338012379a40ac0091bc5204e0048de0901f00246ea47f3801237423f7c0091b9d1fb60048dcc8fd300246e347dd801236fa3ecc0091b911f560048ddc8fa300246f847c38eae1cc23dec65d0e611eee2e380288f631d8439847a791161fa23cdc4910b551e660d1814c8f2f198413b446b834611aa3cac7ef0fb11e2e3af834b22ed1c7e33084948d67065c02d82eb267d19ae2d191b08b0f069c8c8834b038516160c58049026d15360d38596898716840d3859488df03cc271445790b62052229c291032e0c9491b836b0fa22264408443d833648f21b4d251001d05ee40b8838828722a43dd40bd80f6036412a8037011d003e0a1800f010a002438e81a102f6005c8d58de31bba02040d0924f030605f4934923100121c646ea8dc725be36fc6e1828700b2066c01a8369011e1e2c4558797198202f46f384a7231a37b21b4c009049a09449818dd08287050c0079231010a1b1c35d871d034205ec0119315061a0ebc98f42b184fa08b607382c48287003c042871d034205ec011814303131c6c38e933282871c740078085034205ec00b80f124621b1c35d83130012050c0368ddc82871c7404281a102f6005c078926902be05dc918814300da051e0048dd8828703c41d7806d072e00243908dcf1bc6371c6e882eb08a618dc0a18df50a9a12620a1c2b118a5003e00793490286501c9904143828e003c0a18edd0012377407593491d8a3c34391872105da01b47448277008601049498047049e38bc70585851e15050e0048ddd01d64d2439187210285051e2c3800f0d8e1aec1b48147045a1ec4186818909863c220c4c2a70d8e1aec186839725ee0622116c0eb0d661aec38f807500da4a4c0e381c3064214fc0d3870f089216b20a3c36901d6161c192800f269210f4237819724fa1c8c38f87210e3a0e541db82ed00ea01b413b8019002e010c02092930cd6051c3cc82e727422054409885b10fa1f0c41b87dd045a3b8c7198e0d1bfe05fc547422d832e1c643ca8457231a08b42a992a527791e6635986bb0e3e0c7410f862708721c3a3cac325032e4de42aa94032779051e0d182ff028d19aea03800e86d3161c192843d001e4d2438e8369163e0024419919286d300246ea87191bea0da44ab4587801e4d2421e80091ba203ac7648ec10e461c84176806d04ee010c0209293008e38947018dff1d8e161624d817f08f62a4221ec00f26921c8c39080f1087a050e17681430b09130e2618ef88b0b03c414c82c0887b03c414c843d058913360d180d288ab009c1ff443d80120ebc6ec422d894212a479f4161818203142cb4143a48a09f2007c00f028608b49908009099a37220a1c00f1ce202040a18e6d1cca4f1c0b08e690012372439187190e421c7417684cd1cc6399c13b824f1891058673681611cd2016c73b8c43001237241ca82ed1cc619ac1838dfc82d3021c8bf400f8286003c7868edd087a3c6c0b4869927cd10f60b4822d834e4f120b4cf130aaa00246ee82ed099a3b7474487230e423b1413b824f15b101be0228070801f050c38c806f001e46340b48ee324da3cda0b4c14300de1c64007918d045a11540b44369a31a10f2158c71912ce0d5c6354169828601bc007816906d20ac2261c71b0e3a0c944a543698e3246340d3822d087a03ac3d3422da78e065c03e8ef31d7a3cfc02d84a101c202f43cb88ab0f7a1f641168009099a37d2116c0091bea03ac0cb807d1dae4db40ea822d049a094470d9297245205f46228e4482d31c648c693c7032e01f40b4836908ab1e6421e830705da03ac04387230e421c6c38e894c86d301f40cb93c702d21c648c6836925aa1c648c6843d05da12a41ca819700fa0c1c02d86991c2219ac748443d80121fca1b4c2ab034e002438d871d1baa2a8c9a580eb12da12ec0694169872a1c648c681a7001237d47798ebd1e7e03ac17684a101c23a6c40787951c36093412792971dae06fc22a8592801f01bc0a18009001e378c79b8f310e6e13340048de305da0da2007c16900de050c00487d5087a003c2618ded099b03ac043871b0e3a0bb43f6806c898712a49e381970d8e1aec2aa8737072e0c4c0d187b100fa002426180e50386072c0be818b0b32370c2c280fb10ba059c40b87c489871c644d4845125be030c05e81cb0f36166443e88590b09003e0a1806f087a05a43ea86c70d761c6c38e89570b0e3b4464783250c6e13342618cc518b6256c0074587828601bc0b487d50d8e1aec2aa9403072e3a7c2c3895b83460c4a4abc0091ba2464ca018dec887b1e6421e47d5a78e065c03e80090d8e1aec6fa8ebd1e96016c2aa839705da0b9c1898e9b034646dc0e8817d041e1f5442d87c31e5e059a0b4c06f02864f1c0cb807d00120e540b48de31d5a3b8c79882ed00b6489c746866b060e38321b4ce8d1dc61c8c38c87210e3a3b2413b83251d8505a60a1839500de002438c816912ae256c6e78eb50aaa) (ReplayFast.packedGroup 6 0x46c607c80ff1f991e8e3d18128a353043c90c51a78786013424980ab0cbe0ffa8d1c7670efd468602c93e8a33f014c2ef8202a327014c01451918dea1b3a8c5c2bb0696198404e827a8f2b0a0c15b8795267146262f3865d0cbe02ba8bfc28303a6093c117517d81a2031410e801900e13cd625a8f34a2ef06ac19b82a1071145be19b8aa2a1e718ec847c353044a0cea163c0e701550afe16380c3057d40868f8881c9e9f089c33490f29e970db4169833a9e8f2bfc30c8af89e8316c42e94f3f8eba1cc2098c137002e04c279cc6690e753cde15083909e6b0f2c2054f318ba23cbe433887488030b8c35585d687ef0fdc00d840090f321e43f5916081d303a40554f2b8af6155a794c75f0b593c8e165835b05e11f8e43787e2900f201c8f8930c9e3b08ec1a0463d8cd218f278dc09d09313c5e2dd864c9e2716fc0144f0f8dae1bfa786c3ef09393c2e150838e9e13227437f4f038da61ef277cc5bf0b7a00a277ac08100fe18f2779c3470e613bb698c839a9dd706f40db80d284b30acc12c4ee789de155a771c23b0c9d3b8611d833a9dbb0b341954ed783b2091276ac08100fe3b3a768c89f10e93b3e2d9863e9d970b441af832c9d930a8419b93049cd7020c7354ec7802e07f2762c3c308561022421c86d10853b0e02680a886d70c941b54ec1a7f64f8c1e2849c9d7b013c10144b1834e03cc2584eb98da6080a75ac03301ba107c0334eb18b821932756c04101513aa6084814a82e706a408481729d47198424d4e9f81da3a56023919e9d23066c175813e9d1b040c0d0818302e53a2606d803908fe024a6fec6571bf93a1e06884e29d071df40334e7f834a072a223c44700e939f60d781489cf703d41604e778062019a3ddc5c90f7539d60128105020e1044303c6030c0e1b3a739ce7302a2055c8474e73a042055482e4e71a6fa070a737c2f906060f3e1e783cd0d9d39b603f828d24a939a63e682108d670bac3599247041d399e1e383f89ccb17ac2064e63876a0eb43984e61895e102a72ec43900e1396607a82c49c4b03c47124e57885a102a72ac5a303950ea61d487309ca70b9c0a64e4f805a106423f80651c9b4d040484e4b8362053a724c6590ca5391e8fe83989c8b16ec2f04e15871e0e441a48e149c7b03340e14e33874a0a6c9944e2f834a070a714c28f252138961d282c49c4706cc1c4400d864a0a340a187d71c3e00341184e1f864a065c0b24e1b8722385616991d686e30dc406949ad853606cc4d64e0183663802454c1d3045e22a40fb4e118d221a3c2e086529c17014c1fc4df1897e37c2703c4bb0821380615491b49bff12ec2074dfd8b76194a6fdc3c31beb12ec2044df18e92370a6f6c023026537ae16683269bcf11fc0484de381de46a26f0c3fd0cba12626eec4eb1959376601382029bab12bc2044dd185be481c6e7c81b073137362fc84109b9303940e14dc78e1a151a6e1c2a90d2136fe28381288e8b1d143984c8f991e0e223c8c7910ed935ee1e1841099ef075493287d7041e08c41738323071133261918164998b470c1024cc180ce1f342634cb58f02019a2c8c4bd0b2132b63b987f4994b01140364c8f85521d2a634c4af082109e61d1831684eb09e4397827498bf012c0728273031e029a62dc6590e61314e011820498a306bc0a64c4d86460e541c44c458f02018a621c3c307f92ee632d827a91634e4403343c990420e6a1e3c3c9078e1b3a456c19910c11d0e1548743072122ae3aa91a291531f243ed431182020522184c3090d820c421e0c07b07810ba602d82e88f8f016c3e3476389ea1d8a450c3cb2391114e02d84529133037c9ea489780f64d0a44ac6d12375224e38e91e2911f01ec9dc488b85164a8a440c009232521fe02781fc90fb1c748ee487b8da2469a033c05700cd018e02b806280d3015c034406580ae01920b2c07d02c9083e02d820e812701ec049422f80fe08ba0b3c07d02cd05ae03e816a811f01ec047445b8102116a10ac05b0429084602d82108427016c109414180b2050209fc059027d1166040845888bb020422e409180f6024204ac07b012908c603f823088bf020422f48779142224a427c8a1109d200645088008f6f22843db48679142219a3f2c8ad0fc91f2644c87c88f4b22643d248619152317a418c8a910f5208e45488309043208c410480b9046202a3fec8230ff91fae41187ea90a321844284871911621da436c88b10d921a644588688ee722c43b9486f916221c240bc8171101217640b885c9083205c420482f902e20ba42dc85b10fd215e42d886e8f97216c3e544f990fa13e2429c87d10a51d9e4558766904f22ac41346af912e1aba421c8950d5d1dce44786ae8adb215c2b644f9908613e2009c77300251dbe3b780128edb1db400947678ece004a263c05b098d222607f805911112ec62578e00975f021c8f64825810e2092551c08723d52a4636891e8951f16848ef47178da21c5a38ac6d10e29288604391e0935303cc8d044678112119a057c083015d02ae04180aa8bc71b4c2f14469811211a2236c08908d9193e38d864e8497021c1254243810e090a122c0870489091e043824692db021c8be4249810e09223a9c7190ea51d4638c87508e9b1c643a6433d8e3a0cf23a5c7190e951d3e38c874e8e1f1b4438746538e36194a054c0830151))))) (q (q (q (ReplayFast.packedGroup 6 0x4fce3ac93f29e2f195c78b432f85420cba9cbc755272d50460d68966975f191c5d747b98eaa1ee24b6c29f12d9503e03e807f1db9503625f940b8546034aa04c4bb1d89501e360833aa80b07bc12d5403a80624b432b892ea807197c32d89b6a7ff0b4c18553f98dc21ce29fac3730e994fce1ba92f48257141c09553f18046005c10153ef85ee087a9f6c1d7043d4fae2dd86570bc5425635190950e014fa625c82a30c921a3210ac1d504294f9e3ab874e9563156c55853e1a25244ec31b90f0956315a42b38ab0938f27244e3852f139d1b9637286db0dc236ea9eed3dd1473156c2b38a38a7bb290c2af89c8a7b3186c9ec4b498c2a2d229edcb4727b3187c5c84b3f87be0f7459f53cd805a4f32756c1d10522083a071c0e31d5908060ec82008783036c25283c0a7af1b3c1e393d58b8a00a290fc6d7243e1ce29e9c3bb08e611621c9c39307220d148eb53cf8bf24c12412c1df10494f3606b91bb00c51a2e5388a8303de29ca344c68901a21a2a9e5c23b04ed4f1e02680a68a43147429085271ac14f1603a91cd018a4f0e00d8408a5a31b642d892d10df928869c886fc8f931e343e481f6865f0cbc51053c183fa179a92cd3390fbe49629dfc2e722ed4ef627d86cea7731afc3668312a76f067409f53b585660e729d9c18f0e61217612a80928f6b16e42f0458391461c021d8c58310ba1ed21d4c3b107514ec60e8820ea75b089c8b253ab8cde17ba9d3c34902e94e9636d86fea417482c37e53a183aa0ba29cfc1ef05ca237c2ec529d85164a729cbc6eb0e1d4e5633d874c92b7256c40a4f5d9f7211ec7ae5279a4f24c329c9c89d240e23529c8c77311354e3e2dc85e2a71b18cc31885b90bcd4e1e2d885d0a7070a449e4537d8bbe3af29bcd20705c93116622878c8d5b1ab4353850ea6ef1b5c39c53758cc2029424e5373a56a22729b8c1ef0bb12a463758a90a6db00cc032936387c64d7e413877ea6bb1bbc18a9298a6ab4e643be820d10c137461658dd0a6973d049a4c8df05bd4d1e1a983129ee33dc40a98f64a107209c1f04fa59f4a420c0a8904c9de71c7477953438cde1ce299fc35b23fe4cee1cc9335904222e2999d20705c10af612f82bca4fb1cb493e5321889601d298fc2d326370d1c19e531783520522988c1d10526084265ac4d1196a20fa96dc04125b54c2e4148834a60f47142055305897a102a97ec48925ef0f1423352f58de61d32977c1e304354bb61a4873082d715540b552eb80b2067497d52e781ca061405352e387a61b3a10ac28b04294b8602883fea5bf04340a752db81c601c296aceed0e013d2e43787f4957305241894a9d868a3d2a504ca09153a272c0918ab8953b04740928a469413282454e811f183d4b4e10e801f01a54b4644e88650ba14b3638e83450e614746378874a98d31b6437d48478ebe47422ebcc69089910061ee84010a161aa435685d711be0b82200c847109221a43fe8400a58f0f74960c5b30ba14a06379837525014afe1ed861d0ba1482630c92bf10d2174c35286ab0dfa482417152bf8ff6228c17186a70df94af60d291b8a5731b5c37d508b8b72422a95bc5bb046a193a959c72708c61262957c6691e6316cc7988638a557199c2da8638a5530d3c33080a504f54a9e1f583f300514a961ad839aa547433c86c863721c5221e4338886a5371bb494cc75d0e2139a67348066a52f43c48068251220137860448083004200546f08496a11718942f04ff386a61d327f7d08b1fe611cc7f7508b88ee11ec8455295a2e21cea945c089010e37f40418021002a196494552938b1e1d42947c6650e754a36903930ca517126c24c84d907f94a0e17092798ffa229c37f501b81060054043801f040609f280bc6d30cbe1cc24c4c083010e09ec13a865f24f124fe30c86dd22f5238e2e988df90d21fea46bc2cb023a0b8246ac2cb05c1232e0418085032123061af9174917b16cc2e9412d825a0d34178c083003a00540428133032104b6178812d11ae15a44a842f185e222f44608125119522f608f811d127d0bc645e88d50246237a096c12d0ad2156c471412d803a00540969283010e02144658963127e0b4417087f50ffe2624374813d05e2406c1929016a3ef1ba48fb52898ffa2122943c015003e07f2941c0c7003a053a940c7590e9d49fe1a58083002a021c00f91d324fb3ae413e487190e2202293dc0c9017e0b1293cc015003e080a93bc4e7093149c601680652682223a936c877116949ae06480bf058149a614f81df0439499e02680aaa4c72d8c5a683db1681496e0f281e70d9d496603f828325f549560eb821c9caf0f0c72b52518522067c948524f8dbe1cea924c0f1248f06940695245875e0afa91bc0f1246b069c0695231897a103a915c297058148a625784e2a1ef43dc14b9108a44f403401a904ea2d70e6c40d881d240e227c8b548af915e226a912c6190bb248368bc86fca3fb16cc2eb51eda372034c04291d6a3d711dc2398fdaa3d33b4431d51e38d3e42563bb88a2a04b39cc812815102ae425431b9074a04b478c0aa901b0c6e40928f1d03b0c6e419a8f0cfe102aa3f2a8eec3170e25476607980e51fbd47260168477012147062aa8458a37b18241114165832a03fc0b251bba682023a6dfc03d1b7d46e604382a101a546d632c864e8f47107428387a300c9) (ReplayFast.packedGroup 6 0xcea11ed43f047a54da449c3490d921b3427d85e702e2224a9e0c027003616f49e055118dd60dcca9287b9097e163c0639510aa8712dc25c949caa8316d4333863aaa7f54fc5038527185554fe29b851f14092bb630f8aecaa7b0cf419f80872a6154ee0428087067d54e625f91ae8a6b14dc28f8535145d54de1a49531005254d60b894e0a9c70d24a82817106925414a71816f029154ce15991f0aa630b6416d8028aa5f064407281caa8f751ec24d552d852e0912a88c1ad2a2154ae3aa91dcaa530a8c3a654e385a60dfc37994e30625549e393874c975f0cec5d786ceaa4b1d641b9874eaa471b4c38e82d90b7e1b3aa90c66926ed493e2da867321e6493a670c2b319c1547e33784e8aa3b54041a9951ba6761cea55cc36d05a62ae29fcc57b27f1529e2f094a70bd15466334889d113621cc8b8863d0a964ddaa8bd1e3171154563069513897a1022a88c0cd036647caa42cc6f05665214a54545b8cba516aa87c6d30cba4bb2a86d46506b64cea692cd510aba3492a85c57b0e71540637782d306925402a84c6690dc21cea8f8c81d07391f9e8f887e6aa0f19a431c86a50e755416169837f06794896169837f067548260f792250a124822a81c6650d3d540619e833b02de05c44128ab8a9ff15842ac8d56a9fb365c6af53d78de24f5a9ffca9d06da4ffaa7ac6d729e952c61e2846ca93b1d54a4e541f868a507c3ac94b099371b5c36e8c9aa9f733ac5f48d9f191653e615994f783de3742a7acb8929e745ec44e86ab256948960f78619244a4dc4a78c6a7269151d62ba9474a9df07bc56d54ed823a1fe2a75cbeb29363232a74c6f50b8a1b3aa73c1ef15c553962bd85751b09538e412833aa9c3475c19e82a10489537e0f78ad8a9bb1b2c19d54dba2f21beaa6cd4ab23f9535e47182e4a9ab0b4c1bd833aa9a7356c2ae8d2ea9a31b4438e82d30dde1b3aa1fd43f0489533e637855918e153365e5855917992ade2778bc8956b2ad42ac855f156d2ad66a8856515691dd63ba86fca9970b4c1a154c983de0d6c6e8520da41a4b02a63c4ef1a9953162758d7ca98707bc5674ac58ad22b12a60c55b0ace34d2a5fc55b0ace3052a5ec123289550fe2df943e9b2f156c2b08d96958b156c2b08ac4a5db1c749764d3b8ab6159c69d54bb80a60ff2a5cc2cb11223c226c0c57b1b0152de2ad8561185d34ce2ad85670ac234caa5ac55b0ac2366aa59c0e5014d283608f8a0c9c3705d470d833e9e973d2c16f54b186e6521aa57c2d3153a0db43778315104a0c2a6eec2cb1bb94bfe2d886d925fd3c4e2f485e307ea3c4a901c353240552b6a4c8c76a957237c17254a9a6765192a53c6cb1125344628d852f1a2152962d982cb0dc652643fd87f510d21dcc27f91fca94707bc9b9d37322d9528637f889d10ca481c8fe850905c94ffe41293fea93f423c39d549d8dd61d2a309c6d90c25526e0f7949985960b7a971c3d125c5525e1a282d306da0cf2a4ac04b0151524e46f82e28ff30d6c3fc5491898216b2a47c3530731184e30986fca91b0dfc379874ea9170f2c2365489879222e270dc1751c35521ea03874ea90b31bc1ad8d5aa9071b5c36f8db4a9034fc413b547f86820cec0d58174a6e70b2c9b9547d814609ea797c61b1e5d512ea2586fea8f74f8c256849ca8f3033c1c85477804a4f8aa3ac5791aed3cfe1a58f3ea8e721d443392c0a83b1d54a0e542f86b650baa38c023004a092c06893e2a8bb0334067945c9dbb057c76e546f804a006c09944db89b6034aa36c12305c151ae368875b0e6151a6156839ca8cf21bc44154658dc60d6c39d5463822a057c0c84a218b6a1b6451051f9a3f237aaa30c357171247d46f5545f89720a8ca2e41e783ce07642f1545d8496009c9f1542da85a22d2634c61518d147ee8fd873aa8b70fbc8455459835204240ba545781e6139aa2ad3730e011fe63fc88d4a83f0dcca0f54538c321a7a3dac6230f695146439944f910a1a729a1c6df268547c68f882e4a89b15d42bc8d4293a3049409189d0a6634cc41ce544ba6f22272963c57b267d3cbe2d98f2f258d51262bd8d82a23715ec88d54478036080aa22c6b10e61510e30c917aa83f1d64a0f4f3f8da23cfaa20c0cd03953cbe797863ea43f19a430c921ea87f07642f3543d89b214fc2d6543ba2e250aaa1cc3ef0bcd50de3349220a86b014c24e543389b60fc424e54318ffa0b829c9d39322d950be776916ca0a30fd40fd85e6a09b41148288737209950b644f8b88a85719bc92754298342034aa13c29705895096768863ca5134a2417254238c364b1aa10c1df053e092aa0fc7510e9e1bc49f4541d8dd61d3a294c5290a56145c68a541b8a3e29020e4c1a10391506618c8efea69718449a54cb581be32d2736c1971cd904ae01e812aa5a3184c968527d8e5649f29d5c6df2755494602d925086d70a341b546b385221aca73ac4bd1ce94f2e32d93ca90bb00dc42e416b833205aa6f3c0db1bcd48a607a9228a4930a6c9244f2b89de3caa727c0db1c9d225e0168896a7df07849f753d389424f4aa0bc1ad02e9505614e919ca56f196c95b531782124c5a7a0c6111e8146f615391bca3ff0d6c8ff4c9781da325a447c0d7111d21f61a2887ca37f00248df487b8eb621ea704c07d0e36020470454138e3a05e4012871b249a033c9f181ab001d)) (q (ReplayFast.packedGroup 6 0x54041a98b3317fa2e2c5d38adb03de0acc33486a10e7e1cec2a586a71e96541a5d3cba718560acc99d4c598692008ca9a4c2b987654246154bfd985e2f8c6cd958703de0acc33486a097b716cc62c8bfd174e2fc45f18bdb175a19a4277946510ee22d25fec2b319c6339c3348bfd03de1a84a3293f918fd1a862d988b3116e21943f288730eee47f412e86392ac61a825fecbfd258e30aa673c5b3192332446c395831875338e6178c852b0a53da62cccf119ce338c6048c592aef1b84277857b2aed561e6ba95091b355616642835b1b35560e0f782cb09de32b63748cad293155f63b9886311793776abc85b30eba55f46ee95818ab62f8a6eed5790b661d74abe94b70ab607bc6ba8c8529321ba46ee557d9aa230746a28c712afa13bcabfc6e9059632b2abecbcd293631c2a36c2cb28d955ee0f78ae4aaf315642b08b5e90ef0b2c3748876aaef0b2c936954698a7013c629556381160f54227956297f31b843718bf8aaeb15d42bc8a50aae716cc31d47e78cd218ea12dc1ef0fce096aab8c56115a955be2b085591aa555b6a4c88df117955ae165956983de4d2445e46778cee1a8aab3c2b322ce554c1cc5503aa061ee2ab2c61b1681558e2608496aac30a8c3dc555fa0420b8226dc4b925c64f8a269c4d309b5238e16f860f11c552b60f794acaabb526c5e2534b85964d2aa95c6eb2a55556638e94e123ae008caac555b879e1042aacc02709f6496aaabc5e100a607f25d7c71d175d55563149396aaa71ddc40f555181a20a8c949c7592525553e086814aaa9b1bc43a655378cca0d4c3dc54d185662cb2a42c2b31661501e25b93faa4ef12b49fd4ded8cd2545a5a9c44f07aa125211ec23d0b3f167c55cc5610ab2306a2cfcc1d0ab630ba16cc0191bd908f611e8ab90b3e08f416c87552a1e158c2b08b4c91270acc5e54743a80e01340c842d996a61d0c44982d91a45444e5e58cd70cd252123a1c7431a45336695385e08ec319a4a32474399b219743a18b530b3e1d841f792768ec31d8468fc5590ac2356a3b0c6890ab21584a6686691a06355466b861705660afc8894743a9fe167a16cc23d0dda16e41a4865d2a1e3364a2d87610bc6178468f816f07da54dc16c81d70e861832449c23d0dda16e41a486d30e3a0b4ca68889302e20f3c27d54a7904a3cde17d833a96a72d4c6914d6ba3ae3cdc19e4b53847a543c3848b530c46167c34485611ad54796159869e9ad70afc2ac94cd19ae356c159866922052d4e2cf8b530ac615846954b538b3e08f4311950f0e1215845a94d198046009c27d4b538d120afc66d8bd31ae235ac159866f220526761f985e48b3f167c11e875513391d761bf95008b3f08f42cf875d133b543c5b0856716a5167e2cf8d2291270b4c37794e10e0f009c449459f847a1c1ca7e899d0b3d1d8632e8349294e0fbc1fa8d1f0ec126762ad950f133a3364a5a87610cd25532383c23d0e0e2ae63ae950f1a451c1e691823d0692197466c950f010a2d842ad8d97296a2f8c673866905664794aa685e10bc60fb40f48ab90e0e54c419d8c8506a63742383c08519b2479432e950f2a9a17841f78d190e0e14c452f554d97c6339c15986230e120afc34491028e0f021466c91e517c6339c159950f0e0e19740b894d10bc20fb427d47078c461c1c15f8689222143ce442888310e645c439c873f0d4a43caaa5c885110621cc8b8863d211e541aaa4c5610ac6304aaa3c6690dc61ce2a96c4b708d108f611e8d22aa47228c43685f0a87f0764a964d338b721792691cd331a45501e0c880e501554f5e334869c9a4b006401383f89a4734942b185591a45464636985b92321341667d85631a0947962df85bd2a6d1d861a487610cba17842f183ed23ca54da8f4d1e90df94e4636c85b5272231a293bc5e10bd216fc0fe4cd98cba006c05083f528f50b669a881fd05b20cea42fc2cb0dba0bba3b0c6cb0b7e53823a0c56110bd19ce66c867319bd167e5af855916c108f6a87865d0da61c7411e83ed07de0fd42cf87612366347ca9895370e82008c0f393d70c61347e0418089017e032c93b4741869254c4a9b833b0e82224a3b0c59f047a0d241f683f511960fbca9b88930de210322cfc23d0ec2167a688c0852a79217e2ad8d988ec30fd41a4876110be53840b8813290bf0b6c099476187ea37b22cfc761047a0fd41f6950f0cba0d24465859f15720e9ca03885e9573079ca9b485f8692232c55c459f8ec2543c1d9823d0c1e0d24465876107de0fd41f6950f0a520e9c42f8ab90d821b5419e8171030a167a55cd5371127008c27d952290bf209429ad531067514a642f85290a6a29342908d4c90bf50fc6888d1e8b3f08f41fa83ef0a822ae48e6814b0cba224c8ed84990982167c42f889f0df61584a26c5591ab1167e2cf85610ab251346ad4ab98cba1d8411e83ef07ea0fb41a482d3292e2a749e0816f02e2209455c86f52a6e18c40f3543f9a8a35842918d048ec31d84a8753c1810a007ca70520f81e6483a11ec65d287e4f0411e443d85220bac0a880dd0879347e68f85191b09224e84090dd1f46412c88c82eb02a2285211ed50f0cba0d24a3d8893010602843608741047a0cea449c65d28f6224c04180a12a4654daa1fc65d278250faaa2c149061150fea87865d069251ec04180a1047a54dc3b082d9074e) (q (ReplayFast.packedGroup 6 0x1d3260ec0950c32318c2ad8c0719d630745de4c638c32301466d8bbb183b07bc60e4c618dea18322a5c6192572228c3bb889d10e616cc90f86690d3e18e42a5889297d733bc67586690c32488495c8353113a339c19d46a18cd2478c95c42c399ae337c61786190dae19a495c8c7f0d3e093ca8c4095812a0b0c1698beb17f21a842e5cbeb17f216cc2ad8d7d09d6172a5fccd4d17aa35bc63c8d5909de45e25f5cc370ab63092161c2c324b12f8e0f78ad491db30145fb8c2717d62e8a161c23d037e0b0c47682d317b221de43b855b19d636a4645835b29f52f6666d8d7117a6308c63b8a1385665322476c23d05a61b040df875d0e7e21dc2ad8ceb17d2346c0f782b307ba186c59985d890ef156c61a473f99b634245e98c2318ee0acc30d81ef295a37443fd83530eee540a161c23d037e0b0a2b6c55b11d90b0e11e82d305920b0c39f855b0ad91d763ad853f23b915b62d98a130ada1d745ec8bab195a2fb427588768ebb07bc3ae8bc383de3474a528c62942715b4476473f847a0b4c16492950ab616cc5098bd917561cfc5e14a1391da07bc5f18c6314260f740918d6097c72f8cab6861b1a1d23b62d98c2917f6304439fc4eb0dd223b4a1142c38b6608f416986c105920b0c459873f17f22adc5dd8bc917ae2ea443bc8770cd222d4a324bf98b6622cc39f875b17f2183c387853f0c3621425fcc1ef0b6633b4ab688bd18da218c37084ef0ee51cfe60c8c0517ee309c5fc866909de49b4a3242c395aa16cc3ad8d2d05861c3c3078ccd0d5f30646028bf7056613bc37487731032220c39f42c38a7e1abc161885103de0acc30d8b33117921462d98d012b063182357c5b318322fdc50184ef0dd204f435788510a2534b62d98c6f183607bc471956d0a7e186c6814ccd83de238a161ccd5199a3154277861b058533b6613956b18f53386432944e999f186c1598669185e1a7a656c55b17792fae159835b267e559c2b794909167444c6ad475d87ba32b204ac0951a590b0e374933a812b1d7404a82c310f306fc11e484f89b2151a161c2c30d5b35bc350c55b1b4d0b0e1618b690ab60f5e1a48ced17d635f415986e10cd230dc0f786a10e760d4c19d822510f255ca161cd730ab636aa04ac23d037e0f5c2ad8b670ab608f45b585b30ab60d2433480950c3630bc34f82c3156e2f24370857b0e7222cc45a8891109e1ab2161c2c305663352617c66921e6152caa542c38cd21b842bd84ef1aa21ce204ac6690ab60d2404a8ccd1a022efc2bd82b321e6559434f40958ab61d6c238859902fa14fc26c943d0586069c2cb84b7097e127c8ac915d0aa6038485684d1030a20f480a94d1256202521ebcb7f23e208f41eb823d069215b43348ccf07ba508c30d8c2f10c621941129171110a0cec34f83530e761b846708bd8999f333c6878bc30dc20acca86951d18c5444699a873a8aff0d6ca4494648adb1d6ca1e81a724290f5e1a484710b3205f42b68d4319ae208c44986690586340c30d869f110a43ccaa588650afe4b041eb845885871d6c29f943d034e06f42cb80d1097e0b0c88851f1847a36a45f68d5b19de0acc9a38d1d2846219c8f8534797da33bc159875b0a7e50f40d381bd0b2e034425f82c32222199c6d292c78dda4b1a99dc5b303de0b2cabe52c78eb614fc6eec6270e1d34e60db8d6a8ebb1d74696d259175f2ebc2ad855d1a592ebe6ac85671a711d761e98baf0ab6365c3ae8c24975f35646be84eb1b4e16cca7185cb186d0f4e11e8c5906924f0436886eb2ab237741a4823d0eae1b443758baf07020dcc38e83d30d9d45e62d98bda9e970d241c1816f06791d766a68bd51ade538c2d98bdb18f1172e646957f29d50f4e0b786d10eba0d249e0823d0e3a0f4c8bc92950b9600641fe8f4aa52b14fca955259869208f438e866328d52ade2768ab6a2f308f48bc92418b123baa8bcc7570e961a147754d9789da531a1e9c3c707a6365a5d7cbaf0e993d2e6cb954327c537760b7875706921c7435f84fb078e0f446cb8d9b870254a419d4d979b0e061424b4d8789ba13540694d75a11e0e626b1cc8b29462fa26b0c1ef292647f26afd4f10ba5170e2e193d49aa322d4427850e99e319a415986a10e711cf65b0855b16f11446425917109de15ec288873d02724d1a673c22510e655ca2c1c5830ba532b69a491fc97b707bc1658cac85c719a4aa392410c7508f6171823d19ce2f6c6ae4ce7847a0b8cab74c8581c21e522c1c8690b0530bea399572983b30bc3804ab9850649623a0c55b1909156636e94b885c715641718ab90e823074a778d970ab6339c36d8d7499cf5284671c5030a0a536260ec55905c652dc55c474185c61d0255ccd5f1ac22f3460e8ce31a8915662b082e3289a156455c94ff299a350c671c1ef0b661864648c6db22f531fe37d8c2fa2f222f2615c5330a36294a5fec1bb01a5238e471939697c70b2c2d984eb19590b8e1719579047a35741719579047a2f6e2ad8d92974f4a544414b8b86b619a4a5442e3aaf20b8ca7e4b3390d6219441088850e7f0e64a9b869e85c755e45b795790e7e52bc1a485b32a222ccc17186e109de15ec2cf86690e7222d443b8b0e85c730bc5f18d75190a07bc37082cb1aa216cc275877310c61fd48fe850905c52cce6cd8c9117e12b6ea5a8d628e7f348cabc8ddd17b6) (ReplayFast.packedGroup 6 0x1b646c7486fa5520a740de82c48def0d3c13e8277013202da1e8c3710e36196c1a7946b0b76194c25c81f907a24bdc2f046ad95de159c57845f786b22c221e8c4b90b761b4c38d8467004a0f4416e86cf0bee1bda1b8c6ad06e216ec32d823b0c9e2146954829d26511ce6a1693768d5b196c2dd823b232a194a339c7470d9d0dc639c823b0b76196c329864f097219cc356808920a21194a98436f86de0dc239cc6d31a461abe32d871b108d1ab6044834f06820cec0b7836f01a519ce1a78099057609ea2b6cd3b29a513de27b8cdc89eb1abc267c51b0d5e14cc51241eb90f207aa12bc1ef29ad07ae04a81eb10a213d498986ac83d7025412b8515099e0b4c0f5857f0ada156c28d86731afd15b61a4856d0e7216cc30c886f184e353c0f78c908e7316cc6028cdf19aa07bc36b86190cd215ec2e992ad0e7115b666b8d5b112618646f641eb812a095c28a84cf05a615b445981eb0ab62f52459c515099e0b4c11e83490da21d6c37795010e1e55641a9837d0c1e2b544f984d9287a06142cb84b7092e0f54960886b1042156c1cd8bbc8adb095c04a84f50a2a133c169856d0ab607aa437c2b30cd230bca2946af99aa149c511456d83d635cc6128cdd1a9a07bc370857b19e113d604a851504ae133c169823d0eb61bbca80870f06a6183c43784f50ada307227ac6af09ea07bc67146af8b660d245af86af03de174c43583c9165921be1a480950a2a095c26782d3047a1c7436886ef2ab21d6c387860f2a020df462c84d9287a06142cb84b7092e0f541f484fb0d9e16bc2e8886710de54cc43bc55b166121bea998b2c90c72f7c51a85310a3a345227bcce50a3a28aa267c34905a64f0411e8757244a0dfc97a8f4b0546133a230c4991d821184114425784ae13dc04a4851995a2f4a39fc61906b645d2339c6d70c32140c90645cb8a5e14e452044f789ee15fe2bf851b0a6627da2bfcbc90a4e27d227bc57f09ee16cc6a58527149513de27b8c1918da07bc49f457f8a3614cc52c8a0514221864ab544f78db6149c50181ef28850f4e1e9852f0a362f021e9cbc90a462efa171c2e30a5e146c68742e39a86148c681425787a6095c2e584f684af095c04a83d305c621dc5e942e38b660b8c4f98ba317ae2f245d4957717950b8e2d9823d0eb60d243ae943d0d8206dc2b7859701a20e4419d82250afe16cc2ad8bed05c62eaa2bfcbd705c62ea212bc3d3012a15fc43b857f04ae13d42ad8bc30a3214c452844f58ab6304428c8c2884af08f43ad834909b21d74a1e86c10dda06dc2b784f5030a165c06884b70722125c19d83d5044a19cc0f791fd10c621ac43787eb2ae6095c15986690cce33ca339c5b30ab62fec1718c388aff08f43ad851517b215fc16486c10e1e183cab488ec8aff15fc5ec8349116619cc357cc27181a333c60246738b6621445f984ef0a4a2f6c507457f97b208f43ad834909b21d74a1e86c10dda06dc27a81850b2e034425b8391092e0cec1ea82250afe07bc8fe886310d621bc3f5957322c219ca2bfcc27180a2fdc334857e87a702541e98ab707a608f404a929513e62b521e9c09507a61abc2ad8a628d5f2fe461243d3847a025494a83d30e7e15b66118a590a3228ca1e9c0950a2a08f49cb860f252a1abc1e982c92ad215b2357c5b3012a14549cb860f07a60b24ab486af183527ce61a89f70a3227ca61ac5310a3a2f02611c5310a3a344a60ecd4b149614946844bf399aa333c6a74bdf9a9a29342928d0a946b28d428c8a5a956f2f545ef851d13f9298e6ac8d7d0a3a298a49dc5b3257d19b6112866c8ec709549e646a1a1fe44ac34c913689ef326467a8dbd06b613da336c44f0c7d160e19083088a97030c06083908a232fcc0f78c3e89ef2fd46208c9929f233d227ac23d069234e2267c7571b0e131692085ac87af16cc31c42c38dc214420f5c3d71b55025643c809505860b4c0f586a1098a156c2c144c58ab6308a1acc55b0ace319a0f5c1eb05860b4c1648095098a156c1ac44c5898a156c2d98bab0c321b742ac84ff2419131630c956886b316cc5fd86190dba45b4906889d09fe22420f5c095058607ac1698c1d0d7208f41a4871d0cc61cc43ab854a83d70b241698471183a16cc0f58bcb17462ea455b855883d730d40f581ef03e34dcc58441eb8b6624f449d8bf70c320acc36e916d18fe483484a889d1146229c0f881eb11221ddc41084f509ee1d8c34f83990ece1314267866d06b24d3a631c55b0ace34da61acc1b294631ba60ecc051776528c62a46a19ac630d22c1cbd3294631da161c583012a0d241618c1d0d42318a656c55b17d11a8630c83490d421c042ad889d17da21cc3349437211e55ca350c5b30c32333430c82b30d4230ce2ad8c38983b18642a58c2317a635c45f5c1ef29e9152e5f5854b17ad2fae2d986190a96333461342c397d6156c66d82c31775160e04a8c1d0b0630cc631c55b186a48245f44c338c3216cc2ad8c33174a1c0444e8865258213fc2ac94e3175530ce2d98619056633342ad8619047a1d5c61486db0df6228c453877710421a7c332866718c630ca2c1c619195a308c5e981ef28aa1aac2c14cad8b6632b45e58ba3156e1564a718ba8995b16cc30c82b3195a33360f78582995b08f43ab8c190db61bec45188a70eee208434f86650cce3084631c6f1291e)))) (q (q (ReplayFast.packedGroup 6 0x523e06f80dd1dc9517e9ef860ca5871b7496194989bb3014c6ec83fca8a714145ae54518d560b7aa27c6d30da218caa26c23b1539510e79280531ac9510614982851de150ee0e8942d850a0842a11c42908663c929fcc0df1a6d35b60ec904a9acb1b4c621431b8da20c6c77b4a9f957a048c54f4a699ace18446b64a558c2a18646b24a358a662952519ca35146629a29eac6f506254f36113832aa797196c2e0864ea783438484282eb223947a62da86670c2a47a29d4c30b061e06bc5e181489fe70e643328ff2a73b07bc22a53998cf64fca9c2c65f0bc54d8e07581c49a1f12fc68741b3835a06ca9adc6f10cf618329aac027003e00641a48534a693075c75e51dda3ba4e62985c3bb08b64c2c1f140e9809603a29a3cc35078a003a99fc35f05a20c9a99dc23b067e0cec0879416a66b15ac06c53338cba17a2979c66f0dbe13a268dc0870546346a95fc29104254ae61d780b6a55b00cc1dd847b26c64a5606b8066a4eb1a2434684bf0e9d49b6151824aa4b312bc207477ba2ca0d543bd524b8eb20de43a7524387b61742920d335254948be07985aca453487c5c88611172d48865c894e715fd487e30c861517191f2601b82550f920362904c0ff028147f68e18ebca3f703fc0b351f3a4b6090a8f8c4b725ed47769ce82b68fb3504c3ec51a388524c9a8bcc02d00c90ca61688328836306c40a6444781de111a8aec65f0bc145661a7865b28d544de07581a3039544962dc86230bc50a7e0ef829f043544860d1952ea23303ac0e55117896a0f2c2085113853a4e6c8cb50f3878a54b2763c6571d8d42b62558678a12b016402d82f2a10f0a9c1104d5f82464cca22ac4550d4a357a22ad4f30df90816029845504092fbe029820497ab1c9c3da4bcd842e07f24fccbcd13f214ac4fa49fd97aa2fbc29689fc979b14dc2998bcca10319bc30a88c0910f13241ed88438d3a221c2e845ef908617ba45bc86d116d414e07084a3245d4146a288638a097014c62a50158eb614fc387500b86920cf435c833f010e4bb432c866123e5401e11f82330479400e0d0808501e649d27fbc661057d287e02b8a1e9f57021c041827511dd3c8e3008e569e1306742868c4e9ddb021c14f80d29dc70424a0b47a3805e1e8a770c19502810e7e1d3839f0e6132fe3248cbe9d8f16ec3274da99b52206a73ec0dd00cd387e41483e29c2b17046b1420d841a17c26f3c3490679374632484689b5320146cb4d99824a23526cbc2cd065135fe8d180669afb0b441aa82ee9ae30d1c7704d6f9ac608eca6e4d638cb63b8a6b0c60914c52b160528ea2956b2b1455a4d5b8cc241426a8c64928bd21761a393ca81b3036442e4d4b886648a2676c65f19d930e638e8c389a77016c9aa4d39852a4e1267bc28b19ed34de20c803300c90aee15d82b901a534b68f38a2a9a3f1bc4343874c9a3b1b6c7844d1b81e64bca68acc8b0ab631da689ceed0df93446166811d2505343e14e923686f30de41bb80d29a17557c5fd4d09a0963e8c0a89080915f22bc95c4d0584fe09f415c824a808f011c8e64cff995a0b0267cc3572a3533d60418089093533ce1a48085010e031c0648e151a2133466688cd30ace335a4c0c55b0ace2602678c0c9005133be68285610ace33fa236c46d001d33b62df81f90bc5079e0f3824a99cf030ca204ce583424862671c2d7243130466088cf890f300a40b8953c8dcb1b9443c4cdd86ae47ec984430386061b3a668c55b0aba3342475c80f11d61f7266dc24f073133560d28b770395333e042808723ad333688a91210e6e449262ac08918a906ce0d9833c9997332c877900704a64302665cccb049e09548014ccb9fee094485b4b1b9636159c58e4cb7a29e1cdc8a94cad852e0a743274ca7844e0c9a64ed0c72016095487f4b198b76178c58c8c9980a61782475c8eb249609443f94c918072379a62ec6cb03b6555a62cc0231d8d31561e28028989f03e40a04c418542092a61fc637045d30e601380232432490c0678c35a7ca003a617c30f1cfa0c2a1e8c5bb07a130a6a728d7d0af23662611c2a504390dae07d8e1f26b60daa0b6c16d0346044a60ec6e31e453046665835519392fee1ab839a97f30c944eb4bf3a23244cc39b913697bf365ca628d58948329048294a5f8dea2adc3674a05940a297a5edc02f00c92c9e58b8b2706aa2cf2532ca6527522c125ecccdd06ae32da56dcd1f15b52f0e1878bc1821a1b3a5dfcb6b0ab62e0a5bbc0c301820e3a58cc5bb0ca64d442f14ab785aa2ada1e8c3d10c9d2ade16b802894cb0d6c1af8b1894c70a9c10e4a5f994e0d7c62e4a59a2621cdc88b44f789ea13da529cb0d0aea2c3a528c0a509312906520908694970d5c1934a4182a23eaa51ad57514be15ec5294a3394ca15c452e4a2b80a204ca512caf10a362bca511cca106be3152502c35b06ae313a4fbc801116927ce08281070d9d24fe18b871090a3031406781ca8f630b5c18546f7834a0e3a1e8c65b0b760f442f08653078a12e4428846687a3196c37b83d10cb60d3c369871b0bbe24fc3da87b0927f16ec32d865309721a441e8829d2552348a476c35728761fd2459c3c5112712e423343d18cb616ec32984b907a20224775486f8db62dda1e8c65b0b76194c25c871b069e1bdc43783d128d6033415382a908ce0094190954490f3) (q (ReplayFast.packedGroup 6 0x46c47705565a33607847e8805b032649cc03e8fcd035206acab2510585264412ab5d25b0495559e2e086490c1955967f48fd8aac706947ec555f8c924f8aaacc43124b1546606e92b9a5be3d426b0c06300d2037c20f8fdf1a73463c7ed47af834606847e588891f9907860f080cd2a323f5a0f0d2df03c1115e9e48fd88427180410e41e183c23f9c7e58f510426115a0f0cd6103ae077c7e981e1018206840d28fcd06863f647eb832525721eba5fcc42501be128c50f47af9fa63f3c7ea8275049e2b3222bc1a51fb2069c7f181a11f9a03345fc821b1ac20b9c7f3888909560a543d987af08ae037469c4bf9834a3f640d08fcd03c2077c5fc8fd2aaaf10e49e1d3c300e1550e0d38fe297f30d0c5fc42138426466e0d191e08427084c7f295431fad084e0d191e11fae552c06682131fa2466c7e5951985fe5462aa5c4a509523f7c7ee95478862255a109c5ed04264dfe0d18fca84270a4c0c981a1034e06947e68fe31fb201f417582130f8e1f4c06e937f1a7334e47ea519b9fae04e48f0919b1fca550e06780c1019a46747ea86991fbe1116222923ea3370304066869723363f52a9ac29f00fe3f4aa99c25f05811ebe07f807d032603343d75503825a034c14d9502aa5f037c50f55298c12342aa8ec0f11fa9546610d80230295133607884ccaa2312841dd845aaa1b0a9c25e868caa13540c7f355078d2a3f7aa81c6971fa94b7ea818fe501d64b7c7f380750d2a10d47ef52dfaa063f9407595071faa01d421a92deaa0f0a7407594d70589540e21d93c4aa030a647ea82a729912f060858bc0a9ff1a547f254fd83a60a2c10847cd8f9a019a6f8cdf11fcd477688b8fdc989b0a0c12791dd189a4ce296bd2d71fad53ee0778fdf01da3f5421d94f0a9f301fc1469290a9ef02cc05c84a1094612947ee8fe31fce022488b8d0f02c23f52a7ac7cd042553ce05980b923b203c425084a3094a3f547ee8fe31fce058488b5193878e464aa78c69b1fc953ae7e594e7a62e3f32221c443008d539634c8fd4a9c700c4a6154db829e3f2aa6cc409018a01c2a6bc3af1fad532634c8fe6a98f1a647ef54c58d363f52a61c0df00cd52e617f8fd6a7930bec7eb4077885e01da15ec0c505420af29d0c07f27414d7634b8fe4a20b17b473491049fdb3f7c2f582851cd2500425284a31fce05847f14e698002002c73441618bd6069c25d86090bf23f447f28285025a4f2425880d31fbe03ac7a884251fda3f740b089569fdb0204250940082c317e47f28fdf01d63d4421286091fa217ac0d38df91bee05847ec8fed1f964d741758fdb257e1f3475a4fed880604b430185eb1fda0b9c95f92650efa019c0158149021a297a0b0c74902c14f262fc8fe50d0e4f22a0cc9571fb94f260d384bb0b2a168c96f535da32a17e47f2812d1a1e3f5424192df8d363f7a7f6c14f25be042c3034fe99f9647849e44f6f832605327b1c42d279d357629985371ab930465b58357163928165028c10951b45b464a4341868e0d024fecf6302a63dba4fcc9f904a6093c7f649f99fd2094483549f593f227f24f7c9a5149d27064e089ef1526048c54649ef823a047c5d149c193ea270409289eea53347ac82b5271a4e2416c23d8fdea4e311fc2398fdca48311cc98551ff897a35843048027082147d62a28efea307035c938511b907a4fdc22d5105852650027abc6d128313d4e36883211c5538464ea89dd024a26fa6b2cb631722146c5b84d0b897a104266fc6d10642375a667c487291532e63688bef86323c12506c04d1ac927461e283fc86830d040d5833a934b27445068aa0931b31ec65c835519bd260657594c3166925ee076807692c703b403a491d87fa009c5f749198032009c1fe490b92c6159c4af4909a2da47d48b24901922a4444486412d921204b430c861f121a240432e8f52921326044c6855d12f52416190830c91f749048ff48f78106021c5dc48ef84a6094481448d1868a333a465c66123051e760a8904487270b34685412d923204b41c9860f0dde007400a8133018e02fc04480830f3a23440e5875b0e1e232c48292c90e5e12644c0479d818e02fc3ce4393872604b418b4393818e03240968087010a183c548839107261c443608343018e032c2cb80c9072223fc47b891d11f6242c484835522350e4e3078a910196032406380bf0112020c0108015010e021439387290eb63844a9e8595058a194413d80bf01920b1447f891d11f62694477412d8c1e4d7409680c70192183c9ae8087010a52a41b983930d820e8c94c4f558da6197c4234f5387de33d27a7c087010a0b4c1a049b39eaa26cc7a9824f1ead26ce12882531f0926961ab808705663d3c88289b30aea2692a5ac0c9018e04b41c454af817e005403654ad810e02141bf94caa953021c0428f829f1b021c0428347067d3e0e1a2833e9eab3d547c182551f19529616282749e27197478942dd804e009416e54a38cba1782a18d2c1241a21ac3539430a943536c9605493868e098414d91d70356034aa48ccb10abe156c5544cb1955615a465847c38e321f0a957c49d09320f5422792aea88716ec012823b1ac6224c6fe5111810e02246fe48878c36221a167c35722222fea08dc2cf02360b826e1c4b91b8527fe20c9442938727fc507812513854ad6231864c8bab219495a86ab0ba9) (ReplayFast.packedGroup 6 0x9411184108e9326b407a8fd927be0bac7e8445f8d3237c2111c3fb05ce0bf47e5845701ee009401180d1093e12ec25a84af097a088c7f18fdd1fbe3f9c7e8819d01021ebc22f91a1081a104c96f8f5123c2441421b8fe488bf12bc7ef87af05fa3f2c02c849f09763f8c0ce8457096a3f7404088610efa0fec012813d0a1a10347f0842b08723f6c69b8f5087f70bf47e5845701ee00941fd849f097612d425784bd1fc63f747ef8fe7033a02043d792cf0a1a3f8422f840d086e53fa22fc3fb09763f8c17e8fcb093e06742578fdf0f5e03dc22b84b51fba0204967850d1fc212f47f384051fae1a546e38fe487f7009420482fd08261d248e5878325be3d443cf8fd108be3f5466391e1085610dc1fd8fda998f546403547b39e463f92322c431086610a48f08fe527123f6a22fc0230002117c14c86448f3f4b7c7a8874923961e0c3d982070826115c65d879f1faa02cc22f479f8826115c3cf8066997739f43cfc005041d1d2617e8fcb004a00046fc8df70e923f643cf80b9032a3f340878111082232ec3038fdf23b23f9c21995031fc932ee22f8fd5004a37e46fb84110c0e53223cfc7491fb20bf47e580f7003a04fc96f8f5123c210c421b8fdf1fca4924a62474985fa3f2c07b819b027e4b7c7a891e1086210dc7ef8fe529ee117ca6246939cd21f1a22fc2fd1f96016422b80f7004a1a4c14e829905360a5c7f38fd11fb23f4c0cd807f08be4a443d78fdf081210c42198fe50bda085410384350f663d448f08e908d2700740008cba8c8b4eec7f386090439117e972869304290fee75a8fe485fb009417e8fe71a160bf422f8fe685fb0bf41fd8fd5052e0a647e98fd10c8a1f3c3a485eb25391d2617e80d1004a1042322c1091f9a0bf41fd8fd505363f6414b8fd3064a0a647e881d501a2115c012929f046218d431b93e31fb90fee1fd8fd11fae0bfca9444cda75e01aa1fdc02507f612947ef93c326b90feea8c801707f63d4434b86991fca378c7ef43fb87f604247e6807d08ae0bf40688025082210242f5841328010fee17e80d1018604247e6810d0216009400e8199032e3f8c7ec8e011fce00046fc8df72a063f948e3841085fb007400082fd01a647641fd8fe7099a5392305cfdd0bd6445a1fdc3fb05fa1a4422fcdf71bf2042c086860682d70c8c0b543fb803a000417e80d301aa394c7ec860b1fa2016c0848fcd00fa0434085845701ee00940118df91bee1d1c3a486cf1fc606641fd8fdd094e331c3e0816b0646117c1258fd3274217ac346445f8b82342a1fdc64527c50bf63058fd108be0bf47e98e531fb204247e684bb096a12f47f18fdd1fce06642aa863707f62dfa22fc7af23b90bf67298fd908be3f5c17e8f6e88bf12d40848fcd00fa115c24f860b1fa2016c66387c1097a394c7ec80f700463f741fd824b064605ac22f43fb9fba127c03e845700b61e7c0bd92910f0218d478b83fb0aaa117e25d8fe287f7127c012801708be11741dd84711fb60fec209842f08563d4496b806a9ca7394c086810b1bf237dc3038e53004a342a729c01d0002394c06a87af01a647762578fde9ca73f9caa181091f9a01f422b81970c163f4402d91dd0f3e05ec97d885b040e0094ab18fe31ca617b47f29117081a4f0c7ee842d1fbe15549e98fda9ca71cdc1a9860b1fa2042c084845700460004856863529723f4c7298214aac7009470351dd89524772aa1c0012a861bd40a655438bd63f9c0848fcd032e0d4c3058fd100b604340858457004637e46fb86cf0b8252e47e981d5064a550c11886371fba4e84012801d0002127c25284691fbe134c6ea554380fa115c94f934f0952476c7ee54b984964c6c122460ba972558a302c6050c161b3aa94c0010299115eaa1956508ae550c01282952a523f9aab2d5430502558e011821aaa8700747e88291050a3f647ea92491fa20a4c25e8fe6a5af000496b91e0a9d7067c7b782fd1fb1539e0ce819929d53ab602b859b09461ebc430883b11323ab42389194a23712942608fdd24e23ab431b83bb223547ae0138411222e342c2068fdd1fce12ec7f1849f29fe104c21b843b085a3f847a88fdb23d6166ca0ac03319694f0e2198dd4a77712942548fdf27763f729bfc4a5052a4a4295fcfd903363f2c0cb94e6a33700040a4430385ae04341814ee18bf2445a756c7af09823f7493884a109a130fe1478c3e9ac350547eb46b39faa3f940f0c6971fcd064e07780748003064c7a880010826033c06093c2832700043598fdf019e108c20c91b11fc100063598fdf0002128caa140018d663f7c3d7800103c23f440c992df034206947a88fcd1fb201f414894008f5f037c95c4001a57217ac0c980cf1ac200042058f3507863f747ed80810f5d35860f0956d1fa100062f580cf1ac23f848cd8ead1fb6395c7f28ee100025592756c0332ac935860c9842b1fb600cc50f808123b91ebe0198a1e8d674ae4ab1937f0d663f9406780c10f5e11148cd47af83c23f4417587af0f66081c0f08fd105d6064c06693831d5a131c06e8fcf1fa63f5412f8e7a8d6707847e881a3034206947e58fcd1fb20bacab787af0d661ecc8e58005040e1e0c6b085eb257d55be06780c12716466aab6c2912ac546c67628fda9dc307847e881a71fc6109c035877d0f021eac9288fd9035e06ac7e58fcd0a1a))) (q (ReplayFast.packedGroup 6 0x4b7c7a89519003a255c2188433088a053c37a956723b505861e584af0002540c9e18fe48173000c05b8fd1050a4b7c7a895190002127c05880b9088a47847ec91b91fa605847ef8223091a3f9c8c784a91fb63f740198f3500c610cc3be8fe524ca17b494e416182c23f8c00180b71fa20a14a8c92df1ea202c405c84451fb212942508fe71fba0224700448d8002088c7f384a91fba127c00180b71fa20a14a8c92df1ea202c405c84451fb246e47e985eb253a255c932877d0c89088e0b08fe3000602dc7e882852a324b7c7a880b1017211147ec82231c01058600180b71fa20a14a8c92df1ea202c405c84451fb2000425184ab094e3f7c7f38fdd05524a1205cc49f01723f8c251938b1fbd02e6aa58fe70172000ca8c94091fb612347ef843102c248c2246d2df1ea202e400180b71fa2128420c8fdd099a445a09dc2e7003a000409d94da875326a47f140b7800602dc1538fe70752531a22dc69708663f921d4c0b7054e3f9c0018bb126b90ba62d38548816f02dc7ef8001095e034c010812d1fca18042198e60816f000c15680b7298a3f9205bc6010fa5000e7ea80031fca0ea47ef80b71fa20a643008764816f0ea47ef87af1faa02dc0008fd7091a4ff422d849f097612d425e8fcf1fc63f747f381d101024c4414982070f160ba2246cfd707523f7c3d78fd5016e000c7f292df1ea2015c0008fd300fe0a2c94e92e5040e17cc24680d3093e12ec97d8fe30f1753ac9758fca891b3f4c0448911091a3f722f9cfd300fe1ebc96f8f5100ae0a7414d8fe71fb24afc9bf448d8be617e432a8fe70c6e245222dccc71fa90ea67ea800100063f94257845b1fa20ea49fe8fd303aa10cc27383a11fce352c05b82bf1fee093424687cf253e30fca0c448d857e37e4a7e82151f9e0b9c1368fd728d60c6222dc2990c024b4a1d4c0031fca12bc2198df71bf21e2c1d08fe700024ff47e9828f1a9611c405b81d505820a6c1d48fd9090a12347ee8fdb095218dc1dd845b106a20dc97287df10b60854118835f0cf11e2e271878b09cd1f2e17382eb29b50ea66fc8df707523f5a3a4c637111502de2f580031fca535c3a48f35016e3f7c6a5918f1d460afa05bd4d7284e000c7f294d7016e3f9c2f587491e6a3f7496f8f511fa61f2c90e8fda8f9718dc26084a900661064938930b0b9a18ba3a4c4130e923f440018fe529ae02dc7f38293086610b47ef8fdb0f9600049fe8fd30bd6445c7ef8001223616640e547cb897612d47f18fdd010210b47ed84371fc2104c96f8f5129ce3ab20fbc1d10062530c0fb87cb0f092c963338b9c8e9317ac000829919ee4b4a001c12d000617ac5928fd10e9233de14c876523b92c96001812d000217b40fa8fe68d2700c43e6400399ee3f9c09692df1ea200045928fd1052634dc9fe80d31fa6000c14d807f253a3f6497292650efa358403580b11f9647840cd82eb2a961a4a6b0d2df1ea2107c2138fdb1fc25024aa592511fc52c9667b8fe7053204b40008b2483c7078c10e4d37825a00040688b25964a541a67bc12d000207d614e81f4998f0a5ca9949ad887618048be840e832711240c947658eca12f47f394ff0fa747ac109476581e20004969474980021d92359c2852a320074000878125ca01ac65d91e105ce053a266c4c12a323fb222bcfe50bf23f9a222cfcb03363fa21fdc5bb0bcd0e866b08fd51fca3f5c2228fe101e6546425983fb099a3f4c3be87d708ae3f4415383a0888b03cc2598444899b4b7c7a884b3003a000428a84cd00d605248f044cd883a3f6c2fc8e5688af00740009265253a131c2f582e702963f2c1758fd905520e8c346863519ed0fee0008d1a874300042fd8eed24aa1a347e98fcf0c6a45fa17ec3c31ec504fe33082c080073d4400180b1803a466a001d5191faa1ebc7ef80011f963f5c1d7800325924782001d5191faa0a647e8829b1fb20bac14e8fe70bda0a5c7e9929d24ca1df43e991cb0f5e3f7c058813f000601a4209841f264e3f6a15ed2191f99088e00e801f002a00840968fe50bf210cc98341e1896e46ba059d1771d921d648e8401d83c23d4411185eb07f60b9c17e8fcb08ae00943598fd105d63f647eb801d016206740ca813b1fc63f3425d83a322ee3f4c0ea821124ca1df4266401d8d663f44012801d05fa3f2c1fd82eb1fb2115c11185eb016607847a8874905ce00047eb89ad1faa0e845928fdf0f5e4e847e991771f9a01f4174940103a2104c7e782bd081126b60f08f510166088c2f58457004a54644d684bd0812104c7349400935b3f9c34b8fe51fce009434c93c31fbd1d2614d82a11faa3f4ca8c93a08d67088c1fd82e70046182430093150d6507861fd82e705fa3f2c01187491fb20bac7e881e1043610d4a808fde8e930784111801d0002101421d94fb1fca034c154829b2a110786012801729b10506062840881674ae424f83fb05ce0bf47e5801d0046000405991e12a963f9c8de8fd105d63f6415494f301a502ce0a080b3093e00942664141828253dc7ef4141804a127c07b80b905fa3f2c3be87ab028210241fd8001086210cc7f08fe50a1a3f8c3a48fd503c2137c2ca939713c6145c28f8a4c83c31df4932849f044626b47e8860903c126b611185eb07f60bf47e5800105d64a743cfcfd923723f4a3a4c2fd1f96007400087488447) (q (ReplayFast.packedGroup 6 0x2cfe329864d05461a42517cba70d39083e337820e8b9728bc29185ca945f28bc29385331a0128be516851b145d27e603f92528f971f2c4fc8fea94cf03c40e545e59456179252dd4ab1e8121c6438874e94a3196497643fb8cae0fea51ec1ef10ca481ca2885d2947716bc352928f0c9d28de9ab8f0e933b04740918aac8bf717ec84349158de21624342874a92230fbc99948718eb20edc687874c90873ebc23b8fac8f673fbc84443d98f660f645aa47d380a251bc1fe47cb811627e4834825520e51f1e1e784088f8b0a9471147c1818638f21ecd2630f660f645a347b3967e498a056c0e501591ebe3af92cc8f4719a4ab9479f8de21d3a3c5cc8f0e9d0f962e7806926be0f923b2c0fb0f45129e25391c08e8b013c02581908d670d1c11d944306e251fa322c63b10e20c9a081c103034205d2305c0e5009202a22f9c65304fa12e497e45ed985236ca29bc0452399138e32d823b068e09f2266cb7f0b662dea255c5b90c4a26720acc70102b21de445244a9893a12641e293e2891b4e9c19d445f8db61b646bc445b8db62db2222c521088a14cc29b8d4488b3022425b9234888b14842228d8488af136424e44458a4214b46a643bfa0fe41240a88fa0874335e42bc8d94865f06849b1427984f2299c526851714b50c061698ce2857b342415e901d02ae3dca15ec15502a63d9a13cc2791856291213cc52b283509a651b8a3b0a5628f2111c6bf0d9a0c3210dc6ef262e0c32109c66109c5083e30885b11085077e32f85e682f71994763413b87aa113c56240b98cb608ec32940b78cc2294205ac4a3033e2182058c2a9248d01ae24494b080c7010c72e40078946036c23b855502ce1f143e0817b0f1e11640038090803b1a2434884b90ca5001604183490009002e07382612455001605088788007118c32c8eb08003000c0788fd500020a1c7ec82831fa60a247f382851fa24f248b14001800653cc0008fd1016e3f5c17d8278800302dc7eb83a325be3d4400080051f9e074400180d5018602dc00e877d24ca083c173800b0fae02e47ea8c4d1fa608440588fcb016a45dc69d81951f99002e0028fcf03a200743be9265041e3f5c05b800301aa4b7c7a88057027621841d1800a803b00147e792df1ea200c4058800301aa031403191e123b2058c8d8400580064b7c7a8801d000a4764035877d02c63f6c0ef8207042601fc0408fd31ada3f72109d2df1ea2000c0588fcb23b2058c7ed91e101aa4baca048fe283bf000c05892df1ea200148ec806b0efa058c7ed805303be03c47ea80b71fae0e8c8f0820f05ce0efca7841dfa5be3d440b18fdb000602fc00e81cf078600a2035c0b725be3d440588fcb000a3f5c1d1800301aa015c6fc8df724ca002c430813b032a067410784c71f9a3f8c0e78fd322de0cbc19b82690e8a2dda005c07f00fa002c7e98fcd277e083a002c0b7000a0e8c7eb400581723f5405b80b5000a000c0588fcb23b206747f180b70d361a6422b845e800b000c06a80c525be3d4402b8861252249cc3be92e5000a01ac10884130bd6103a05ac0b11f96000c06a92df1ea201fc03e80b51fa63f349df923c816f000c06a92df1ea2015c0588fcb1fb2066c0ef88610efa03141118fdb016e3f4417587c70bd635ea05bc0b725be3d4410980311f9e075c00180c30435084e0588fcb1fb2066c96f8f5100ae000c06a81df10c21df41118fdb04264762111c00325be3d440b191d883bf02dc0588fcb1fb2077c7e882eb11e9077ea9a80b79fb202dc0ef8fd083c316840f04213a5be3d4400180d5018a088c03341df8006547415e807f1fa6000c8ec94f103be000c0618212857b02c47e5819b0006035496f8f5100ae21843be8301057a058c7ed4301a3b2000a15ec0b11f96066c96f8f510006035406280bf003a37e46fb8fd705ee0c040b08fcf0062287c111c4250f6505860eb9192817303c400140b781623f2c7ec819b0006035496f8f5127060b9c0588fcb1fb2066c00180d5018a4b7c7a891e123b246c401981630832287c3be800b24ca083a001c0b702c23f7c00180b11f96066c0ca819d1fb23f347f180851c02532205bc1611fbe02e400180b71fa20a1496f8f512a32088c7ed80330832287c73480810c15088e15e8fd3010e02e400180b71fa20a1496f8f512a32015c00083c304464a440408fdd096a034c1518fe7074217ac73483a98826255a1d0c0811fba12d405b8fd11cae243c2f68fe48447088c20481611fbe000c25e94c8857b05847ef80b9000602dc7e8828525be3d44a8c805700fe4e8494885eb0f02058c7ed83c304464c14a644223a5be3d4400180b71fa205847ef878102c63f6c209842b0d65058e01984192985058605c8003016e3f4414292df1ea2546402b8001095e05841d0812d01a60a8c7e9807f02c64a449d087810bd63ad469c416382c212bc00083a1025a034c15492be82c3088c22d81611fba3f9c2578001044611141d491b91fa618dc05b8fd103aa02e40018285003a4a743e7929f27ee08c419184e308e211740b182bc888b05847ee8081095e02e400180b71fa20a14a8c8001091a4e84222879e891b088c22dc5eb24b1111605c8003016e3f441429519003a00043e587c687533f640cf83a884473f9c22d800282c3445c05b8001250a000c1568fe702c20aac7ec8fd1050a) (ReplayFast.packedGroup 6 0x51637a830b061a08640a28440a53f256c4754b6196ba147c5b0529b870a034a1bec37b06fa034a7b4c3c32a25297613b8f6904f5293e52e851b0a4e293a939c61924e506be0d78bc0a52b4a0425f93f2a52312fc14e80d2895312a43e1528f8a4e146c5235021a612408499b4ce18eae3382946c9151fae3baa93cc55b16c549ce5b1855b16f5498e882925d8ab6330a92dd3170625495625f8bfca4a71a1c34280d28d1f1bd430684050d1d491e5b1923d8ad22a0a6b7c3471add274605b937500a627424f7c35b13dd44162999104a473089451d467d8cfa19fc0694eb18cfa12d4758523592ae3ac2905d25b04914826a2c8312a40349d43a64ce199c21d2a743c0c31d0d47ce06280cf03853d760b782ba9eb71d641d28c2a9087210c7ae847308fe3d6a672cce5032147ae3a795390e9947a6a4c81e923b92416169837f2a0a4c5c48251e3844e199caa0946723c93f5e1c28fd6a3c31bac670949ca3bb51a480f51d9855a407a3a9c169071a1d4a681c34f1a050ac61588276a2433aa489042dd85ba1f1a8e0c6cd0f8d13163ab84c483d7338c52881eaa37b28f444251b18cc2474a8aac0a526ea2b148018190a28b0e6411282ad25513cfe1aa839a8543092c93682a10e99373e3308f3e968b481c1598dce96832d042ad8b449a071984052827c973b371c8ca8b9c99fb340c67e855b19f5340e2ae85671a0542a68aa91450aaa42a268bc23b29ba02e2686cd170a3634328cdc88523c9303e34b8398981b303c28d8c0ca31f19ec70a517da76a554c8f2417b844a05ea8bcc67b23a145de32d8730a2e7170433d864f0e4e47428b7c65d0939458e0d081830385456619b924c9eb303c4a134c61842e31825e0cbc10291210e4218f5882b3149c0ac511b8c324e72882c12324f143e608e920aa11b26cc66581550f95422633391e4a0e749943be8e7c99ef185467b4f3190ca4b0223ac4751e61336e1aa8cdb22c941a637c832099ef1b643338cf69cd30b2c734501f869e0294330827ea0030d3c32f946a9feb1d5caa64ff18a8e447a7f7c5b12a453fb6333869c86731b3c19c91f286f30de44384feb8542143a7f4d53707313f9e85c870d21813f964ab8f169fc70fbca514fe18cce18e631c869c9fbf16fc0eb85e29fbb11dc4474fdb810a50a25a5cb4b0c324f6a5a5d3d916950fe61fe83f90cba4e3a7ecc3c3085e0502246c07b01023fd2180c301091a48627e9c3470675320e36d8c82888b01fc03d8081200109e62228278964b19bc592458f9fa6163a7ebc7571a3d044e36481128f673fbc3d98ff108fe42327eac66108ad3f4e2cb87570e993f4628d852b16dd3f3e03f808121f13f3634b90fc96772b8c1598b3a820f041c9d14fcb834e16b2670c75727ce33842d6412fa74604bc2f3463b8dfa22744398cf7049e18ea7b9c6d923d13dbe05c84b91ac53da602582029ec70754145822e8f3b1e747ce4f5180ce36e401780009e6b0d1c11d8bb8891b12341a14dd189723742791c087281922b603e88ac9e2300c465a4daf8a1a352a6c0cd811b5d18e623986389da30dcc640c345067531e68b6917328c931a66348ed12a8130b69b78312943355ec5804a11985a146c6134a0f941e31e450c851b142131e628e85331901283e5078c6d0a4e31e2477c8ef000130ae3a68d0f0e9d2ec66158bb09e1b08ec7634f09a91250aa764c0a50cc251ea254c7290cf6347c6c384a901a533660af8cd89d5b4fac1f786308953027439784a89d2306b49264e698dba482a730c67b1d613976312938e9b530d5c4f74cd99b520e6a612c3ef07f52afe2d6856f11f52a7e7b48155203d2936041827493df0e6c98c8b88934b26944f78abf023a309a505d28d1035170e0d185c2940333b466c49c5a6d6271450049cf8826019a2e1d22f038504960928a9f023e04746124125949a273c0928a0a8227044c2e1432986aa0ca272bc61908a939562b48a849ca71b2c16b8cd89c8b111c24e49c59c8a2aa409189c49c8b049408e8a1a851b0a4414690ce8a1f1b0435c86c70d9a55aa277c4ef0af6143a641c6dd0dae320a6d5cc291b552e762e08b9c99c303cc6704d3b94a234ea45bc611116d38f61a3933a9c47069c72a4df98cba3c320f5c5cd03d502562e680949af303346bc4df788e654426f8c42529c5378e304950c91d749744754dc78b824d6a6dec71b22b136ee06b91789b7300b494a4cbf897232fa6d9c1531e1133ce0108cf28dcb1be43724d958eb650f248ac7571229182e0c5860a8207060c0814d858cae39120d4c1a9247135ee38d8719097a476c788800e90f30d2443c4bc385ae2f0a682c34b1a090dae0cb836a9af30ddcaa84cf3802a33ca372c6d70dc9218e2e58862989f0b54a744097812e50ca1d8c3b1189d35b64ab9327093135863268653097a502a6a6c04f2401352e0ca92089a8b0a8c3248ed6854b197426c83ef0929088615282209a030d546804d3b9a7608f2177c80105dd34ee33092ec82b304f40ac48718eb221c269cc661067251f4a984d379af61132684c6272535340616891f699ef478c37e4ce38cc23bca670c4b30161323e1c292f4989b0fdc1fe804d093130ae334866f1b712ec66dd86671b792e9e3e792b1266a02f25cec67b1d62195432d896c94bb353c2998a5c916f16c49a188b727552d1e3348ce12581)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc0f8868f24e6516c2fb4117822e0bca0f8c1f10c3217a2179c7ff027a47dc17981d1052208443e787670b6e13c43b945e98df22d8c7a3874313c915d65238569139515063348c7883e31a3c0f885e903e22d82163c6f10d0d07c634782c728b616e42ba86dd035e183c2a081bf0dfe229c41081f103d24e1463889e78ace276c3a18aee83e34dcca5f81f0858f3f44969874313cd09be13782c699df534456a45758aea3f4430a8e548aeb1a3c2ba945b25bd31c656a8c5da76a2cb2343c6870c1915d630c92468a3f15d4295851f18d930b630c8a34973b51d46c04b77a9822856693855d1aa5175e2eb8c728aeb28542998c7087430e842ba9448954b2a94632856b154d2a962b4856715492ca695f827695ef1b5c39d4aed8da619743e142e38ab60b8a519c35b1e7121c6637855d18c907c60f88af08e8b089c48447438dba0b2c0918533250514e629c852f148d175e2ad8c868adb08a43a544ab8ace15745e544a9869e405a1c3d5712b025332186cd0b1c0e1d2a111c3ed294506be93981af095612a41118b490da61c64379830d096209cc3ab9017069e4b7a139c65f0da60fbc3e182731fa9088e254830d035e088c1c3838506ea12ac379871924e61b4c37c812d0b7224542b685d70e8a516c3a147458c1e16e432f85e1025a034c3698a39060a0f1c73393e31b0e3c6a2b6c6f30e3204b490b81fd156e075c19093a889532d8493984a915da516c2b645d78c1e197c1bf8e6112ae516c5ce44a9a4e617a451981af04460dd41a984ab03d245ac594430d835e088c1ba8353095607a4307801b00a601141868b4925a64a7c2eb851522d50c360d78223070a04b425592730c1e014c2dc94a31a4624543a14223895606bc379871924e61b4c37c812d0c1e088c5a4830d09521d5c3a684b10cbe33b47298a630616474c19044b198b2485c0fe84fb238512a61118b60861b06bc379801b16c2381c9f34223895606bc379871924e61b4c09685b904461d5c48a8fd714ae1d341868af7096212a43a1ceeb25bd12c662c921709f6297a186c1af0de6088c3ab874d0cf6295c7eb92730b7212ac3078019002e07ec02982450bc2528c180872f0e8a4b7a111d2730b7212ac0d786f30e321b4c37c812d0c1e1514258822315ee17843a1832110e233b45bb9191232604341864b77a4e604b43078e5319dd21c60fe8c5d042e0c2a3a1c60f0b7204b457b85e10de61c64369928127e61d0c676834b10e22ddc77c8e53060647fc9ea4b778da6399c17b8a388e8731640fe8c5d0e852bde37987270cbe1d3c62c921703fa2adc3a1c2171859088e2dc86f30e321b4c096860f28b6528c51c83ed042e297c0fe8029021a088c8d88320896349cc2dc81af0de604b4307801b00a601142f087270e9e1d3468f8685081212c4226456daa922bda254c915095112ae25592731692183c2b644aba4e61b4c2dc812d25ae12ac0d787190c1e34cc1f58a5f271e1974397938509f646cc088874325bd28e62dc83c32a2928de37992010e9a0a9c18946e58ebe46020d7d2730c1e06bc5a492d31fa2279c29981230dca512c0f4856c8bcb4c8c2f2456d9222185426bcb650ace2d5a0d7c54124e6135c0d7865f18b2485c390856d09f646424efc9dd0ad226fa2b6d27305a6135c347945b03d21ab458d8a370ad906be0d785418a822d7429389dc8a83146c29989de835f135c939868f2116014c369812d07d62adc30785410df206bc1908a3905da211c21588389473422c1f580530b721b4c62c81fd18c235ec27d8606835f135c939868f2116014c09681af254e07f4176814724e6422c09683eb156e516c2dc86f50a821b4c52f89f3021a0c345bb82bd147227725bbc1a50b521cc44238ef3069e2ddc0e1430f93ba156c4f041af825a422c1f58053156e16e437a86d30c1e3f7c630830b061e35ec0d74ab18ad229fa347c61f1681135e93985b90dea150436986f9025a183c9c78d330e42135c19092d709560fac55b83a3037207045e093d50432101406944d7a4e6183c699938f0cba1cbc39085b9270a4fac37a85410da604b467e84ab07d6297c55b868f254e46cc5e18111021a08643a194e104462ac428a81a50dee135c90a8f2895634b3436b93dd15622c6c53e8d110d5933f667e9272a5db159c5a752df95622d342b58a7c8d1f1bd410b8c610d1e0aa418552d7a4e6183c9c78cfd8cba187c67e4b298c3e2ca22a0c54116c139ee0138e7a9403197c50052d38c2a2bea4f3c61513cd4a7e30a8b369fa318545b24e7b804a006c90b865f1df12e1e14c8e7a96c318545c3856116c92d2630f8b4894673f445b04541a4e615042f4d45b1a451506939860f0b724a7c32f85e10a820fb467745418df21504294860f24e64a7c32f85e9107216e49c281fb19da1bd4369812d0052297c4f9810d14660c841a592cf87661cc294fd29f24e61974677c61f19dd4a7e939860f271e16e42f080530dea07f490b929ea59b2dac2b48a8aa53f3f7ca8a5133a53e003a77cc12d0c1e4a9c77c85e09467163415e8a33226532ce657851f19654b2688b8496a57f525413d45e98a6e011c2f4528f9a8e156c6bb4a578de60e1c2c5874e946b4a3c51a8d469493295c6a485271491295e299851b14ad364e11181e29b0336046c94d5d9aba279295cc55b0ace2d42220d4df15e9) (ReplayFast.packedGroup 6 0x278c8e28690948b119472443a1874236942b88d8e944f0e846d845ed985217b46d585711b2115263198b4b0a911e763ce907c940f0f6c1ee8bc493931c8438d800f268e27224edc4651bf915262a48a068ecf41943b38fc4884315547de441b944e276c213841b08423eba517d27125324152513c9db144e107420a8fc2944f3ed4211914a943f00941fe49db93b6287c20b84191f89287e7df841f22b5283e98b8308940f14a489a45fb853e17ec7634a03a1ba055483749edaa5e287c06b900893d3255c2fc8f1693cf0a8c121401d93c6465c00e85c72389278e327865101121eea4edd151228e10947d849d794e215a456a49cda06e0544838491d8bbe2472129d0b11ff6094c86749c9893a4fea2fec5fd0f8d271e12f943e937f03442c7499da6f6071246bcf911f8e18dc7dd48919f1e3edc31b8fac8f23362c6d0857b1b6d1de63348a2e8edb37fc918949c8e8b0a7434646759f9637222f8cbb50ab62eca2bacaa10ad2309a2acca810ab629f22a8caad0abe335a1ebc86510e64b045a983d68a83407c9549375016e07640438053078a412c43c94708a672ea42b08bac8a474c2462544fd80364f8a134c56904d1056e2d9920d02b622f227ccbd70a362f8227bcc0d0a5e148c60c44f58d0e2e8a1ded2db1d3e09fa1afcc010ac2300a134c55b155d077e32e938d2665045e1af943681fb4a9c0ef401380264c4c08b4013822e1be450786dd03e21bf444e9207022e004c28288d51449004e4ee8013022e07c407e85330a4e2f2436e820b8dfa229c41093b4823712ac5e240fd822e14cc59640138416045c0f88269144a1b7437e889d240e0b2c96188d503d2004c504865f144e1be44e389c91cba13f451089cc80271b7437e889d240e2354961803b11361ffc165909510e616cc76a920d03da03f42b48891023615ac2af83bd0eda004c27c882f0a460f82134c20b022e07c429385330dba306455982cb21f1082e08b8a2503e2045c10584f50dba1bf444e920711aa05f4165949911361ffc84a80fd0a821b4c134834f0cbe13da2a0c505148d03f601d86fd113a21cc2d98ed5241a07b444880fd077a1e446df426984d2280c2958a0684d31b7437e88a71042227490386f911aa47a413485050ac6291227bc7c322e213da27ac1170a66149c5ae420b89ea045e08b8b15022e27a408b8afd03e21b7437d889d240e51b45b38117822e2c242ad8b0c822f082c08b81f10dba1bec44e89bf13a9082e08b81f10dba1bec44e920711ae07ca08bc11703e2082c2a8854103e21b7437d88a710424ed44e945418cbe0d3c2a086d30dba1bec4538821113a481c4f687c313c6158c4ed91e913a915464ec820b8ab21544105811703e21b7437d88a71042227440292070aea15045788b0113ae1d5ca8789e68aeb51b463845598aa2150410581170da607c436e86fb113a481c1a7865f0f862daca368b008aa307c436e86fb113a481c4ce420b8b3e07c436e86fb114e208444e8805240e154410591e91a4515460f886dd0df6227490386751659056680f8f591a05045e08b855102b215d22a8c1f1022e1b7437d889d240e1de40f9ca730ad22bc208bc11713ca045c0acc1f10dba1bec44e920716c651b457c411783e607c436e86fb113a20149038559022e056404a8744822f1b7437d889d10e63b5443292c1117a226c3ff8805240e1ab41ec85f10aa2104c08b455993ca27542f889dc841708f43a241598dba1bec4538821113a21cc90391e904162be208bc159022d07ce0f881f285e718b489a41f38dba1bec44e88650ab2228c3bb88731136276447e8b3515d616cc45e92c1041607cc5958fe105e526fe90388d7137e289e6cc89dc91af235ca368a7c8e8b1d144eb946d15aa4eb458e49d795924eb4574474593ae1d144e9499d965a2764a368aea914b4dd462a80b68ef317c44ee88d714f91dbe4ce89d88ab32cd44c088bc85e716cc3ff86dd0596156484a82f3165d19d62b08c0928da289a2f8d16d11361b7416589ca8aa3526c01f8ed50b661b7416588d503da156484a83bd01fa1dbc3b687df09f2153c2a883d71d9e0ca41479338841b1f04735420b98fe16cca50815b83d20f543364159827a45b444d87ff1a0222943bc88a30eee21b436e85b5041a42247b986671fda17c410593390fb605640ad8781005e530a106c5b50cea083208bc89d240e226ca4c811711a905b60a5814d021605b2277c6e109dd27fe20989fe98c3088c78945c58b8a3182657c1ab22b1320e1a38d1698f303cc7114a578eae295a111c5bd0445123603e848c8be70ccc7f541898e461c8413f818904f90c562f9864e84370c5410d4b6180ae35fa198c3311a710f9601883e4927f1d6c49f4b198106524a3b2c1570ec92bbe1428cba800f066400349ff884a27fa527c65716310f4632d83d08a6b54ec29a411780761ffc1659095022d19b6681866d158928763ab86869437286c28d85331439286e50d8527195d28ce8a391090d32454a27bcc830df2293c5079313146613da342c3c725c10de6342837880ab028402a49cb8b66483427f87728ecf054484947419a1a148c2978d4e8d1f31bc2af8aa689e71a1c37e42f389e60bca343c8a71042228c3bb82b31fe647922f4c2b3266d16de1ab943689e3533c2b0874087070e0c1c091ec83e306bc30a81f11626)) (q (ReplayFast.packedGroup 6 0x17342bf431b8c3a4e72179c35f000a004c32c85590e361be42e682f3069e02943a9815906f23d5c465831f0896136422b92b307e24fc4991831a86f31564002801305e605641a78753014a0d7c2e685a727e20b6c9ba80b7264652ec1f8846306370de467242f38df2001418f82bf06be004c2ac85cd25160c6c22584d9036e06f4269922905e5134e33e86a088971be42e686330c3244d218dc35f000a004c37c8559089618642a385a10b520c7c2cc865908e21c6c209831b1e0a44bc89c8aad2766128c47b818d244e32d47d3431b8b4216a418f85990cb211c438d843f08ae0c6c9d9444b8df2213c1af40038cfa000a18dc4131df63c0478284a3087e112c18d94151bad0e1e58a864c86bf186400280130ab217341af815927e202941a79323032233940b78a671e690de611d8f3511d6492429a435f870e4e742cf40058c320012168d4772431028e22c8c02800b1564691834d0df2173432880050eb20d7c33091b124fe053c35c837705a2028a1bbc759069a0dcc7a58d9b2a4a49543a640a3869a1d64330814f24fe3d6c95480a3203d0d7e2ac85cd1a46001432888c10df20c742a4834d05e206ec0da8545226a18b4378837706f23d6c26986a0800b15641a68d2305e206d400286510df21734168831d0a920d7c15c82bb09a612d405b44f18c5a3c121afc2f10b9a4aa480f93f105b6076401483f11d910b461a682f1036a0c742a482a105720aec2698463016d0a8633080a52552407c11c823504060fc465e411796023cd2002c0050ca2156411e839506be0b44150863b173e045c29942d18df228bc4fa851f2a7e0b44ab4435f8ab208f457e8c9b273a27ec5e99105176d0a861508561126a2f5a0a7c6bb2889001632885591a460d3437c85cd0e3619641af831d05e215240a786b50b8e17241cf887907e200120a7c6f9063a06ec0da86590e3613c42c9864b210e18b47829139124a0e7c529814f2781192e33e859286bf19441af85c117e100162e485c70d96196464080050c96126a460c6f913ea4e74a9f45938cb246d43269007192513c632c859325e24ad21afc6511a4630041af8adb118213c25f8cbf118034e741c34bf195b652dc60084f08ca306fc2ac43839866309a16dc027288d0a865f88c3a829f3aa40a782db1bcd028e0ec82a0813b19641a3823b09c6028c04e88eb010654c429a8a2707061a04231865096330d1c11d885d09c623ac04180a32a6214d43718b188fbf1f7c7b14c2181460ff21c8c23b07212a1e5b38569150d2e7e5c4889d10ca22f42d988a30eee21cc5cf86691bda1f9c0f68c850d3918ee5c4889d10ca2fac57e85b3117a1b5c334863a86df08ec6b88f6f23160dba460cb89113a2014460933f0cca08948da4c01984242046004ec78476385433f83909d5b07a422a4e9f8d0e2f92733c2d31ca539863ab8a570de61a043a592f50b124a6a729cd7124062172722c353055a1dd2711c5c114bd37f6a30835724712f868c78be0949708945254db18d02358a5d2c6871749291e0d78a4697e34e745f8408d83de02347fc457f8afe28d49ce8a24948b0d3c8aa48eb8b8e2912440c719231a003c1b488eb260222020a2c2d702890de6378837886734c0c19c49c582fa27126d5c2d51ca50cc6042833087cb107c1f24b1981ce2c62503ca0725a1369611d8e3d290d368e33d8ff49b4315a45b54ac18ace2b026ccc6dd18f52c0611d8c831f0635bc25c8f5c8c7319a431c4935a73a309a492cae517264e7458043b7869a0c741db4923926a248c1ab89249b230d249124d8f85a6496c19e4d878ace33ba6c0c321226935fe06892109af7085c189412f93e604ba691d2df037e348a6acc6f5048e482c06891c09a731b4c2f186c30e611ec63d8936f0611349e9f98a5703821a02255c4ab15a50c561a3823b0629347e14983c085170a2c4544d178bf234468ca8f169a1b482498d4d01a4d23cda67ecc1116592f761ef8bdc876306741d84c298cba30a266bc4d70b622dda65ec4d3093926fe1838193092d23de0e68cbc8ea702fc06482c511ed0e360438083017e0324a52416982d2091c1c68753019a26fa65ec72f060e3912263c4c719774a847b14cb3a572316a649c46301a51a0ea1c863083bf0fb40ef46818d061a040694c7f85a24f32638cb1d0ab62c7a137c04b04dd316e5a68ac18aba2d7a1bbc75906ee347a089c6cb022527a631289e889db13b42758ac098ab3ab41fd45fb8cae087c2fd8fde8ab315642af856916bd2f863ab867b279645e47fa823517c11f163e28dc698530f1c2f34c0d897634da604c0bf00e1300e25c874a97c3162c1c44bc5834a1d3a5d6c64f0ca2171c2334b5383621d3a59fc8ef204d0f1e1e393bc941f283c19e4b15897e2cfa574c66f23c90f5e34e84c107ad2af688b84948f8b170433d86f112da45cc32787c52a4d291e30a8c92945f32cc28d852b1979210e32c87c287230cec51383908f6728bc42181510f65289e19d81ab23ad26ce3e581511365288e0ab8f9c8c83172432049e398aa1262320c7bb0c82021c4f146e381a251e2323c0c3018a1a42320c6890f76191c32080c9148d0bbe371873b05de22d21d0c3a1144d15466ac855f157909a61348550931b2634511835706b6311a559c4d90cb21272557c75b0e252ab638d8c5a95434cf46d14a478b8e) (q (ReplayFast.packedGroup 6 0x1c740c441e7819602941a7865f0da6079c26a85ab24c230d20f3c0a50cbe126425a865f1d81032e001885101964f8c001865f004a006c1f6920f039603340998a44831304cc67240cb816e03cc1b84003814a0d3c00180cb03ce06240fd85df158a4dd425681bb036a0aec06992a904660b440c883a7004a04ca1d3c0030312079c2ef8ec884bf1c74a2e921a8313029480f834f0cbe1b4c73186c50d761b0c363818918720e1c0118a2b0321079e0658003014a0d3c32f8ced04461eec0f380171a0a34e41d388788197022405f80cb037e0dc20f3c6d30cbe06d40f392a91cc60aec25a836883cf06ec0528223037e07ec67680030cbe097c0f380d127c60dc605b8ac507de139a0f3c6d308a2079c1cf887880071b4c8d880a5069e197c38d8aad22220dc40018e63037606d4954823501a6118c95989f51e2d0dc638d865f0da6398c0dd81b5203e4aa42ef8235158a4a149ba4003a8b6444411181bb036a000c204434186e20d022c6c1e910424772288c511022a4c343fa92072596206c8a28dea8a2302941a78cd9032112e61ab80a517f6206c9038805261a518c6cb4331869635c411d8d6f190638f447586c1067e462c25c924b232e0cc2265c34b0cb608ec6b78c831c7a507c25c8647232e2ca2200ccc7076d0ece36985ee87431b84334950a870f1b4c2f387210d9d0d960918400824b2824050812486c714fc6ca84d918190a4636c8fef0c2509064d9821b8b3e2cfa0bac07f1c51023604686570b76234410d8d2302ea1a0c9f541759a461c6c54e8241011a0d1432b86d30e6208fca26949726a607f4029849b200630ea046c08d035e0d14468944d06da086c31681ff1a4619640ba8e9721922ab43d787591a0206bc36a86fd0b1a2274866886507423d0455041759a46086c468862d068a2a7412082d3109e0db40ba8aad05220ecc1844291a62e525a0bac08d1a4606bc1a28a9d04820b4c468884f06da0b9c3588f151d6e0c4c148817510224b949d84175835e0db478a86b50cb22a7411f949706460e54173836306ca067c3998f4928b20e1c0dd8458811b2344a26821b011a1b4c914862d015f07fc9108e96811b0d1454e824105a62344427871b126a4b3c1b688d1068a2a7412082d3109e24d46b986f3292e513410d86570cb2132c0d0862d245205d400b80af03fe2a245c88ae315fe02345ad44cb843606fc0ff862d2452132c2c685ed219a144445b8a18926b0db41a282d3141d234654e823f05a62344a4b89350342034c0018d22926b06ec0e08ab481df006c07781470e321c741e59233001d03be38c871d25b601c406280ef242627220efc6f903be32ca3dec34d0da61c643ac87bc8a6b19944e9436fa3f24c321a0c5bb1ab61b4c1a3823b1ac602e44ed85352a62370c78e836f06823b1c4b383d687f71bb449a43158cbe16ec18a83fa8ed316e431186ed2a2a1da45684d73868a34026b6c3711b4935063698ef28723134c1c84d0185a634046c74d3d947a466a68cc65f0da6474a5e6c6f50b72088ca5183f52a2a2f341fc4cbd83e237b2492c92516691afe36686bf1af5326e48a8a571fae034a604c0151811324e1a3823b1c3532160fd81f90051320607c93b698f30c5c377832098c30a149d84c3b8e4e12725d3c1d1174e50b2619c23d048d30b60028012973b020c044849895432a845ce8d8c94970d1c3ac8373022e369251dc6ab149628ea339c65d28710e461a3871d0da616ec786823b1ab623ac29a953105523c741a0839112ce19ca613c75f1e050b7616e8408984707c437e4c038bf248c2600c4a108e6226219ac33523512fc641193d295432e745504bb7834a069ca0e430d879e0c32593c5ad0976556a138c271057d29965328b26973f40ec7c8815120e92d1e56b82b3165d084e33d923481eb0afc72c80f504252a7e068939a9483290454f815702a63dd258ad32f14cd084e0688212943f005c50f4b0fa5c6119a580cb0f027a2dba56dc85128ad2abe14d87b894c731e46704a53960a04f45974a4d8dde2aba517cdff24621d2a4fdc7290322068488c49f589661a424ecc69b226115fe35f857e93a706bc8ba49bb810e4f844dd49358c461c42492c2b315b923de0df827891df274c15989d88997132c6db48c19846298c3dc484fa4d2308c19d47bb99da00a40fd8c608b7f197c2df81f90bcd1d5696d849689d319bc36f856f09d1132e2658dac8af31b443aa44cba90634f46c58db5099615e4a8f47558e321d5446547538dde1d6c388473da22e496490e84948bdf1c6c32b86e48b6b16d42f746c98cd22d9a0f1c21d1a32078a00eccad00391a862af8a7c8ca355e439e464d8b6619a4443413b968e04ec828464b9a06407c1ea82971cb24dd231dc6df0dc22dca2e3c6ef0da2364c184459f800223bc12a903888af115c4e94593978247bc0a4421b85a60db410d94968aff1b2436693a888cb1194562454985a635c2299c9571ada126a28fcd4107be35ca269c2d306fe35c222bc1ef13a9112e33e860c87af1c6c711437981de127211bc23726a90d7e38d917685e719a41eb42a1810e2932050c005002619642ac871b0df217341af82f3069e028426c86330c3232e42d540a182b20d3c3a9865926ea02dc050846308ca4fc43dd8659297606dc7758cad05410286050943485e70bcc2e68c2d05e6) (ReplayFast.packedGroup 6 0x65c14682630e61065e86a80db00f621840cd8197074d02d671990d503323e1c02b80db00f6024c05a817d19221e24160938105020a5c430819b032e41bc84d810906023aa205ace3321aa06647c3805708fe036c03d8093051220ec160828110c202d40cd819721be41bc771909a851322642cc899c83cb43540428087011252a484d90cf092e0c944af40ed80863e1c8698ffb01da11fc3c68835111e036434c824d04a242c487190cf03b23514151824521b218d4a8840ed8b3a3e1a021cffb08fe00e40768015008a010c858903303ca43842e780bf0512434c06c87c90f1a004470f428988fe00e40cc8289105210e41f3850721b90a2623f80db0f1a20fc64884d102fa05fc2cc832f21350796049843b00e9066625284a321c6343c86f40ed812601b206ac3071ff502fe03a8093817e437c18880c50182030c73580f11ff6434c144903301da1efc049824d04a20ce4867909b03320794121817f01f63322049c0ed0f1a030406180c51cd63fec0758f87005a03cc86d80d51d123f7404990d721b20cce23892f681db0a2481980c1018603147358ffb01d63e1c18880ed0f0236ec0a8810520dd0a2605f90df0206426c0cc8311077a076c06080c3018a39ac7fd807b01d63e1c01680f121a603cc86d80bf21be128c0768db913da1dfc143828905064ac486a90e3219e17cc19982430c9209347ee90d8877b030406180c51cd63fec03d80eb1f0e00b407890d301e6436c05f90df094603b406a90b11b7227b412a877f05120a0c95890e3219e3f74049851121b108069a08e88820b042c9b040bf86221b2c36080c501823a9475380eb1f0e041486b80bf1782280c26185a10a8a150c21f8a90817f041486b80bf018a030c91b90d3018239ac7fd80eb1f0e03cc86d820108e211dc8f890d8840303b41004105817e0314061923721a603047358ffb01d63e1c18886c10d9a03b407990db01aa3a94753847f077a426c2078e4f230605fc1268255206642c4082804f1a9a33141dc85cd26d9103e06080eb1f0e0c4436586c11d4a3a9c5e0840f14050ef606080c3018a39ac7fd80f321b611fc05f923721a603ac7c3831101da0ce48c183bd081f16848ea43bda1ba0ef4501433986221b2c36086cd01863a9412682510672433a1dec1571d5240cc1698e8c862316340758f8708c6437406083bd0622435c2d580bf018a103c061923721a603ac7c380ed01e6436c6dd91830efa093412a8251104642c486786991dae438c31a86491bee4362188c5ab017e031420780c3246e434c0758f8701da0c44100d183049a095412890b1219e014c10085df0b7d0ef6501815707790c460758f8708c643745018157062240ca2d5c471081e03cc86d847721b211fc8f890d686230304188459f8d36434a231c59f081e03cc86d8ea71d4a03142d584370bfa37fa207c0f321b603147528ea721be118c2cd90dd01e2434c2df84370bfa103a2dfc0f321b616ae34d90e08b3b1e046dc458fa6d241ba288c47108fe37441e290d688c7437c231858f21b214442cf458f81e6436c251858f107e20f43c093f7256216742cfc0f121a5167607680f321b60a1c14190d5219e03947fd859d21ae36e47ec8f868b3b4f4c648855502fa32bc84d458f81da03cc86d80d509a211dc2398ffb21ae039c869828908c9118e231858d81ca3fea288c0f321b61a6434d90e31dc24382231c0f321b6437c25180ed01aa01ec231906f00b20674430883b09a211c423b84a7a32a4362231c0f321b6437c25180d501d63e1c02b8463115a4c5c84d44658d36438c17e90e088c700b407680d51d0503b607990db018a104c07690dd082a4c9486b40ed81e6436c06280ed21c2105c23140ed8826300c06290e301da118e76290d681db03cc86d84191f0e03b4228c69921a50fb62ef8dd887a3460c06c824d04a242c46a290ce877b0c4481943a7a1364c5c83743879c8238fc398413b8b66029495784c102750dc60f493ea86d3184469e4355a42e316427d4327a40e206c9da42d18dce0d6c337951a844f089c33483270c8a202c35288b91e7109ee0c882251db9079e22a81e704f50aee166870128aa1634453427b8cee1674998426786aa1442130c5d30ba207a4325422b8b7e33b43148d2483f72edc0e541e783d247620c4c1ff057e430a065c6ed0a8d01ce376870e80e329f4578811d13b901ae8dc8f230b1d00de2118cb4801f1b0c6ad80030cbe003c9c285e107de00dc98e848f25b6203c419869b0fa100de391803700e225ec061845104f500de38d91db2265003e38d800f006e177c1338072806f1c7438d800f2842000c39186c70d861aec36284710cbe09341c383ef07da0ef43ec87ed0fde016c035827f0fba256c01b84831aa246fc419894b0332347a035c48f04c220cc4078699279e252a007c6c31ab61c8c38d80030cbe003c13e91890f2e01ac1b4400f8e36177c0078073a3b63a8a007c5df0e32000c238824d263a032c115894d231a003c40987d90fe6205442c92dd12620eec25380730fde20dc31b87de8197197c2ef92c50929000e06581890006079c9ba8d8508662b6a0f3c0cb0006062442881e707de10220f3c3ed08c9062606591110da60d3c556871b0006029432f87c30b560f4495982351dd5032e052834f0cbe1b4c06581e7004e009400d88a50b56)))) (q (q (ReplayFast.packedGroup 6 0x22c7fd844f02e6436c0e690dd007240cc071848921ae141c53e41c982e6436c86e817d089e073401c90330b36128c00381c920de14342af83b0839b3e1c06f80be82e7022c7fd848725be022c0c28ffa8117022c227817321be19ac0e6408b8796461409b84b50116437401c903321b600d40be817f21360724837895703ca437c8ca91db156646ba0f2c0db0946143419241cd807240cc0c0803483933b8c8db8f29235905ce7c380d7017d04a686e80392066121c6678957085210cc21a90d721c236147c3850701ba434c13790b10b9e2d8a05fd0dd21b2022401c90331f0e00bc02b8007012604a486d84230b36128c032877d0f061e1c3d5883110a621046d984d120de11c40e4817321ae141c29d948b017e445c31a844d0bd617e40d190e301a60a04856858100c6263c43041c9896a43620b9d0dd0252436c2cd8f870846128c0038039206600bc032878710820ccc26841659f0e437486d8423007240cc003802f00ca1df43d58db320de068c0b281e4825343747c38093095a04a427284ad007240cc017800701263a947538471090e120c2428ffb21ae107403282890efa1dfc0be817f101a1eac958909b1b663f6c0e4906f05020e54731839f02e6434c86a832307a2067c1b3873721c504a686e803920663e1c003919509b2120c86b841d0a0e28b201ac039206600d40038129039a0ea41d38f87112e093414484712916094c02982050bba0cbc869825126a2433a197c657012633fa129c24d0116024c197922b04a50e9e09b8128839b07340948007007240cc01a90db21ba436423b83a7026e3e1a1d3c4230511073686d80db007240cc01a8007039a3e1c1d390d9188a47221d3c339025107360e68129a1b600e48198035000e435c648878d0f4a0d74284812886bb00e481980f901f60e9a19cc42b12ad0cbe7c390b1000e1d8c869432580f600e48198007012603e40ce91a105023f6a0fac0392066426c0bf8f8701ae001c04990d71c9e1d9486d90dd095a04fe2d384e48123124c1fb40638126018c03b806321b60f0c048951321c6102406880931d4a3a9c34c90d303ea32cc09f853283eb469c73182c48123436c7c380df007240cc0178007082610b4215806521c21df43d5809102cb04b4049869b0d2a434c0fa90e28123437401c9033034e437c6d981a320dd018e2cc90db000e435c0b28091064a3e1c0dc90d912ae10dc87090db0d36018c8694325819e024caab409182ca435c2cc90db0126168486f84a301223e1c188c43900e90246003809327f206e43c390d9108202244ab9117113210dc23890e10122522a180c1af13d506e69fc92571801059e04084a108e646620b2c0392066435c86e8507000e2772048c6950cfa438a031c1b9265d00e6098803903163fea01cd32d0072435c0be8651030606dc0df909b0b1e001c0ca80630b46169c86f90dd1b5e1eb492f91fb0aaa461c86c40639f0e035c02b807b21b6018c87081650122128486c842d12ad059686d8f8701ae001c3c4877d239236ec1d490d88123065400387ab02862184444816505020d74173832307124352031c02d000e1094144847108ee43644598196807300e406b932d1f0d00e6328809300724374031817d000e024207fc4af0fed02467c38e4f0b4e436a01cc58f0602143486f818309760f5404586511d4a00e42a6818d0b46210c8ed84968073426c07f8195007205f424080910f12050c0b391950aa64362180c03902fa0c043c7809108e211ec2534301800e472c6a5818321350a266dd80d71c99091e7c3800700d1079621690e0817f001c9fc87871082300405f41c58b36477c86f40f78c22185453640bf92ae436205ad3f908e60eec841877e800f02fc7c380b5000e436c2d3809301ee12bc27340f7800e10c486d40bf800e436c021c435017d001e0038307000e010c2c2903281db0a345fc40439f0e010c86b815102ae41bc86e9361004a031c21b90e101da342c0cb40ed9f0e054483781a302ae43740a6804321ae0414063843721c23a94753857f0c0e065a063c4191681010e0038ea51d4e0f0c2c2903302a2055c83790dd03460414215814d0afe544c90e90e3238e1a5487040079ff6001c0d0909b008603dc8378f8702a240cc07f81a521aa03b4063819900b2036c098817d036a39b47ac90ce8087010c86b8137812601da003c0f720de010c86b800721ba280c0a98f87206610bc95d40078086435c07680f720de01647fd80db01263a9475381cd1f0e054481980511c66435409b81c314ce458c0be818d0b4216a484d873121be03fc25180071cda436486783c50c860a5c131953d048d04de02190d701ee41bc0e68f8702a240cc02881c5037e04da0e2c0ed076a03dc8378ea50126010c86b81cd1f0e05448198e3321aa01647fd80db1d4e07140be81832302426c07f940921be128c0038e6d21b2433c321829704c630ca0cbc69521c503de9b490331ff64c5c84d817f0346052407b804321ae0794215842f032e43720f2cdfb12ae437c00390d8832f055c7c340ed8086435c869869908c902d686e8a0302ae4da481940438126010c209841900ea3e1a021cffb08fe0f54260804301da02d40648e3303ca4ca205ac1991f0e015c23f8e33016a09347448793108222642cc8b15075a0ed41268e890f1243540cc8ea51d4e) (q (ReplayFast.packedGroup 6 0x5d6046800482e732b4116416d89b22af20b5c9150dd6405454886d10e3216e40b58bcd02da34cc51c91e705ee0f1a0b6d217081105162dc938f028a12c20b5c9150dd61d5c387865f1d8a1ed209dc6eb0eae52341bf82d3295a28dc2c492f524ea4c5c06182a30275059600f8015131207f20a2cc990bc504fe1698d0c82770df4a65413795ce2b2c0f78b10825728645c9412988ae2792084c7310d720cea082c6690cc204ea07dcc5116a503e697c954f02d903b633e8e1481c7047c08e8bf681b71be462a8cb281ab309465940bf83e2483205ac5b91d8a1782059c34f014a09ec681408b81ba45fc01888b080d30d5c4e9406586b6546a031c42d2439010e15f81ff00ca01a4031808b01664e7402182b315d502ce045806300d2019422a8ac88117018c220898101160acc049c55b15a9022e045806300ca01a4579939d15ad022e0318065057e024c0458069057e0c8421b9100811701a415f8633011502a60268c4281270c8422b852721fd018e15f892500c6024c319832113ca10ec7c9815502ae41dc9b4903c8127249403482bf01170c848804063924a01940348701114e2084031839d1301018e49281ff00c501a60328f47035e186458889e50e862d8a032cb3b03fe4884031c2bf00870c8485c40418eae194201ed097215e42d485d876b20d500e63c583850e9d008e3a283b68023297c977400d8cde19a45ca400b81860a74a2f4007800e003486f4007800e435c005842921b600f47c380df00820592006c00721ae002c21490db085a43840d38010800f002c2098039206600f47c3802f000e00343bf8068801b00e4819804121ba141c003803d1f0e003486c83bb001600bc20980b521b610cc87083e52162024c413922307c211c423d8ffb292a05f40c280231b7d01060058413007240cc01e8f87005e003486c8081000e024c21884370856436c87090d701be4fe40dc8473025a0eec9b6877d0b9e208c8588df727a61a6c34a863521a6438c4e38a8f097a02c486f90d50aee03b2005cb410086436c020800b21ae00f47c38093083a48fc86e40438016435c01e80c71f0d010600590d7007a3e1c00690d9000e12bc25d90db21be10649fc81b916861df42b88bf080170f0c02084090976437c8d190db2a26487401e8f87001a43640038ea51d4e0d740058105262e1e642bf909b238e155487084251461002e25d90df2346436c871849f0bd641bc021800b08a1010e0ce803d1f0e037c8718057001a436404080392066001c86792a302ea0a3c3c092eb269e2f6c42d93f7215a15ec264845c801712ec86f906f033a00f47c380df21c6033c0688057001a436404080392066001c005877d0f021eac0a1937f1902435417383a501660e240b5909a801712ec86f906f033a00f47c380df007240cc0178057000e2f6c02190d5052a13249e8800b049a0f047fd404381a23892020c0412346436c01e8f871686108c2a190dc8083468c031403d826e010486e804321b6003486c80392066001c86b803d07761054239850707c220ac4298065087643840f8853d0b320712032c0392066435c00690d90086436c239804121ba141c20a875519f501060498310806b0cdc620402381f6426a008c12d01261a6c34a90d32522438a006c00d0126008c7fd8011095a121c09f40118022435c04480070126436c01a8f8700ae037c9fc877d096a0f2c02080d308b23f6c0d290df2136435425188ad052a0a34aaf90e28083024c0038089001a436c01a84b5222e255c21b90e1008241bc00890d71f0e4fe43c080cd21b63e1c06f80570126019486a819b011606649fe94f9219d022e870859f21b5019687090db0552065a020d36103460534180814506fa14fc68481fb19a900d606a8023875200e400680112066008c84d817f006a111c7c390d7007a001c144847103e9008e01195470019008e006931720de078486f819d007240cc02c807b0022435c01e809321b6036c25184b512ae3f6c2098439050248b41234011867200360458ffb060e003486f808b1ff6113c05f81cd015100360458ffb01263a94753800d091600440528586802300e40458ffb001a122486b80932066004484d80fb08e2121c86d8023014e122c7528ea7276616943284023807240cc86e8507007a1054003804100963e1c85893f90efe209c91183e717c604aa006c4b701163fec049800d0156006c233400d807240cc01190d7007a022c7fd90dd000e024c126800d00360104025952d1f0e42c431a841d08b20a0411a90cf03a608bc3ed878127f20194054c12921b5003601190d7096e00e48198011213603ec0458ffb21ba001c04980a902fa36fc3d093fb0cb618d40be84b7213602240498459046a433c00690d51c022eb2011c4b701163fec04480931d4a499c02683c521e63b0c1a7835f07fe11640d385a5256e1a042ca401181163fec044809301c6437c25b81ad01a600440be9417249a008c00b8025021e02a405382291ae2122c11983471c020a6c95b8a5c802305cc86d90dd01163fec07190df096e4bf486b8415007240cc283803d035a024c04480d3000e042483780f91b7e1e843d487d7105e46548ed847107c200440d481851d2106a631a8281064608fc11890ce8213038c86f81ad096e022404981090352392c1be954481c7022c7fd81850392) (ReplayFast.packedGroup 6 0x380c12f8e0c87734c04704420d80f601fc1068e0926064c04701420d877a08321d5c567078d096e0398924841b08341a4890304b6156c4a1425b84b6048c2ad83ab12c9096e03d807f118a22fc461940f10121e9c12c420d8eb61b44478820d1206159c12d88bf118e3c0c55683b884b7048c1d5892112ba3c0c12d43b98782096e03d807f0246096c1d58968841b1d6c368807b00fe0ee42b383cb1e0607ac4b8820d12590f2e03d807f12de249c106c20d04b10ee6a3588f10eb624a41dc8979078f15744c543bd8ca206fc1de425fa8e2097a1e2cdbd0da2400446583c512ea264c4c889791daa0f6c30d9472878b020403f856712e6260c7978984877b194448b83c507960ef41e88dcf0ace0f1a1e8c56911a50f2ea098e08878f15a446d43c58ca2245c1de893d119224a446e811d0756258438e856b1b9e25e21dec3bd12050ee632c8f0313260ee44c843bd91e215a41de81bf11750f0646783b911990ef62b4807b00fe048c12d81230756159c0df88d911ca236c38e8345184d0ee603d807f1daa1f8ca0243b78d5e1ae46b843b5934e156c4ca43ab900e503a1d0c5cd06cf1be40214339a2ca222c6be4333a05240b434d9030861b38d471386991c85017e02f8b40847b4d9413f4239804e196c2e482390c9e224c3294237846e08f216bce2b1c5a1cc2154c2a91be9086e10d8ccb02a61f2a0f2c3390cba0792154c4bb1c0e189c44a400f82624c8c62c93f1001e232a147c9571baa125a140c1190ab1078e9768b5c8373237c9c340e39386038c5538123152906ae372865082db487420d4167860e329413f4125a7e24c8a090c11f13a904660df865081ef492461540e18de64f9a05fccb3017e194437c8a3510c6032632e83ef28b605b205fd31303e202fc281855b08b6483205fcc5b0b6603240f880e101ee046436d86fd017e45ec44e83d503d221cc3364119820a353a07bcb5d01c207c436d86fd113645c407b939d18360e8450840f789f20e845e540e183e2038407b8527061d03de60c939d1791038661686f30ca2032428a81f101c20f5490686db1832514ca1840e18cc24dd467a85a319c1032604b852713bd02c656185691a9d025e53f856916b901de30c8615148e04f46c4406d94aa29a202dc0f714d618645cb403d807a1bac316803d0dd61bcc35887570e3248a409281bf1196010a01ec4d9082611c43ab85990e320ec405886b90d962f0401e874f0e9636540d58e3303720aa4914862d214a4404842912f2272078c07080590946001c2688285115a20ea01ec0b109b21d5c2c485a100ee18b4147803d018603940e0831705ea0b5416b92010cb22acc04b89e2807b02c426c85890b4201dc316828f27de0ec438c86b90d962f0420984710b321ccc035806d222e032424b84950e3e39ac0ff8e070502006c1dc92e7296605f40df8ff7062e0b9c17a803d0232016c090411980b6046201ec1ff11de04a401e4119861e290408c89fd1ebe114c7b040c981621b2c26c8589076201ac2d0875700ee01b488b8e490c5a0a3c1f483f1061a1cbc330849302ce0324178923b2401059e0ff87190d721b2c5e08ab702ce0c5a186c6b90f862e741d58ab7062d01b61838443066601b455984fc80ef34dc18380eb00ee4b220dcc2f5063902c638c875701621cb418640b183720d9c1da87c3245218b43308043076e16843ab874f0e9607049409525296a02c21dbd295037e049618e8125209d0ed60dc8367245218b47828321063a168494043b18eae162c5e2436789b21d5c2d6858906ce1cac1d8862d1a6d0ec618380eb00ee12721b3c7570e320c320dcc7570e321b441864167837e3d6c0dc411982aa39cc8118119203104861b3902f20ba3db408cc4a11e21016e1db8b9f1f9e0d9c1d880e119de046409083b51f163de47d88fbb1efe016c0b343b782ae054c7b88f770a0e33ba1dac9cd03aa2d821d8d07902a23e620b3c19502cd0eb684687b315a506e618781b9211a15a453843a98bf237d4a4e43a7853a2aba1d2cad305662caa1cfcafd03e222f20d4c1a9030a47ca1c8c6ed1bb90e2629f875b0c521c3c63c91a486fb0d3c1af4379835e1bf21a0c6dd047f227c6114233868208fc119407180e2047c0918a7286cf3efc848815103c10d8e06183851cc228da1aec53f2aa90ce6314891105da0ce211fc759047d06a60d081a886734b1c1b1433785da397219ac6190d390cce22189be866339ec16d432f811a4ffa193c19523f506ae0d58334864b0f2c25a93e511410c8e3698c288623345c6e343018b82190214ac05312390a3e29f88aa851b188c699416b8c4605aa144c123072503be1c5871b01de11b213dc357147509be16986b284a71b741ad825284bb00c48398c6084a707c43ba4251835e2e22123c331099508fe1a583731ad908ce0018390816b1c3432b8eb1016908c637e889d11461f943bb817ba2c205ec8f2422f87d6422a0ddc1bb034e494a114c20d03de0acc12e832703020b92106c7a7103e4ed2102d4a71b1d07f61598b3c83f7169c56d41f5a0f63e6c0a8904283cb4b6c03a804706f10786824870d20bd074e3b4938e839b19bc30a95168393035c8dd8f50838b4a2428541b995aa09044ee41a9830a08320cec76f1531066e37983471209066619087b080e7188c03941978a7e19420bfd2c70ca1))) (q (ReplayFast.packedGroup 6 0x54943a681bb2a4a0dcc3ac874d097e3e34123807d004503f61b98f8d048e001403e82370eb21b0435e86f11da221f47a580bf044a35e40b88bfd018a03f46cf8c691b3903f620080fc848f1bcc169837680fb0dcc03e918f048d0d365c18259170108c65c1825904622e02195c3490f850c06a2d8bae84632e0c180823115b10ca6723885e846309645a0804303e20834659945b046207a406a83288463516c22f8b3104620ca65bf8cf716f90c065c18af504b22e0c18085590f7a348a18ad3092586312a180cb8116f6110472b425f8ca22f84009425995ea2d041878b5f024615845bc92c706ba2df45bd8a5b088209462b3856916a215e4540420da90a2b620f3d0150ca107061a4946a835b314c99141ab88261f320bbc17713b2440a0bbc6951f99045e3338b9a821307a406d40ed8ce632ca040ca351b1501fe52b93f325022a740e08f2280fb0dcc1a68759149608eca438d6f01320cfc0d6868080f704540594065841a019444e807b06f21b6c483407b80ca227410688f50dba308a03cc6971711019607680790102083408b806509a6097a032c08100f607a4076811710ba0c540bb8079041a1be403e83010dfa01948c7806c80cb042415681ab0cca253c032899680fb02040848395013a2c6203dc079041a01ec0f3920700fa24f4a4c894e80fb03b403c920701020834269825106f245a44a3407b80f62014903810900fa01fc194940f126d079e0f3855b01da481c04081170782134ca4c895480f701ec1bc41e78ab601e4903820d078226aca4c825112a905de2ad80ed00f202040848395041a079c0bb81171356094458c41e78ab6159c4bf417781da020404e811680ff24e4a4c894880f72014903807d00fe1a9c19582df127101e6402808100f20eac076807b12f205dc4b081e7046626420f3c20d00f60eac4bc80a1035e03b44538821127a0834756825880f70eac0768081041a01ec03f855b03ce0ed44cf81170ad208ec1a380a111c2535405292a9233a3ffa1dac55b12fd0966040820d0212045c73380a083cf156c076897f010201e4119811681db240c1f2807b01da04220d5c08102120e5432d823b077235ba040c081035626142b38992835706ac10681f103cd02060d5820d03e202040f3c2591da902061068109072a004c03e8081076e26f40f389b10eae0f1c4d1889d100a21541f08999076a52320f3c20d03e206ac57e939d125e079c2b288e683cf08340f881ab03ce04221dbc20d02120e54009807d04a2227442a8081077906ae0d5891284b321d444f83c4835706ac1068109072a004c1e5891a835706ac48783c7113a2014106807f04b23dcc1f04259876e1b4c0d5890f078e22743f2820d021201ec03f82591ee624bca0183470f8626c42b2856311ce000c4c243b78356243c106807f1ee626da1a1c2d3244a36441a1872928221e7a163c7190b721b4c37980d104320b1c31287c683570f1c44e81ab041a04241ca801306fe045a0d5c3c7113a06ac4398ef50cca3fd4328432d85ee529a084c20d0212308c10686d9121e1b5c36d810911fa0c040d78701017e4e644cd4301841a1b7436d895284bf094448d4177a81e24f208bc805078205dca07811682ef20144b0940f0781045e2ad89648213227440288fd041a0f6c00281770602045c68c8759049a500c12f834b136e2514a07896906e608ec0844117913a05dc180820d000a226c8b8880500f20cb44ac89b713721b741f4896904760f9c1e88353022e0edc05289af0ac6260a1e8c73b28560f421f4c07d00fe3b2a1f3c8e50ad226421e8c6652796243a196c17704be3d543284301869608340028873010201fc31e863f2a823bd435486ab121e199418089b9065a1d7c4da8563130e000c2b288e8865b097c80b430190aa201403e808100fe1d6437891d10e9a15bc1a983730aae0cb44b24177841a001444e8873100a01f4040807f02ee18f4aa08ef5121e19941808959125a26e463f87590de24fd44b4430190e63bd4332807f2a82243c040863f0d5618f465983d1123620143ac87bd0de21d341a98373194e0c021e8c93312521ef41e8417782ee06ae4c9855b134505de03e817703550f962ad892a835723c41068005113a2014a0781ab133e25946598345184e19420d5c55b0abe32cc32c89910da606ac46e43db87b623f21f0cafd281e25aa12fc71b04bd0f6e44e83db11e22274402940f11f2023448943db90e60f2c77a866527e6265c2ad89aa87970834040807f284a09421e3c20d03e20f1605f87008783250c2ad893c876b15bc773420d841a0ed42af856913150ef64d18f2b13310ee63718bac876b23842ad88dc860323642b48960841b0ed4106865085a30acc16842638e3a1b3c19e92e30473044427d416f8dde3402076c07f0fca096204fc65f0f69007604c809f014a05bc0b8823b10ba03b411c83010039083603e808100fe08346de834f04be51ac131826b077a061484f42638da21d6c6de825f1196098ca45844484c736f412f875b07720ef4040807b069e36f412f946b04c64014368875b11960f042d6922f036e346c809808100f603fc34b9010878301ec04083bd091a0d3c6de825f28d6098c80281ad037a168c791900f0d32404a1decdbd04be1b443ad88cb280e49dc2d683b98a7e0f1212fc08100f601fc38e8e090772) (q (ReplayFast.packedGroup 6 0x4b34103c8af22ea15ec10385691501081e3348d5681731c743698f6f017208cc58741b38022172a070c0110b9606cc37a8081114e20840d78c710ca206fc0708207276a2cc2103c651114e20842ad8207165a4cdc50e8bbe81c306cc6598003012606cc659800301c2020444e8c71240e4c240f48651037e0afc166930d114e208444d8fab045e08dc36b877304a214045dd4251a66e2d1c2758ad4846f32cc0d9800301c2020444e920718e24c240f48651037e0afc7d58236845f06cc32881bf19661974070808118e206cc001889b22e206bc11b822f177908de65981b3000619449468bec845f16dc6fe8ae0837716e4369871b277906ce07081b3163a29f42af8081113a481c986811d148506ce2b4855b150103b62b48a76802300440d985b901da516c07081bb04271c74169835523210236169808d06da0d1410241bb8102227490381e92612084c50d81ba84274c246508567193d06ee040889d240e07a416f830f0d4e52f40f4930905ca271432881bf155100460708081113a481c2dc80ed03d24c24a2d80111e9e242a008c213017e18940d7865f066e1f442dc822f046e00443698a5f140246cc18181af0fa21be419081bb061d084e31281af0cbe0cdc3e885b9045e03b411b81b301c2020444e920703d24c24008945b0da61be4888826f07ae28048d9830319a20c3c50d81bb8ece3d542a241b380220e5483440478a6e011c2f340e18ca21ab4a2d80e10102226c8b881af03e6000c5e68383036627a457e41b39bda54840df820d0af62d1a070c08111461ddc0d781bb03663fd407086650d3a1304356865d173a118464d809b03e506ce1ba87570e3206cc0f984a9159106ee48a86f50cae368c12f945b0425020612c81af0e0209441bc86db0df206ec431945b010106ee12c8247035e1c0405f81bb1b4624541bc82510db61b54947825f8cf61c6c3698f1706220c14587425986f206bc38086d9149106ee1bc81af0e021b6436d81bb1b0614ac6a441bb84a206bc3808d5d035e1c0405f82470cf61be4294945b0375094612883790db606bc38080bf048e2504a9f8e6108b6028c2af8a9a84a306bc38083790db61a9c352825128a60b82128c7fb10d217442818b5c848f06bc5c4886f06f108de6ad8cb28463526403f855b188d081e126820d0ab653420d9c1af0de619443ab8a250e021a1c602855b180d04be369812e80cb0194829414580ca4942074c06510c1004631286f503ce00440d78300802300443128f070b721b4c37a84030c122f0c074865722224fac642814481d318940d9945b291644a4074912f0b72081c21585e122461c9c23983fb16b5081e31281b3226a1c545ba8b690a3a0c3a074c62528b6104c2dc85cd086a10a47d38d3322ba448c07492ad201900460d9862528b616e437a860d0b8a0864103948b002210c421487151a6645745c380e9104a4a5c9f08bf4840f516c68840118c4a44bc20185b90c1a516ca458207085610bc00842078c4a44a4a2d85b922ba178489188250e4e11cc9f083fb1a7d00462dc86250c1a3c1c3698715089a0fcc4dd8011254e04344f981fd857a0c3a0d9c62503fa19942dc8f0728b61b4c37a8405080618240d98007225e081c05f8657222236ac9d44207882617341739135085610e46c291231f4e11a40199129077611cc38083e3114620b44178777040e1e1c577869e83fb16e4076862528b6104c2e686f5227618341768405080606cc7d3912f094a06ec89a842b22ba3614891882508d200cc9f09241225106ee68880be836710c421491351b0a02fa0ccc6f50b7206620cdc1fd15c90666169871d0da64ea20b5ccf10439053e2c4806a807300e45bd82811706053c0b5802308261db45c1414f970654ac4f08b6d0a2a2bd458682cb0dd204f45af84eb1abe2134289403996be03f401c8251170500e60118b830c3600e41ca820d00460f7430d8b83166611042ec4039983600e45e540fd85022cc2073c53106c900e61598a3d1a7a206c7f44023970608c41a680230072194203fd4990a4500e657a87190eae00e45a084a900fa09cc0f4845b00fd02de37e889d240e4c24658407f83e21bf444e920726122aac2b58caa80fb1d5c369871901aa03b465986cb0d7a16f415284db0ad900e63ab865f1a81008e5c1825904620d340118af51682194403e861900723ab41a387570ab20bc40cd80130cb6138c42e837d029e039c35a83b11b6100e65c1845b00fa186437e889d100a481c72b81e900722c7c98681150166156201ccb8308b601f496f834f0c321bf445388210eae0bc403f86f30146398464d803901a248041a9839b19a100e65c192df069e0bc452b80a30de61d5c0698039070a323c15381988147030c0628eea80ff1d5c009825f063e13c41be407d80fe01f469a85671aa501f66618ce91aa635dc2b4851b00fa2b1a03fc9a10eae0d1c5bb86610f86136435c86b11aa6366c2b48ac7016e3bac0de80a280fb099c15d81af190d008e328802315ea0d2c03e865b1a3201fc80d8d2680ff116c0028b5f24c6298203ecb7f1a322c7c22d82cd03e22dec37e889b13962d7a011c02300fe06fc002924706961c6461392de804709645a083731f1a01f41a5802301fa473c3608ed11af21bc41b987590d1a1d440d9929281fb0dcc3ac91ea80470dcc7c6875901fa) (ReplayFast.packedGroup 6 0x28c3ab82810df2034c6478385054e160a03bc077206e43441b5909c80ef01dc22990ef1f22097485b4077a1423dfc12e909880b701fc2ac806d00b61d5c109837d05022f8438c84a90df20c7c278405b8eae084c1be828117c21c6425486f9063e016c07d80771ca101f60f887330046024c03e409b814a3392049c55900da0d3c17880a31936104c3ab807f145d02360518e6080fb1ccc011841305021c642ac875700da12a437c821317c20df43158bee80db1564140807f011a01b422d807d0dfa2274903809b01b6045c049811b17ca5264050824682370a0422d86fd0eae446c3438ce8822f1d5c10340db850201b403e845b0dfa1d5c06d409b8eae315c3438baa81271ccc011852f0426024c140845b0dfa227490383150b9a229c410889b0ffe201431a8e69024e026c5da825f1779026e3ab8687166101f6399861f004501b604d808d04260a0408b855b00da16ec03e860f0c2a1f1410a84d680fb17340468281165a084c31a875700fe1bf40b0868703d22ea403e820a822f023436d86dd0ab631b204dc08d04261564049855b00db02341098757050201fc596809b0db6045c6398bcf183e0acc27986f90c1e01b46e38da304120d4c1944117811a028430c86fd022e227204dcbc91832446c6a340938da6195c195408d80fe02343ab837f0e9a199404088a30eee06bc140869f0136024c106409b836615640468349010206bc3ab828100fe1c649ce8687165a33442ad8f03045d023608d809b0366020444e9207035e0a043998231261a0b3411b808d00462fa45e5852f0a024e440088be6811b0a040d78081023606cc04d8231046e0b342ad8bd3047e02345e8423f8102227443981af1442153c95542378eae01fc3438877165908c63ab807f0be21a1c596855b1945026e08d85590df232cc8888e610186137404d84c51bf2151a117c081035e0a0474f8ce8836702040d78757050201fc0d9855b040f2e9460341b380fe13d4596411b85020d9a08bc6ad16ee28f408d410993ae07cc1348d3d248d036e03f8b2d0d0e2f2a05bc5471b0101fe03f822f0d5901fe08b81090ca21d5c37986f10dd61b5435e86b1046232cc42181b3016e294406d807f03d2315203fc2070c2a2dcc03f8d1c840f1bec44e807fa40e156c03f40db846e0b8a05bc231050202dc36a823f103a275c9da8268816f19440d9811719664a2c11881090eae1bc436a86bd0e3212a411980db040e07a42ad80b6836732cc11886f301424a3c11886f3196602842eb82310212146c35886f30ca2045c65986d50eae028412893a5114e208444d87ff113a201431a937303660964528925d04bf242466d828b1af90966084823119661bcc050923c84a30a042ad8ce8848f2ddc2b3855b03de2f1a11bc3ef0ce6317c55942318dd62ebc117c6f1045e045c32c873c845f04243998413045d045e3798213022d08be2ad802284270a0400941178dd6042408b855b186d045e37581090de6045c2ad8c8c822f1bac3788b97022e0b2c37586f1172e2f7c08486d50e66156c0118da70c2e16d2084c6eb16d2042465941618dfa227445187e5240e1ddc109410982c20a04328822f0de62cb400987570de21b5435e86b1042a1bf444e88a30fca481c3bb823714a20424109c213261208c2105c6fd11361ffc44e920704162e8c1e98bb311aa24246be803b051508de11782810daa1af4378821502c22cb437e88a710424ed44eb421382f62e8a0b0c651045e1d5c37986f10dd61b5438c824d095208dc14080130c6a084c2fd80db0632001c0f481610dfa227490392df15da09cc132863121e2131ca4c8af082c3004c06d92d30c2a058211bc6510e321d5c11784a90dd61542117c6eb16d208bc50a86f305021b5412386ff113a08bc00986510eae1bc43588559046e0df45a0861d04a228f43564251940e2f42123c6f30502004c32887570d62091c2ac837d046e0f4c5a0831b09ed08de11786510eae1bcc14080130ab21ac41be86d50e66104c11b80230dfa2274903855d0d5a55742fb4247845e2dda11bc6f10dd601b2117c6f301422d8a10ac60f0c2a187c7f18d0684271af43608d710e8e358a103c60f1fc62d220efc74f097e1d320ddc4b308dd06ce093939282c32c4c59b8b2303d25264903881b1e7d04fe65d8214821b0d6c1e440e18c52405205cd20d0b6618e204bc7330c2216c412388a310da4eaa008ccb30dea0384046824d00221c7436985b905a61b3c05c837f058e0d0c09f81df0e0e13ec1228111012e1ca4a8240b98dea0384008871d0da616e416986cf02c2077c05c82d309f604448eb83490ab102e62dc81610022023412681df01c22f3405c86f50e3a1b4c16986cf09f6044408682fb1bce1562086c0e1011a093437a87070e3a1b4c2dc82d30d9e00440b081df09f604340cc865d035e4f5491a83530cca45d45df419985a62094122837b27a90586070808d049a084a04bc6f506fe4e52046c09702c200445e686f501c2023437c83210171058604b84aa827f485c62c81bb1dad02e63008198811b023419740978dea16e40708f4f0da60b4c1a3865f036606bc05c8cb3000619443e1822f259a04fc1a98207012d04fe7a783470e3a0b4c367826326363f4c09f811126a6058424d422f80060b4c7a780b90e3a1b4c36781af0646044498f8353012e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c2fc8e98806700fc2f5801f002a002c36986b50d621b44306808727b200cc34d8de51d5e3a3ca478693287500ce36886d31696010c005872b1d02488402d8d230c3232fc24a803308563ba2043c6b50d62007c01f860d0cca002c2f580150da637bc7778f3b1d6e3a5c057948f2876016c972812b22ea1ce42518144807f007c00a800b0da61b4431692291bde3bbc79d8eb7291e0a1434c8f4d022e104c01f93e91e66021c74b825d1cee0b9c3c28cb90ee20e5415b824d024d021e36981ff26a6093470b8db926823f7201fc6d10da648a43168f3b00163bbc34c8f4d291e1cb4392872b1da600fc0ea808703d2022c5cb8b911e8221ac3fe811b05ce33040178125070d046e3688aff00163bbc65c839526121e52045c6d10da618b49148ed3007e016c34486351116131c97f92c30235021e01f800b1dde1b4c39686d10e563a5c13b81f72442097402182e70009007e00a800b0da61cb4368872b0412007c316922924d23bbc79d803f010e3a5c13b922115be2b7434c8290810f002c369872d0e56075c128403f8da609340ff800b1dde3a5c1278ed2803f00fc00f80150c02182479d86991e9900fe005801f0c023bba00fc00b003e005477286950c123bc200fc0150d2e1a6c3048f3c802b007c0438185035a00546f48161006500560c28087035a007c00580151dd23a0476f85cf00671b4c3688d64802b021c00a81ad003e00fc20986d30da20374033877d24ca022c01992290bd609e426c815117222da45ad83df1d1650ec75541518da206bc691831902a100ce04580150826007c0d6803f01ba021c033878510ae1b4c01985eb0c121a5c74c8f270b9e28d4310408b802a104c00f81ad007e037404380670efa49940c28e9303823cb40ef82070d2e3d146f193e90c6a022c76642078c121a5c7a241df803e061474980870da61b4475992290bd650ea0e0c01f030a3a4c04381ad1e42173c00a8413007e0374033877f104e0eec23c83e2835b10a400ac015010d061604386d30da210c45a541619b96173c6ef40338066021a0a8c00b000e3a14a1d8ed8820303cc95e40d99d2e002c77786d30e5a1b44395827f1c2e010c691847101b1021e0438431010e1b441744087803e021c36986d1040d021e6f78f43010e508c0e08e970062002c77780dd0826019c3bf92b10e5a1c9439584d9020205441c392df02fa02f43b28e17030a39e20a8c5a326d23d242868e5e82031cb4392872b28a60e1c3058e9700163bbc369872d0e5609fc70b825501b22f745e44087895e2d04992820a807f077c6ef803f1b95007e117801e80671b4c0b0401f847a040411b801f00161b4c2188de91dd23c8406e80331d6a1dfc95880871c7206b4098824d02fa023c2c28e12810f00cc20986d30da248a42ac85eb010e396c0a8830e810f002c774825901f23acc1738086847b04040968237003e1b4c35c872d0da20c3c11f8ddf047a37042839453245215640a985210a4e371498b92d90f32136426f81bf1ace376c19e8c9b17b2147a11fc6d3024a0c3c0ab815508261b4c35887250da238c470e803325b2068c13182790f32168c11f874f1c7618443c84263835e0532080c2370e5a1c943958433086237bc7a18263070e4c8c0808e5f02aa0c3a131c237086610c47a18def04bf055c187425980161b4c396872b03ae0bfc14f825194ba07fa11fc00b1c4e0b9c17f80871c4108f63698124846f1b4c257823185b6102200fc01f1dee08be029800b0da61cb439581ff05b63ae41ff848f0479007e36986d1003e3c14103c4330c65021e14294f51cf9007e36886d31696194426c81f117222da41ef8b5a8017007c043800b0da61b444b18b4b1bdd021e0058087289e468c10340878016255c395822f010e14ca117c01f00161b4c1fb8206842b18cc79d420b884e1074792420780162d0436888630a8e3c8420f8f4283bf00cc0188e8a810f283424a401f8016513a00ac6d30da22d2a005c00b002a021c00f808324fa49aa0e0c6d104f1002e0058558836b03c4738400b801606d421d86d10642337c0e084371dfd0706187872d0e4a1cac0aa81571ca24da416b41b58da20ebc0da400b8da24d3400581f11e0906d60df88f723e9002e00581b3a65e06d42ac400b8da203c436981b32442002c06982c50da21b4c1d78f05080a48a20d9c6d1061e03c4369872d0e4a1cac0ef800b058a0ebc7828e851e8e2da49f881c080171ad435886d101a20a6415c800b064206ca0efc0f10da61ad435886d127024f4416080af001648a20e0d32302460b5a0d9c6b50d621ae439687250da21cac14d8297195a0a74185833b0e9a28145d88f18815f1b4c36880ae82c31b4491441179e7637bc08b8b40824f1b4436981ff063a3a149108137025200145b1874315f1046e3698af8822f164420c8f2481f708d46568bb881b71c740e040bf856633e2051c66f1a79024e09e876113ee3072046c66900ff21d445a949f0f4501f61a784b880db2a8c4b693b880b71944140855900da0d3c178807d00b606bc04680bf251a024c39586b901460d3c178808d14ae1c643ab84a900fe1d340ef9201146e0a8c3a294810291024e03687190ab21d5c1a782f100b64a3404680bf14ae06bc03e84a9050201fc2c9809303be028e1a9855b25aa2cb2049c06d0ab20d3c178805b14ae) (ReplayFast.packedGroup 6 0x1d6c051803901724b1c5a080530166188c03983fb016a01fa029c0b90ca20c3c051809300a60d6c05d8b4528d902ee011875b1aa601cc1fd82b3171602d46ab40b9814600e40498053017235541688c6e8173028c01c80b9161901fe049807f1a2902e618781230ff2014a051c093049a014c1878395004617340f78651017202ec09180e705ca2d043fd853f10d2284c05186ef202a07fc10682bf0c1e430428193708177024c0298d550cde0da205cc023012607bc18792c71682039c5af40a38b9a024c029891f01463222059c039190d024e3288ad9016602e45a08007012600e4011875b0ab20df4029855916fe133430d8669020a221c5a840b9804602cc049853f149a4b1c2ac834f00a602e41a9835702de2c7a05cc023258e014c7848b7c8127024c2ac834f00460e543ae86c10ab203e429f80530e660c3c18b887b0172112426f82bd022a458c0db83931ad62c7a05cc0230eb616b42b788fb1619024e00380230eb615640298733072a02e404988cb03d60e5c1c593c50fa9024e00380b900461d6c2ac837d1682014c049835b18ce193464540939682014c0498c67191631f430d84c90dc21de2049c053061e038404980ba81c3350c2b38d308173001c011875b0ab20df4029830f1b3e321c0498d768167001c0298733072a008c2ac85cd007219443ad80b30952000c32f83891de603ba059c30f0b9a00e40298bab1796048c3fc407f8826008c2ac85f70cba543c1118c4b03a6322430b91e280a7014c5c1403980fe2b642ac80390006046a01cc65100fe2f9401c8b770ab20d3c011875b097200fc661407f8ca2008c3ad855900a62e0c5bd807f0c1e188c5be86df0cde2ba405f888511062c7c439917106920b4c06d950f249e195c05d407f80461d6c37780e1049a15645b68b5f0dc24ae4a878bcd163e2df433780be80a7194439980398072008a01dc3530a69008e08b812716f62e040118b830dae0a0403f803b002602044518777113a21cc0f88053016602e460a40b380fe00ec57e40539702008c5c186d7050201fc08b803b0026020444e887310ca07c42ac815b15f9008e03f811717020a0401d801301022274439886503e21564399802315fa014c61881e90b664b0449d83d50cda305203fcb8100b600ec5bf828100762e040098081113e156408b834f17061b5c059807f03e237b415a8b7b022e15645c0803b03e22e0c6f682ad0dae0a040098081113645c479c835311461ddc9eb84c12a4215040cf84a3049a2274439845503da02e43d1897d157101fe6748ceb194619a4169807e81672e045c186d70502156408b803b002602044518777113a21cc402920703e24c249868da903d204546748ceb016602e4669411780760a041068b8100b62e0c65e8b7e80a70e7c618401d90ba391400e402f86ae00bca30403b85022e0401d8b0d16621b741a088b500a6094ca32810d0d2e49ba01dc11716f600ec093c55901fb000c659403b95b232cc5c0828101fa010c04088a30eee22743f281af02f607a401d411785021734021811703d20a042ac815902372d442b38b5e822f2bd472b8b8081b300140d781051a4502ee6318d56815f0ab41a984c10a8102762648b4081170f745a040878c521bbc80a406790ba0d1c04e823b09c62c64a6a822c80a7016c5c1403f800e338a01dc01118a900de33488bd10ce01fa00ec0130476196c1a3833f1632138c00e92de80671fd490391711036303c39d402f8dae45d499593590eea19c401d824f1151002e30a800b1116217c17788010d2e4812005cdeb0ef6202c34b88b915ed001e3958007060e00cc396802f093a002c36986d101d6059c01b402f805e10d400340379a46010a019c02f085e001a017d3c5000d007e20a8b40802b12f46e64007803e005400586d30da200fc2f58033000e374c75f8ea1291e4a74932877d005e104c9ec86331ddd00be00586d31cee019c740802b005e4fc40998e26800f1b44019803f0bd6007c00a800b0da61cb4395808703fe4fc41268a5d0032073c01b948f000e3abc142942d25ca49943f8877d056e0e54029841327b20852003c00b291e1cac39686d303fe29740e78019049a4fc42f587250d36022c0038395015e019c0178133070e17e418640af8efa1e149328771285a0adc1418e9c800f022c368872b00161cb436981ff14ba073c00c93f10bd6014c3be9265285a0c84003408b8da61b44209863313fd014e033802f02663d4a01bc03f002a022a019c03326a600540ec8eb900a6013c01586d303fe093401f803701161cac24e86d3015e383c78f8e3507b2104c0c081c8815f1a6c34c80af1e4a17e479340af82c61dfc9588e891c2e17e470c403780163b946e98e051dbe08040b14033807e17ac00f801500161b4c39686d10e56021c7728dd31d023a8401881d1015e00cc777824d04fe2d2c9ec8df103ee100c3be86190b9e49945b48b751dbe0844026842b01760ffc77484710a2e00da057c00b010e3a0400f8ea103a2374c00a948f0da200fc2f586d30c66104c73b877d24ca08442fc9440810f00fc00a80870117379434d86991bde17e46f94087807e007c00a80871d5e1a6c34c8eb70bf23aea043c03f0da2021c01885eb002a1b4ca1d87cf24ca4ac43be8e7d08264f643198f3b01b2058c5068f24810f0054747869b0d32)) (q (ReplayFast.packedGroup 6 0x30b431a800500b600f41268b2d18ca34bc36e861917121cfc337889d1136199469488050ffe385419c8ca88077024c02d803d01a62b04697803b19520194695866900d24b7c06c8b2c80cb019c332806480cf2b0401e805b1a5e025c69480d3007632a4040889d100a4f2c11280671bd6304a033cac1007a00ec654805b1a5e0d5c6918b2c80cb034c560803d007632a402d8d2f12ee020444d917111461ddc0d7824d00d2274c9bb83352a2e0a1c0cf80648077016c69780971a521b5c040889f01a60d1c169808d1a56152401d8e14807b019c07580a1035e11540f480a30e3a00f404088a71042034c33080e101a6407c543406b8ca2059c035406781d602840d7845503d2034c040889d10e6219496083d50b6619b42ac403d81d60284040889d035e173401e81e926f2175408a83d527e2019c069834705a6134c0ba823b29aa289c5228c9280cf173406980eb007a0284040889d03d24fc49bc811501f60d3c04d403d807a034c0ac80d3007a019c07dc03d00b602840d780fb0ad22a2c53c8da914ed03ee5968b1d00b602840d78da916d503e6330849918421252078d30d14ed038604982ad01c20e7459640a38142020444e80d3014603ac4029207001e31c2051c0710142020444e920701d64c3406986610ca2028ca4880f102ce09a2078c0d30cc20284040889d240e03ac17081af05924de40f4930d114e208445187772922394c011855f0ab60bcc55d40eb83e603c407580a10102227443281af01a619842e6834f014a05640f482610bb216bc1ea80fb26ea291472c804f26cd03c6075803d8e3600f406940eb814206bc040889d10ca2bf496083d5073e07a443980d30b6619b445187770cc2016c179857481a70a041d0409f8ab62d3204cc55b16d101de28c8b4080d70d1ca6a82b0807b194433080f8804317d42ff80b8802b00542d08015293a14fc60180210dd64f9c54883a3127d0086a4e86eb27ce005429f86eb0e32300ca898a9105ea03ba00ac015272e018c1e1842d075100569cb88ab05021d6c00a80210b5a027c069806b062e009400d82f502661ee460185f90079008600a939711560a04375875b09b213749e18a2f062e008464d40158eb6026445580150cca1ee4a4e8281062e0bd4035c6eb0e3203bc069401581d600549cb860f11560a04035871902120c5c18782bf14ae03c48f0858902d2465406981bd003651bc0bd807701560eb20b4d397029f03cc07f410980d60a049cb860f021104ee4c08b05166a2bac9a58b3681e33eac47988ff1a7a2432075c8ab272e0054140806b00461bac3ad8bb701d60c1c9e2932d23560c5c0c994af038618a41c8803d002e398409d84c5057e05240b48363059203c4094821b0aba2b4a078ccd716ee238c356407b9ef615547d6406b80f601ac00ad397013e0b6c0698015293901c60388e1081a71d6c154409f8eb60266039835d0ed901ee29f876d122a4c9404f806b0a7e1db448a823080d701ac078806b074e0a04162406b8dd601ac13a807b0132527425e806b0dd609d403d8099257a4f9a04cc58b029d01ee079807b0542030c26292df203e156203dc53f018a1bac14085a127ce527403d8c03152101ee3758719062e0bd40b7407781a646e4ab0406b854201ac03b86eb07620a046e44077813214fc37587190eb60ec451789151936494c06987b9070207da035c2a1050222ac8f0858b0b1239ac0618077060e01aa03bcc9b062d01ae3ad807b0e3212a49cb862f08661d6c38c807b09520a848f085890b1639ac06186eb00d6340c9cb862f0826081c0be88ab0502008c399820103da0c5c0d4858505ea0bdc173830f03c6290403b851d0aba2d3203dc2a105021bac3ad8a630ce9003e984930d03d201ea003c007001d08260038324840f001c1be4201800e2c9a0fbc00705b907b6003859283d7001c1af41df800e35620e9c0070d09074600391c6839f001c55641c9800e482a0e0c007178106b600381ea830b001c5284181800e34ea0bdc0071cdd05be00387c682cf001c3d74163800e18120b0c00714bd056e00387c282a3001c8fe4145800e232a095c0072765049e00389f28237001c6274117800e3bca07cc007108d03be00383ce81cf001c73a40e1800e398a05dc0070f3502e600386ce816b27145548123152d02ce5f18b62803b084c011855b161202cc00e80230ab6156432886d703e20ecc596835b1a2502ce00e81f10046156c05988a7104232cc2ac800300b62f5c32883b318b902ce02d8b891b321bf2051c05b259900760518b4105021be405083f7003a14bc1ee80b2803b2d04051861d01762e2444d9171113a201443286d701420a0402d80b50026038405c8bf712a2319432d924308aa09ec0f4801d188d03865a080a30c3a02ec4f780b48177028c050805b168218743a08701113a534c903856718d628fca368c168173016c5fb8c7b17d62ea205acb4101460a0459683dd0a5e1be405083f701670c7c7f840a380b60a045a08539014630f41408b410a72028c5ff8281168214e40518c0b168214e4a1740a380b602cc05180b518e650bc59640a38146229c50b810d145102d602d80a3113a481ca3685d68167016c64a8a6f0e8635a2051cf0f1519024e2ad802280ff1bbc38840539b0e0e92011c2811662008c57a40398c2e2d02011c0230ca2) (q (ReplayFast.packedGroup 6 0x18a40cf8b35171a19bc831868910ba2c84476930c833f00140c9819500e6065c31381e10ace067c281820e833f0a045ab81591ca9065e14080050326065431386290c1e0afc81f892503fe40b44c08cef0566159c56f8ac92ae22b4ca7780151b2a13a45df4195800a0a040c9802d0ca231e480a4193832a487400282810326418430090350c4617ac0ca81971ed60bf483183c307fa52ec1fb804d205a11c40008ba7262240fc3e782bf2562093444741979d2a03149924195800a064c83081e120ae02647b591cd000a065481f819320c2078482b80991ed64b6c00089ad206a006c022902d1cca2e9a0cac0050502415c0c9906103c202647b58c9700362a7c2044193832640fc0ca9057011a258c7b54195832640fc1408a9f2649064e0c99057011a4f147b541939ed21a5c831418d800a0a0412d4183850206d2039c281000a060c328802d02860c5c5b1808702da0afc67780730e1a44349e28f97011a441c4ab83c32a26293c364910e80e70a0400281830ca22d8c0168c790eb601cc38785ad16ca183c274416d800a1d6c0b684a8830700143288065005a055c3778177800a1d6c0ba860f202a00f20bac14302ea221451e8ad5040e2d9c334810501e22d320bac28102861a8c9eb8cef040e2d9a0b9c281000a1d6c596815302e62ea48de916682e71a3c103817318ed054e002803d0c22054a0b9c6690d1e04140788c6482db4f14419415785020c5a0a9d2c718e9050e0b48a7c82730a0459741038bbe074c35b81fe81d344fc88590e920be3efc21e909081af0a0473f40d585022baa051c281011f0c5c016407f800a1d6c55f4061807a022c83087d3229500b6016830e80bf124c09540599456017c3e9402d805a255c02c405f800a1c0c2ed812680b300b402f8059077e035403085a10206028c0114061805a017c02c83bf0a86035202fc0591f424c5c9b4904902ae44ac01685430b42008c4ab80a2805b0014140805f034601647d0802d0dde3bf49b48149038241240128157225614fc4288b15086e10443018177225d017e00280591f4241fc0aa8197225501660028efd00b24f1402f853f02d9017e1408005278a4cb418381c719ce446489b89fb034a01fc31385c680b34cb423593c5209241fc0a98439225500b602e805900be00b4804405f8502071c0c5818f22420efa02cc05f0f320efa016c02d0f3241fa016c281038e00b406b805d02720efc0c190a305022c5487e8195038e05f442880591602294c15782b3011e1e240a180e9064e15cc8d7912c80bf0a04002816d0a7e005497c92bb026241fc7d0817d00c2017c5df8a530b42062c0c68103225a402417890a3050205cc87e8a9f2652492414e8a5882e7016415782b3011e1e240a188ad0afa0c9a0b6c005225629340b6904925f241fc0aa932d1f4105b60ab81531f4211ac83f41698ca2001400a8b6b15e20a04596816929da0c3a0b4c11d1611059e0d38005050247cc00a8596823b2bc40b3830f25be0014140811d165a194400a875b16c62dac114839315aa00fc58e4167800a19440438131061e19445ae806925be0a04002811d165a00543ad81e516d60e4c58e803f057e33bc81e90411eca07ec386903f0136410a0adc0632ab2411c0639048823301d48e680c50036102a08ac5a70ca1036600280150ca1032e09385e4814b01441fc40978fa2204c04b883280f7029406c807b022a02340658f7c822b45042aa90a680f7026c04b807a81b3036404d80971f6503667e0808d2291029605290a9018e0362086d3c5028d04260938a2a81fb0014376862307f628e45ea40fb8ab61a8207cc00d164a2e6202dc66900b503c62d980f10d3a414444284791e6103c623e847481d70fdc4ab91a3078603e2070ce0b224a0fda06cd0ab22be15548ab40d5a0fe44ac0aa92bb1f41034e03c8f8481973ee42aa8fc081930acc41087eb1aea4582002c0050045028e0519126816f16c412b40b5a09e02d490e9046816b025c92c9048815f02d418740a59f9210847c040a3a25a155485140a18a8e032c388406180c22d0204dc4251681026620e8b40812f105c5a0408d883e2d02040c531168101e62118b4080d314945a040678b721bd4009405b817e0d5c353822680871f9c8478f38807b186c5a0403b86b62c2a017c16d168100160028098803b196491a40138e3a0b4c05c4011853e087c1109354801f196c2e08235195a19fc1554005aaf20012005c0f114e500162ac800b000a1be4328801115f2046459a804316ee0d3c04088a71042226c8b888a30eee22744029207035e001400780a50cc22c840ad8b930dae004c5c78f3927ae02bc65e40139e6a480c2a440118ca206fc65986510192002c00886f90c62002c0d785cb016d002e140800b003a00f400580fd002629d41a088b500b62a2c129810d28ca229c03c4013807a002c009805b1b4218d4002803b15ce019c58181f1005d019e0028635120208cc552403d801600f400ecaeb160a2cb400e801301aa07a42679372807b002c01e8acb0566016c5848b17039a2c4c00e945b06b101960498af0807b016c5df803b86822074952400b8026001437c8af9170a2c4402182cb000a2cd42ac86dd0c6a09341a782070eae2e4c4f7835b243e00cc00585c105be2c840f4823b0cb609dc0b9827c800b024c560803b01a6) (ReplayFast.packedGroup 6 0x4f409c835b016100ee02280250052059409a80a1002204c400a9045007606ac9904045802201c201dc0110262005401d879c805300440388011026200a48228015007706ac1174029804a00440988165002a00a405a8119005f056c7b34029934a038c1ad81ed01c204840834011804a05949e28025028e059400a830f008e00bc016803b005e00b4014802502ca04d40088601014100a60238025061e051c0b28015005200ee1018f9d0f3a026c063911d00b24452014c047002a2efc0128165035e00a416c946f10f201440248045081a12ec25e828f01fa0f646664029808e00941878015177e1e742d08fa5005200ec09c4047802a2efc012830f0b4207c401180451f4a15ec2ad8b5c808b00940b2946f081100be2d380258ca205f40178433004900be012821f24b100a62bd8022804b087c012804702c600b4088802f25b600a4328808f008a3274565807f006101160168047008a0274017865102fa4b6c00f8443004a023c8b7822121f501160168047005e19440128029009e058c088813700fe0732014c06f250e485c62c8045014a00a2027d0c7003e48748624047822200940b1865102fa183c02e81ff027601fc09b8b0915ce2b2c5898b11218e141405b402582c6009402380cf0299011e02780251d52011c10f8111037e06c40a5814d25f2042c066931b0d220c3c5f9904d0406288a027cc51004b011c10f804f0822009400d813303f9013e06280cf01ce12ec25781fa808f011c21d8062808f087c11b8651026a05f4027862f0d7a197c0234237843e00bc92c802c805f1304017421f824e05040274111837e2efa031c17d0ca100be031802e81ef0b4c07b406380c6044400f80791f3d044688f80c71f45043e088810f017107ee09a85ac82db007c03c889082c707ec3284141826a1942052c027028102360408a3280430bdc010406185ee058a004c30f177e0f6411e807280031944004800128de10340168009046e014c000813500c2001ea378d2d000e0292030c00100120b640988061043e05b443f4061805a002411b8053000204c400a92bb177e01cc030823f07b24dd4047820f1f2e0234886423f846e00545df807316e213ac28a850b108a212c2778022846f002411b8000847b02048a341098fa6176c0844237826a16b4a378df4808312ec366816e801300b40048237047a04d4020800d177e3efc039830f0a5a14745b7423d846e002401680d9177e01cc328816503463efc11e860f061e14742d6856f25e62dca11ec211036908de9968000833b085409490be81c30a040ce400581c2001211ac2810561005600a8004810f021c002413b850204ea119c2810ce9036e06d800484630a046bf422f850238ba116c281168d08ae140927a84530aa40024223850233ba110c2810749066e140819a83530a040d4421f851a001210ac28111dd084e115800484230a0463c420f85022492106c28115b50626140818881eb0a0407a420b85022a7a101c28114c908063a9800483f7293400241f987f600120fbc281124507ce1408cfc82b30a040ac41f185021b8a0f6c2810edd079e14091f283cb0a0437b41e385023d620f0cfe700090776800800483b70a042e141d985021f020ebc281127e00120e9c28118910736140898083970a044c641c7a24a00120e1cdbd000906fe4558004836b405400241af850233ca0d5c2810a95069e140885083474b1c002419fa93a00120cbc2811e150656a35800482ff0a04994417d8e2e00120b5c28106a1059629f800482ab1c3c00241518e12001209ac75b000904be3828004825b1bbc00241278dda0012092c2811669041e1408b2c82070a0453c40f785020e3a073c281039503761408b38817b188c00240a38c4e0012047c281057d0176314800480a71c34002404f8e260012025c281174100c61408ace80570a044f8400d8e160012004c0050012013c0514009800a189c01687090e0a1c34307800d0012019432886a3110a481c17082c904010036140800d006200ac173808e80630004051830f0ca2001429f8087024a432c0aa936920d900ae06e803103563182006c00105b20014000800d0096189c01588c1177e024c039402b81ba00aa025c001001a0374025802ba16600c4015404b800a012c10f804f8dde079a025c17f000900ae4e7877f256204c40be80bd0b0a3ff2006c001001a0494002802d00120174314844d0e1604c416c84a910fd0036000802d055a0024006802b21d604b4198804b07de1a5c876804f01ce4a9a027c28103f2014a025c04f1d7a07fc9f883ff03b24aa409a402b800a1c14384937d0c5205440ed8103020d003600281d726924d1432f85dd07d60034376812f024e0d3c0b292a6801b00140eb804f27da05ac3778126800300140c981950c4e000488b905a8003001406c80f703260654313862903c2113c16d8001003207740ec8bbf00e6140c82b83ff1c921a240069062800300140c981950c5203dc0d18f6b033e40fc06e844f032e0934101919f0056012c82b800124e2223c3c68781139d068e17680f6833f0a0400280f7032e09b41388e3728d62c5207bc0050502068c81f8193032a065c1c686270c5203dc5df9113033e418c3378b8c81ef0a040028195207e2a7c01687090e0a03da0d1c0d9177e0ab4002828100ca065c0c981950c4e)))) (q (q (ReplayFast.packedGroup 6 0x255c00640138022005c09381b50b42255c9e28005000e03ac022871f012e075c00a851505a60d1c077816f03ce05c401184fb00c2363c1a9855b020e0e6c2ae88191a420b0c697400d861e1ecc04f40078022005c09381b512ae4f14002800d0a2a07fc0098019000e246450f8ec50786310c047936101a2079c626804d048a00740af80250042008c04a9278804b0904187402183fe00a401081cd00560cca010c01500372efc1878025159100660098017024e06d44ab93c50b42001404b8045034206a424b8019249a061c3318194803306d40eb82d302de079c33180da8027005c09381b512ae4f142d081d7000a1c6c2e0801900420114087801b05a6004c07784fa80371704093871b021e05e42e081b7037a006c33e896d0ca900661fb8ec51bc20062015c04b024600aa014c107044601645d1930f1765008604280891812011200ec72f01220642002c651002215642dc8017024e075c0da81b7037a169c9e2801d000a00841a4832d00ce0f34a8a4021824e06d4002851500ca049c0da80150b722efc01080278126041a002c5b90cbe457400183c300090086187808f004a0acc407830f004a023c0e080cb00410096566828915a900869da82b3103a07d43db802102462d9c02d8b1c8043064c04d815c803b444433e8fe48037049c2e0844a802f049c01640098012005c01c89d6802f00740088017006a02f400481ff011e054406c812d0d9a006c52083130d7e00840368024804300441a481850659006e00886cd004200d400b8151001202f40ff808f01b2069400d81af03020dec2d684bb1dd50086008801702a2002401a80bd03fe023c051820d036e13540108101211a006c0d68adc8043004401a80a3041a13540db80f3002e02f400481ff011e054406c812d14820c4c10c8eed1dd63f6c805908d03ed00760088017004e05440048035017a07fc04780a301b204b4010811b0052290418982d303a642340ef89e7003900a6008811b03fe023c09682f5034a02e42e0801b033206b48468adc803703645df8197211a2b540188ac905122b3200bc011017a009c0a88009006a07fc04780a3025a020c0d480e50092005c02a818f0256044c0e784910c0217e400d811b03a2004c0b0824905ea101c1558eeb0ca1006e09693b9008216b406b40178022039405e81ff011e04b40538029045e005c00d831309f60082024c0e500be4f1a01ac027001200d432881bd009202ac00d801102a203fc11485ac809317e40138009006a19440de808f01fe028c05e83f712ae01a43d98b4c806b02f40ff808f014604b40f3802902dd002600880a302a202f4024800903ce11bc013812d07ee1804028803480d30204031c3f707b228ca01ac1d9030603640f281431482020401a80e91eda031c82c4049804e03640a281d9007e07945208143177e011c1ab804914ed00d606c89a5015e047c1ab80e0804f20e440187e88013009c004871d05a60742004c0110ca2028c05e85f9004e06f40a88207069e093401a8009002202f410c8217004205fc3908a5c8013522c07f8008806b0fdc0db80d9025a078c0cb94210626290416a850f24da3a1c1ec808d03e5002605180bd07ee036401a9025001202745ac4035814617ac1738035010227f402c8073003e05b409f8f8880b303645b54035973e235c09f8f8a804f00441a7865100c606443628195014602f40db8151040e036411c8059004e0b6c07a81bb0cd609d401a8a4107ee03645df83d9196e02040348b5c80c70044328834f0d8a065436680bd02a206dc05181a904d6475c01180d900b211bc3358231177e290403187350af61cdc09c82cf1635018e52083f701b20f640f98081229d016690a85ac80a30b4c0b7404f82ae0042024c569023900e600881310422055c0388049061e19440a1856914e600e40da81a3010e183c54280b7150500e6008824d011e0acc0a185690102410402990430072013c54285b925be528c32e8a3907ea4ba40e3404f810209342b48a8314e61a2c04584ed0389012608380478ad2040a016c14102a900a600882d302d60be417a82d50d8e2ad40ec8243005206540088131025a1c9c16982f905ea1b3439787210cba19640ff81c9061e290455a801503a6086c05d8232805304c45208ab5015a0054012d08d03a5006625a80cf018a19646b0401181b2004432882010c1e00940b2830f177e00a400c862f028e00b403881dd008e048c5b28107005e2b52023cafb01aa2b24017c66f22f900b6328802502ca2efc0148019005a51bc206402d802208040128165005d00a6012830f02ca04d40fc802d008e2d8c57c8123005204340a294c080530044100802502ca023c1078edb207a4aec02c946f1f2600a487d4047826a07e401680110402183c012816501262bc40ba84c1013a2d3401d8159011e088c5f190b8805b050c5588025002201c40988165040200b48158143026a145427592470116159c2b4850b14f61a2c424803f0ffa002a00cc011025a01d48e680c30182006400b821d029230bc07b8308808b01ec01140118f32004201dc9d103fd00463288011061d00b629b82db07da3d9c82380299baa031c0164011804a00440988029008a40740b2813503f2005401d80470d1e0124823808b162101260128165002a04d41fb8dd9205604dc01f8202808f) (q (ReplayFast.packedGroup 5 0x2c7450585e8803f194400b801d003e04b40da80290cbe19840084029801a194400b801d003e04b40da80d902862d7458e81f3278a0d3c370930d032a00cc3e8400d8ca2005c00e801f025a003401480db028500a609a803f036a197c008cb4d16c602740bb400d85a604b40da8223004a003406d83490cae00441a9839910362064903887322e20b8435586a700862d9a006c039001900961118b6317c600f40c4401f81b231b434786e1003e036c0128ba9005231dc32b865918e631940a9817308fa4e7a014c0250d1e036c09a86350052197443840298d1e31cc0d68662804b1a3c38e8135007e07740e18c6518e631dc0a980218cd203c200fc1cb188e0dbc98682250fea481c8b8881b0e763ce4a1585e90cca31dc63a93cb1751007606c8bbe8037196c11d806a8033140427f81b905c1005e173804e802704941678b2080230814008400f82a20042004c12f002100160298010800300440048013000a028c9e280bd0bd60fdc2fc8601002e006400d8001003a023c8ce822b0416492414b81b3049a003ca45801f1f523e3c448813f05ce0bac0a68f76803f01e48a690f50e92450200ecf9500f2441a00dd0e500f23e22000c017000a028c9e28013017a00241fb85f900023ebc34c8fb68003006400280a3002601e412f80008033004400280530146004c05e80090bf2018c008800501464f1400480bd07ee17e400b805322a6004c30090e70526451c7d880df00ae12942f582ad011e4674115820b249243dc126800f227a0754a459143187e18dc3f0813f13f2205c1b08678802f001405e80a307b200260088013000a028c9e280bd00a6002436286c7107220cc00f8209102602a489940098022001402980090ca2054400981670b5900360b48a928013013c0088005014602f40068a1f02a2051414a8013278a014c0938109002e4d840044017811e0854094819d01a60782006c011000a028c0098957092e062c0ab8011000a028c02993c5002e05ec00640178022004c00280a302a2014c6fa84090b5a069a009c005029e12bc00c8017002500660088005248a028c26093c5017a014c3078019003a07fc00d90c101323e1200ec011000a02f400c81ff0146491425784c10c1e006c99290bc803719dc0e640198446004400280a302a2014c0c6808b135217e40cf819b0046468c11680770af6453a00bc011000a028c9e280bd02a205140ac802311020b6c9f2401380220014051820d02ae26a49e2815100a6076c098800d80120c3a002c017022a0012003c01b006100163288005002e049c0da85a1278a255c00380eb0e3e01140d480131d1a255c0228023262e) (ReplayFast.packedGroup 4 0x4317400b81b22efc006800f0c1e028c02e800b01f2005c009801b003a006406e8105008d007636f8569172a0414542401b81b22efc0a1810516cd0066006800f0146036407c803f01b22efc00a81e902b20b3c0764013971a1b7c01f8012802f183c0498b4d16c603c45b3400b80160034007820725bd002e00a81e9009e006c006805d014603645df860f02b2050c03880170ad22a1453b800b0dbe16c416687f500321dca00bc12507262c8200ac01701b2024c5df8015001a183c08381431612088c56a8af120422c741a482d301922234574800116c900563288015177e0034007860f003e01940118c71068e00fc0f5801d0ca200545df856716c600845b3401d960e2d545ac8b4f05a60072011c651002a2efc01180fb0ab61574083807d1699007e3288015177e003400780bd0cbe007c08b81430ad229cc0818a77150a18ec3378cdc803f003405e805d001e081c0ee868901f2252c29b8e9a801b0034187401d8dc200da006c00d01b20194091804f025a007c32881b5004e00741118025026a2b54014950f18b500a60838b1d18220b34113902106e22d9a013c00d00ca048c62d804f025a194409a8155036a003403281230286000c0ac85a70075007e00680650246016200ec03913810036032802701260074006801f15aa))) (q (ReplayFast.packedGroup 2 0x1740598247002900160018093001a183c0838223169a027433b400381b22efc00a81e9001a003c004800b0006024c0a18b4d069e027403984e11d0e00440e1865f0426045c125823480070c3c00580130006050c040813100e2003405e80d9177e00142b48a8503b2079c337869120cd004e005800d0003) (q (ReplayFast.packedGroup 1 0x19bc05f8b1c8003003400a80d9000600140008bbf001e183c051805d001207bc5f180070ad206b43454009839a2b740178b8c800b000c00a800d000a) (ReplayFast.packedGroup 0 0x194006800f01b22efc0018005000202f4049810702862b545b2950f0dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35830 : (runProg 6 (evenMask 217) (s35830,get4 s35830 0) p35830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h80 h84 h90 h99 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35830 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z6976,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z4785 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1764 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u99 Z2649 99),Z6052,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R Z7253 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1129,Z1129⟩,⟨(R u46 Z1942 46),(R Z5479 u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2865,Z6358,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4144 u20 20) u84 84),(R Z7695 u28 28),(R u65 Z415 65)⟩,⟨Z1376,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨(R u46 Z2143 46),(R (R Z5663 u106 106) u107 107),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6558 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4524 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1594,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1594,Z1594⟩,⟨Z2420,(R Z5796 u107 107),Z2420,Z2420⟩,⟨Z3353,Z6777,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7047,(R u65 Z30 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4825 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1835,(R (R Z5377 u90 90) u106 106),Z1835,Z1835⟩,⟨(R Z2690 u20 20),Z6118,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z291,Z3861,Z7349,Z291⟩,⟨(R u71 Z1169 71),(R Z4951 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R Z5511 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6406,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z455,Z4199,(R Z7745 u28 28),Z455⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5109 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2249,(R (R Z5708 u106 106) u107 107),Z2249,Z2249⟩,⟨(R u126 Z3197 126),Z6614,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4628 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1637,(R Z5195 u90 90),Z1637,Z1637⟩,⟨(R u80 Z2487 80),(R Z5826 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3412,(R Z6843 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7124,(R u65 Z62 65)⟩,⟨Z1067,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1067,Z1067⟩,⟨Z1859,(R Z5413 u90 90),Z1859,Z1859⟩,⟨Z2746,Z6164,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3988 u76 76) u90 90),Z7518,(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5021 u107 107) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,(R Z5559 u109 109),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6452,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,(R (R Z4280 u90 90) u107 107),Z7803,Z515⟩,⟨Z1498,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1498,Z1498⟩,⟨(R (R Z2289 u106 106) u107 107),Z5752,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3244,Z6692,Z3244,Z3244⟩⟩,⟨⟨(R u80 Z804 80),(R Z4734 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1678 1),(R Z5249 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),Z5958,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3446,Z6875,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7165,Z159⟩,⟨Z1105,(R (R Z4877 u76 76) u109 109),Z1105,Z1105⟩,⟨Z1898,(R Z5444 u106 106),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6232,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4091 u109 109),(R Z7595 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5069 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R (R Z5617 u107 107) u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3030 57),Z6504,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,(R Z4383 u106 106),Z609,Z609⟩,⟨Z1572,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5772 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R Z3315 u120 120),Z6735,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5284 u107 107),Z1734,Z1734⟩,⟨Z2607,Z6000,Z2607,Z2607⟩,⟨Z3525,Z6897,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3594,(R Z6996 u28 28),(R u1 Z10 1)⟩,⟨Z917,(R (R Z4793 u76 76) u90 90),Z917,Z917⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5345 u90 90),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u99 Z2658 99),(R Z6064 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z7266,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5483 u109 109),Z1957,Z1957⟩,⟨(R Z2872 u120 120),Z6368,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7708,(R u65 Z424 65)⟩,⟨Z1388,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨(R u46 Z2154 46),(R Z5668 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3115,(R Z6568 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z683,(R (R Z4556 u106 106) u107 107),Z683,Z683⟩,⟨Z1600,(R (R Z5174 u20 20) u84 84),Z1600,Z1600⟩,⟨Z2435,(R Z5802 u107 107),Z2435,Z2435⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3635,Z7084,(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R Z4832 u76 76),Z1038,Z1038⟩,⟨(R u99 Z1845 99),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2706,Z6128,Z2706,Z2706⟩⟩,⟨⟨Z295,Z3866,Z7375,Z295⟩,⟨(R u71 Z1175 71),(R Z4969 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z5532 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,(R Z4215 u106 106),(R Z7757 u28 28),Z462⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5115 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,(R Z5712 u106 106),Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z6628,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4645 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R Z5212 u106 106),Z1643,Z1643⟩,⟨(R u80 Z2499 80),(R Z5834 u109 109),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3420,Z6848,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7132 u28 28),(R u65 Z66 65)⟩,⟨Z1074,(R (R Z4863 u76 76) u106 106),Z1074,Z1074⟩,⟨Z1863,(R Z5422 u107 107),Z1863,Z1863⟩,⟨Z2761,Z6180,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4011 u76 76) u106 106),(R Z7529 u28 28),(R u71 Z325 71)⟩,⟨Z1235,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R u56 Z2042 56),Z5583,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),Z6472,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4315,Z7809,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R (R Z5133 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5756 u106 106) u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3257,Z6702,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4741 u76 76) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1695 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z5968,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3491,Z6881,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3780,Z7203,(R Z165 u20 20)⟩,⟨Z1109,(R Z4888 u76 76),Z1109,Z1109⟩,⟨Z1920,Z5459,Z1920,Z1920⟩,⟨(R u56 Z2827 56),Z6252,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4119,Z7623,(R u71 Z364 71)⟩,⟨Z1355,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1355,Z1355⟩,⟨(R Z2082 u120 120),(R Z5626 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),Z6518,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z623,Z4399,Z623,Z623⟩,⟨Z1578,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5778 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3320,Z6739,Z3320,Z3320⟩⟩,⟨⟨Z864,(R (R (R Z4764 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1739,(R Z5288 u109 109),Z1739,Z1739⟩,⟨Z2612,Z6014,Z2612,Z2612⟩,⟨Z3531,Z6903,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,Z7025,(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z4804 u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5355 u90 90) u109 109),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u56 Z2667 56),Z6084,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z269,Z3835,Z7283,Z269⟩,⟨(R u7 Z1146 7),Z4926,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z5493,Z1966,Z1966⟩,⟨(R Z2876 u120 120),Z6384,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4172 u20 20) u84 84),Z7729,(R u65 Z431 65)⟩,⟨Z1392,(R (R Z5096 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2212,(R Z5673 u107 107),Z2212,Z2212⟩,⟨Z3119,Z6588,Z3119,Z3119⟩⟩,⟨⟨(R Z703 u110 110),(R Z4567 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1604,(R (R Z5181 u20 20) u84 84),Z1604,Z1604⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5816 u107 107),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3378,Z6825,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7093,(R u1 Z38 1)⟩,⟨Z1049,(R (R Z4841 u76 76) u109 109),Z1049,Z1049⟩,⟨(R u99 Z1849 99),(R (R Z5391 u90 90) u109 109),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6138,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R Z7491 u28 28),(R u7 Z304 7)⟩,⟨Z1196,(R Z5004 u109 109),Z1196,Z1196⟩,⟨(R u71 Z2012 71),(R (R Z5543 u106 106) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6432,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4240,(R Z7762 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1479,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1479,Z1479⟩,⟨Z2257,(R (R Z5717 u107 107) u109 109),Z2257,Z2257⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6664,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4659,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z5224,Z1650,Z1650⟩,⟨(R u57 Z2509 57),Z5846,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3427,Z6859,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7136 u28 28),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1079,Z1079⟩,⟨Z1873,Z5430,Z1873,Z1873⟩,⟨Z2769,(R Z6194 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4052 u20 20) u84 84),Z7574,(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R Z5061 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5598 u106 106),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6484,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,(R Z4332 u106 106),Z7813,Z548⟩,⟨(R Z1547 u90 90),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u46 Z2302 46),(R (R Z5761 u106 106) u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3261,Z6713,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z814 1),(R Z4750 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5272 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5984,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3801,Z7223,(R (R Z190 u67 67) u84 84)⟩,⟨Z1115,(R (R Z4904 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨(R u56 Z2834 56),Z6272,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7650 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2097 57),Z5637,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3055 121),Z6530,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z631,Z4447,Z631,Z631⟩,⟨Z1582,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1582,Z1582⟩,⟨Z2402,(R Z5785 u106 106),Z2402,Z2402⟩,⟨Z3326,Z6753,Z3326,Z3326⟩⟩,⟨⟨Z883,(R Z4771 u76 76),Z883,Z883⟩,⟨Z1751,Z5297,Z1751,Z1751⟩,⟨Z2635,Z6024,Z2635,Z2635⟩,⟨Z3547,Z6911,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7039,(R u65 Z22 65)⟩,⟨Z961,(R Z4811 u76 76),Z961,Z961⟩,⟨Z1831,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1831,Z1831⟩,⟨(R u56 Z2677 56),Z6098,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z287,Z3854,Z7316,Z287⟩,⟨(R u71 Z1161 71),(R Z4939 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u110 110),Z5504,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2888 56),Z6398,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z444,(R (R Z4184 u20 20) u84 84),(R Z7737 u28 28),Z444⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2244,(R Z5680 u109 109),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6598,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4607 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5186 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5821 u109 109),Z2454,Z2454⟩,⟨Z3385,Z6835,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7107,(R u1 Z42 1)⟩,⟨Z1056,(R (R Z4851 u76 76) u109 109),Z1056,Z1056⟩,⟨(R u99 Z1853 99),(R (R Z5396 u90 90) u109 109),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6154,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R Z7512 u28 28),(R u7 Z315 7)⟩,⟨Z1210,(R Z5015 u106 106),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5550 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6444,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4259 u90 90),(R Z7766 u28 28),Z493⟩,⟨Z1490,(R (R Z5123 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2262,(R Z5730 u109 109),Z2262,Z2262⟩,⟨(R (R Z3232 u61 61) u64 64),Z6680,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z794 80),Z4691,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1659,Z5234,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z5864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3437,Z6869,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,Z7148,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4872 u76 76) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z6216,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4067,(R Z7591 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R Z5612 u106 106),Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z6494 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4347,Z7839,(R (R Z569 u16 16) u28 28)⟩,⟨Z1559,(R (R Z5144 u20 20) u84 84),Z1559,Z1559⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5766 u106 106) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 Z3294 126),Z6723,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5277 u107 107) u109 109),Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5992 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3809,Z7244,Z194⟩,⟨Z1125,(R (R Z4908 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u46 Z1929 46),(R Z5471 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2851,Z6286,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4135 u20 20) u84 84),Z7674,(R u1 Z389 1)⟩,⟨Z1370,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨Z2105,Z5652,Z2105,Z2105⟩,⟨Z3071,(R Z6548 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z650 u109 109),(R Z4515 u106 106),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1589,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1589,Z1589⟩,⟨Z2407,(R (R Z5791 u107 107) u109 109),Z2407,Z2407⟩,⟨Z3337,Z6760,Z3337,Z3337⟩⟩,⟨⟨Z897,(R Z4777 u76 76),Z897,Z897⟩,⟨(R Z1760 u106 106),(R (R Z5318 u90 90) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u99 Z2645 99),Z6032,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3566,Z6957,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6978,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 Z1794 99),(R Z5333 u90 90),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2651 99),Z6056,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,(R Z7254 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4915 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z5480 u107 107),Z1951,Z1951⟩,⟨Z2866,Z6360,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7696 u28 28),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z5088 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u46 Z2147 46),(R (R Z5664 u106 106) u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3105,(R Z6560 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z679 80),Z4531,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1595,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1595,Z1595⟩,⟨Z2423,(R Z5797 u107 107),Z2423,Z2423⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7048,(R u65 Z31 65)⟩,⟨(R Z969 u67 67),(R (R Z4828 u76 76) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1836,(R (R Z5378 u90 90) u106 106),Z1836,Z1836⟩,⟨Z2694,Z6120,Z2694,Z2694⟩⟩,⟨⟨Z292,Z3862,(R Z7357 u28 28),Z292⟩,⟨(R u71 Z1171 71),Z4953,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5513 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6408,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z456,Z4200,(R Z7746 u28 28),Z456⟩,⟨Z1447,(R (R Z5110 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2250,(R (R Z5709 u106 106) u109 109),Z2250,Z2250⟩,⟨(R u126 Z3199 126),Z6620,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4635 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5198 u90 90) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2489 80),(R Z5827 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3413,(R Z6844 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,Z7126,(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z4860 u76 76) u106 106) u109 109),Z1070,Z1070⟩,⟨Z1860,Z5418,Z1860,Z1860⟩,⟨Z2755,Z6166,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z321 71),(R Z3995 u76 76),Z7520,(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R Z5028 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2031,(R Z5560 u109 109),Z2031,Z2031⟩,⟨(R u121 Z2958 121),(R Z6456 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,(R (R Z4283 u90 90) u109 109),Z7804,Z519⟩,⟨Z1499,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1499,Z1499⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z5753 u106 106) u107 107) u109 109),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3246,Z6694,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4736 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5250 u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2547 121),Z5960,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3447,Z6876,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,Z7166,(R Z162 u20 20)⟩,⟨Z1106,(R (R Z4881 u76 76) u109 109),Z1106,Z1106⟩,⟨Z1900,(R Z5446 u109 109),Z1900,Z1900⟩,⟨(R Z2821 u120 120),Z6240,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4092 u109 109),(R Z7596 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5071 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5618 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3031 57),Z6512,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z615,(R Z4384 u106 106),Z615,Z615⟩,⟨Z1574,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5773 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3317,Z6736,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R Z5285 u109 109),Z1735,Z1735⟩,⟨Z2608,Z6008,Z2608,Z2608⟩,⟨Z3527,Z6898,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z6997 u28 28),(R u1 Z13 1)⟩,⟨Z932,(R (R Z4797 u76 76) u90 90),Z932,Z932⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5346 u90 90),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6068,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z247,Z3830,Z7267,Z247⟩,⟨(R u7 Z1141 7),(R (R Z4920 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z5484 u109 109),Z1960,Z1960⟩,⟨(R Z2873 u120 120),Z6370,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7723,(R u65 Z427 65)⟩,⟨Z1389,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨(R Z2160 u58 58),(R Z5670 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3116,Z6572,Z3116,Z3116⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4559 u106 106) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1601,(R (R Z5177 u20 20) u84 84),Z1601,Z1601⟩,⟨Z2437,(R Z5805 u107 107),Z2437,Z2437⟩,⟨Z3373,Z6814,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7085 u28 28),Z35⟩,⟨Z1041,(R Z4836 u76 76),Z1041,Z1041⟩,⟨(R u99 Z1846 99),(R (R Z5383 u90 90) u107 107),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2713 u120 120),(R Z6130 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z296,Z3868,Z7390,Z296⟩,⟨Z1177,(R Z4971 u109 109),Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R Z5534 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z464,(R Z4223 u109 109),(R Z7759 u28 28),Z464⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5116 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,(R Z5713 u106 106),Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z6656,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4647 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1644 80),(R Z5214 u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2500 80),(R Z5837 u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3422,Z6852,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7133 u28 28),(R u65 Z67 65)⟩,⟨Z1075,(R (R Z4864 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1864,(R Z5423 u109 109),Z1864,Z1864⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4012 u76 76) u106 106),Z7557,(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R Z5058 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2044 56),Z5586,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z6476,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4316,Z7810,(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5136 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2297 46),(R (R Z5757 u106 106) u107 107),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3258,Z6708,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4745 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5269 u106 106) u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2556,Z5974,Z2556,Z2556⟩,⟨Z3495,Z6884,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3783,Z7204,(R Z166 u20 20)⟩,⟨Z1112,(R Z4889 u76 76),Z1112,Z1112⟩,⟨(R Z1921 u109 109),Z5463,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u56 Z2828 56),(R Z6256 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4121 u20 20) u84 84),Z7625,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1358,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5628 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6520,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z625,Z4407,Z625,Z625⟩,⟨Z1579,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5779 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3322,Z6743,Z3322,Z3322⟩⟩,⟨⟨Z871,(R (R (R Z4766 u20 20) u76 76) u84 84),Z871,Z871⟩,⟨Z1741,(R Z5290 u109 109),Z1741,Z1741⟩,⟨Z2613,Z6016,Z2613,Z2613⟩,⟨Z3534,Z6905,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,Z7026,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z4805 u76 76) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,(R (R Z5363 u90 90) u106 106),Z1818,Z1818⟩,⟨Z2668,Z6086,Z2668,Z2668⟩⟩,⟨⟨Z270,Z3837,Z7288,Z270⟩,⟨(R u7 Z1148 7),(R Z4927 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨Z2877,Z6386,Z2877,Z2877⟩⟩,⟨⟨Z436,(R (R Z4175 u20 20) u84 84),Z7732,Z436⟩,⟨Z1393,(R (R Z5097 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2213 u35 35),(R Z5676 u107 107),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3120,Z6592,Z3120,Z3120⟩⟩,⟨⟨Z705,(R Z4575 u106 106),Z705,Z705⟩,⟨Z1605,(R (R Z5182 u20 20) u84 84),Z1605,Z1605⟩,⟨(R Z2451 u109 109),(R Z5817 u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3380,(R Z6829 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨Z1051,(R Z4845 u76 76),Z1051,Z1051⟩,⟨(R u99 Z1850 99),(R (R Z5392 u90 90) u109 109),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6148,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3882,Z7496,(R u7 Z306 7)⟩,⟨(R u56 Z1197 56),(R (R Z5012 u106 106) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R Z5544 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6434,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4251,(R Z7763 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1484,(R (R Z5120 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2258,(R Z5725 u109 109),Z2258,Z2258⟩,⟨Z3211,Z6666,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z751 71),Z4660,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1651 80),(R Z5225 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2512 57),Z5852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3428,Z6860,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7141,(R u65 Z71 65)⟩,⟨Z1082,(R (R Z4869 u76 76) u107 107),Z1082,Z1082⟩,⟨Z1879,Z5432,Z1879,Z1879⟩,⟨Z2770,(R Z6196 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4055,(R Z7578 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5062 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z5600 u109 109),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6486,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,(R Z4335 u107 107),Z7814,Z550⟩,⟨Z1553,(R (R Z5141 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u46 Z2304 46),(R (R Z5762 u106 106) u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3263,Z6717,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5273 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5986,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3803,Z7227,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1119,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1119,Z1119⟩,⟨Z1925,(R Z5467 u106 106),Z1925,Z1925⟩,⟨Z2836,Z6276,Z2836,Z2836⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7659,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2099 57),Z5646,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),Z6532,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z646,Z4471,Z646,Z646⟩,⟨Z1583,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1583,Z1583⟩,⟨Z2403,(R Z5788 u106 106),Z2403,Z2403⟩,⟨Z3327,(R Z6754 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z884,(R Z4772 u76 76),Z884,Z884⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨(R u99 Z2642 99),Z6026,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3550,Z6912,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7041,(R u65 Z23 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4816 u76 76) u106 106),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1832,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1832,Z1832⟩,⟨(R u56 Z2678 56),Z6100,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z288,Z3858,(R Z7322 u28 28),Z288⟩,⟨(R u71 Z1163 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1975 u110 110),Z5505,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 Z2897 56),Z6400,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z446,(R (R Z4187 u20 20) u84 84),(R Z7738 u28 28),Z446⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5104 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2245,(R Z5683 u109 109),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6600,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4619 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5188 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z5822 u109 109),Z2459,Z2459⟩,⟨Z3386,Z6837,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7114,(R u1 Z43 1)⟩,⟨Z1058,(R Z4852 u76 76),Z1058,Z1058⟩,⟨(R u99 Z1854 99),(R Z5402 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6158,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3975 u76 76),Z7513,(R u7 Z316 7)⟩,⟨Z1222,(R Z5017 u106 106),Z1222,Z1222⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5551 u107 107) u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2954 121),Z6446,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z499,(R (R Z4273 u90 90) u106 106),(R Z7768 u28 28),Z499⟩,⟨Z1495,(R (R Z5125 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2264,(R Z5731 u109 109),Z2264,Z2264⟩,⟨(R (R Z3233 u61 61) u64 64),Z6682,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z798 80),Z4716,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R Z5237 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z5868,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3441,Z6870,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,Z7158,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4874 u76 76) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,Z5439,Z1894,Z1894⟩,⟨(R u126 Z2807 126),Z6218,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4079,(R Z7592 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5066 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,(R Z5613 u106 106),Z2069,Z2069⟩,⟨(R u57 Z3021 57),(R Z6496 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4356,Z7844,(R (R Z571 u16 16) u28 28)⟩,⟨Z1560,(R (R Z5146 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5767 u106 106) u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3302 126),Z6725,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5278 u107 107),Z1724,Z1724⟩,⟨Z2589,Z5994,Z2589,Z2589⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,Z7246,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z4910 u20 20) u84 84),Z1126,Z1126⟩,⟨Z1931,(R Z5472 u106 106),Z1931,Z1931⟩,⟨Z2862,Z6292,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4136 u20 20) u84 84),(R Z7689 u28 28),(R u1 Z392 1)⟩,⟨Z1372,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5653 u106 106),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6550 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4516 u106 106),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1590,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1590,Z1590⟩,⟨Z2413,(R (R Z5792 u107 107) u109 109),Z2413,Z2413⟩,⟨Z3341,Z6771,Z3341,Z3341⟩⟩,⟨⟨Z909,(R Z4780 u76 76),Z909,Z909⟩,⟨Z1761,(R (R Z5319 u90 90) u109 109),Z1761,Z1761⟩,⟨Z2646,Z6036,Z2646,Z2646⟩,⟨Z3568,(R Z6961 u28 28),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z6986,(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 Z1797 99),(R (R Z5342 u90 90) u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2655 99),Z6058,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,(R Z7255 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,(R Z5481 u109 109),Z1953,Z1953⟩,⟨Z2868,(R Z6362 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7702,(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5089 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u46 Z2149 46),(R Z5665 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3106,(R Z6562 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u80 Z680 80),Z4539,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1597,(R (R Z5172 u20 20) u84 84),Z1597,Z1597⟩,⟨Z2425,(R Z5800 u107 107),Z2425,Z2425⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7052,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4829 u76 76) u107 107),Z1023,Z1023⟩,⟨Z1837,(R (R Z5380 u90 90) u106 106),Z1837,Z1837⟩,⟨Z2695,Z6124,Z2695,Z2695⟩⟩,⟨⟨Z293,Z3863,(R Z7360 u28 28),Z293⟩,⟨(R u71 Z1172 71),Z4955,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),Z5517,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6410 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4204,(R Z7747 u28 28),Z459⟩,⟨Z1461,(R (R Z5111 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2251,(R Z5710 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3200 126),Z6622,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4636 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5200 u90 90) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2490 80),(R Z5831 u109 109),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3415,(R Z6845 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R Z7128 u28 28),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z4861 u76 76) u106 106),Z1072,Z1072⟩,⟨Z1861,Z5420,Z1861,Z1861⟩,⟨Z2757,Z6168,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),(R Z3999 u76 76),(R Z7523 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5029 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2036 56),(R Z5562 u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z531,(R Z4291 u90 90),Z7806,Z531⟩,⟨(R u126 Z1530 126),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5754 u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3247,Z6698,Z3247,Z3247⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4737 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5258 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z5962,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3449,Z6879,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z163,Z3776,Z7168,Z163⟩,⟨Z1107,(R (R Z4882 u76 76) u109 109),Z1107,Z1107⟩,⟨Z1903,(R Z5454 u106 106),Z1903,Z1903⟩,⟨Z2825,Z6244,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4099,Z7607,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5072 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z5623 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),Z6514,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,(R Z4391 u109 109),Z620,Z620⟩,⟨Z1575,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1575,Z1575⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5774 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3318,Z6737,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R Z5286 u109 109),Z1736,Z1736⟩,⟨Z2610,Z6010,Z2610,Z2610⟩,⟨Z3528,Z6899,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R Z6999 u28 28),(R u1 Z15 1)⟩,⟨Z935,(R (R Z4798 u76 76) u90 90),Z935,Z935⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5353 u90 90) u106 106),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2661,Z6080,Z2661,Z2661⟩⟩,⟨⟨Z267,Z3832,Z7278,Z267⟩,⟨(R u7 Z1143 7),(R Z4921 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,(R Z5486 u109 109),Z1962,Z1962⟩,⟨(R Z2874 u120 120),Z6380,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4168 u20 20) u84 84),Z7725,(R u65 Z428 65)⟩,⟨Z1390,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1390,Z1390⟩,⟨Z2196,(R Z5671 u106 106),Z2196,Z2196⟩,⟨Z3117,Z6580,Z3117,Z3117⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4560 u106 106) u109 109),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1602,(R (R Z5178 u20 20) u84 84),Z1602,Z1602⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z5806 u107 107),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3375,Z6818,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7090,(R u1 Z36 1)⟩,⟨Z1044,(R (R Z4839 u76 76) u106 106),Z1044,Z1044⟩,⟨(R u99 Z1847 99),(R (R Z5389 u90 90) u107 107),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6132 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z297,Z3875,Z7394,Z297⟩,⟨Z1182,(R Z4981 u106 106),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z5538,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4231,(R Z7760 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1473 u61 61),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2255,(R Z5715 u106 106),Z2255,Z2255⟩,⟨(R u126 Z3206 126),Z6658,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4648 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1646 80),Z5215,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2501 u110 110),Z5841,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7134 u28 28),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z4866 u76 76) u106 106),Z1076,Z1076⟩,⟨Z1870,Z5427,Z1870,Z1870⟩,⟨Z2766,Z6188,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z330 71),(R Z4027 u76 76),Z7564,(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5059 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),(R Z5588 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z6478,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4328,Z7811,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2299 46),(R (R Z5759 u106 106) u107 107),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3259,Z6710,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4746 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5270 u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2560,Z5976,Z2560,Z2560⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3789,Z7210,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1113,(R Z4892 u76 76),Z1113,Z1113⟩,⟨(R Z1922 u109 109),(R (R Z5464 u106 106) u107 107),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u56 Z2829 56),Z6260,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4123 u20 20) u84 84),Z7626,(R u71 Z366 71)⟩,⟨Z1361,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1361,Z1361⟩,⟨(R u57 Z2089 57),(R Z5630 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,Z4408,Z626,Z626⟩,⟨Z1580,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1580,Z1580⟩,⟨(R u46 Z2370 46),(R Z5781 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3323,Z6744,Z3323,Z3323⟩⟩,⟨⟨Z873,(R (R (R Z4767 u20 20) u76 76) u84 84),Z873,Z873⟩,⟨Z1744,(R Z5291 u109 109),Z1744,Z1744⟩,⟨Z2620,Z6020,Z2620,Z2620⟩,⟨Z3545,Z6906,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,Z7033,(R u65 Z20 65)⟩,⟨Z943,(R Z4806 u76 76),Z943,Z943⟩,⟨Z1829,(R (R Z5365 u90 90) u109 109),Z1829,Z1829⟩,⟨(R u56 Z2671 56),Z6092,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z271,Z3839,Z7289,Z271⟩,⟨(R u7 Z1149 7),(R Z4937 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u110 110),Z5498,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2884 56),Z6392,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z440,(R (R Z4176 u20 20) u84 84),(R Z7733 u28 28),Z440⟩,⟨Z1427,(R (R Z5098 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2242,(R Z5678 u107 107),Z2242,Z2242⟩,⟨Z3121,Z6594,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z716 7),(R Z4583 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R Z5183 u20 20) u84 84),Z1606,Z1606⟩,⟨(R Z2452 u107 107),(R Z5818 u109 109),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7102,(R u1 Z40 1)⟩,⟨Z1053,(R Z4847 u76 76),Z1053,Z1053⟩,⟨(R u99 Z1851 99),(R (R Z5393 u90 90) u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2719,Z6150,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),Z3883,Z7501,(R u7 Z308 7)⟩,⟨(R u56 Z1202 56),(R (R Z5013 u106 106) u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5547 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2951 121),Z6440,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4252,(R Z7764 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1485,(R (R Z5121 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2259,(R Z5726 u109 109),Z2259,Z2259⟩,⟨Z3230,Z6668,Z3230,Z3230⟩⟩,⟨⟨(R u80 Z787 80),Z4671,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1652 80),(R Z5227 u109 109),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3430,Z6861,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z7146,Z87⟩,⟨Z1088,(R (R Z4870 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1885,(R Z5433 u106 106),Z1885,Z1885⟩,⟨Z2771,Z6200,Z2771,Z2771⟩⟩,⟨⟨Z334,(R Z4060 u90 90),(R Z7588 u28 28),Z334⟩,⟨(R u121 Z1276 121),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R (R Z5608 u106 106) u107 107),Z2058,Z2058⟩,⟨Z3018,Z6488,Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4339 u109 109),Z7815,Z555⟩,⟨Z1554,(R (R Z5142 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2310,(R (R Z5763 u106 106) u109 109),Z2310,Z2310⟩,⟨(R u126 Z3291 126),Z6719,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5275 u106 106),Z1712,Z1712⟩,⟨(R Z2584 u58 58),Z5988,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3805,Z7234,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1123,(R (R Z4906 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u46 Z1926 46),(R Z5468 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2838,Z6280,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4131 u20 20) u84 84),Z7662,(R u71 Z370 71)⟩,⟨Z1368,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1368,Z1368⟩,⟨(R u57 Z2100 57),Z5648,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R Z6536 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4475 u106 106),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1586,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1586,Z1586⟩,⟨Z2404,(R (R Z5789 u107 107) u109 109),Z2404,Z2404⟩,⟨Z3333,Z6755,Z3333,Z3333⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4774 u76 76) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z5308,Z1757,Z1757⟩,⟨Z2643,Z6028,Z2643,Z2643⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7043 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4817 u76 76) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1833,(R (R Z5375 u90 90) u106 106),Z1833,Z1833⟩,⟨Z2680,Z6102,Z2680,Z2680⟩⟩,⟨⟨Z289,Z3859,Z7328,Z289⟩,⟨(R u71 Z1165 71),(R Z4946 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u110 110),Z5508,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6402,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4188 u20 20) u84 84),(R Z7739 u28 28),Z452⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2246,(R Z5686 u109 109),Z2246,Z2246⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6608,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4624 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5189 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),(R Z5823 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7118 u28 28),(R u1 Z44 1)⟩,⟨Z1060,(R Z4857 u76 76),Z1060,Z1060⟩,⟨Z1857,(R Z5407 u90 90),Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z6160,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),Z7514,(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5019 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5552 u107 107),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2955 121),Z6448,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z503,(R (R Z4275 u90 90) u106 106),Z7772,Z503⟩,⟨Z1496,(R (R Z5126 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2268,Z5741,Z2268,Z2268⟩,⟨(R (R Z3234 u61 61) u64 64),Z6686,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z799 80),Z4719,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1668 1),(R Z5239 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z5871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,Z6872,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7159,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4875 u76 76) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1895,Z5441,Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6224,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4083 u106 106),(R Z7593 u28 28),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R (R Z5067 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,(R Z5615 u106 106),Z2071,Z2071⟩,⟨(R u57 Z3022 57),Z6500,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4379,Z7845,(R (R Z572 u16 16) u28 28)⟩,⟨Z1564,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5768 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u126 Z3303 126),Z6726,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5279 u107 107),Z1726,Z1726⟩,⟨Z2596,Z5996,Z2596,Z2596⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7248 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1127,Z1127⟩,⟨(R u46 Z1935 46),(R (R Z5473 u107 107) u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2863,Z6352,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4139 u20 20) u84 84),(R Z7692 u28 28),(R u1 Z396 1)⟩,⟨Z1373,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨Z2140,(R Z5655 u109 109),Z2140,Z2140⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6552 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4521 u109 109),Z652,Z652⟩,⟨Z1591,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1591,Z1591⟩,⟨Z2415,(R (R Z5794 u107 107) u109 109),Z2415,Z2415⟩,⟨Z3351,Z6774,Z3351,Z3351⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4782 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1762 u106 106),(R Z5320 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u99 Z2647 99),Z6040,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3570,Z6966,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z6988,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 Z1803 99),(R (R Z5344 u90 90) u109 109),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2656 99),Z6060,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,Z7261,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4917 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z5482 u109 109),Z1954,Z1954⟩,⟨Z2869,(R Z6364 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7707,(R u65 Z422 65)⟩,⟨Z1384,(R (R Z5091 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2151,(R Z5667 u106 106),Z2151,Z2151⟩,⟨Z3114,(R Z6564 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u80 Z681 80),Z4551,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1598,(R (R Z5173 u20 20) u84 84),Z1598,Z1598⟩,⟨Z2427,(R Z5801 u107 107),Z2427,Z2427⟩,⟨Z3359,(R Z6808 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7083,(R u65 Z33 65)⟩,⟨Z1032,(R Z4831 u76 76),Z1032,Z1032⟩,⟨Z1838,(R (R Z5381 u90 90) u106 106),Z1838,Z1838⟩,⟨Z2700,Z6126,Z2700,Z2700⟩⟩,⟨⟨Z294,Z3864,Z7372,Z294⟩,⟨(R u71 Z1174 71),(R Z4956 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6412 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,Z4211,(R Z7754 u28 28),Z460⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5114 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2252,(R Z5711 u106 106),Z2252,Z2252⟩,⟨(R u126 Z3201 126),Z6626,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4643 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1642 80),(R Z5201 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2498 80),(R Z5833 u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3417,(R Z6846 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7129 u28 28),(R u65 Z65 65)⟩,⟨Z1073,(R (R Z4862 u76 76) u106 106),Z1073,Z1073⟩,⟨Z1862,(R Z5421 u106 106),Z1862,Z1862⟩,⟨Z2758,Z6172,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),(R Z4007 u76 76),(R Z7527 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5030 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2041,(R Z5565 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4311 u90 90),Z7808,(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z5132 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5755 u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3255,Z6700,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4739 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5260 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z5964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3488,Z6880,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3778,Z7169,(R Z164 u20 20)⟩,⟨Z1108,(R Z4887 u76 76),Z1108,Z1108⟩,⟨(R Z1919 u109 109),(R Z5456 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 Z2826 56),Z6248,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4107,Z7608,(R u71 Z363 71)⟩,⟨Z1341,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1341,Z1341⟩,⟨(R Z2081 u120 120),(R Z5625 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z6516,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4392 u109 109),Z621,Z621⟩,⟨Z1577,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1577,Z1577⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5777 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3319,(R Z6738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,(R Z5287 u109 109),Z1738,Z1738⟩,⟨Z2611,Z6012,Z2611,Z2611⟩,⟨Z3530,Z6900,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3608,Z7022,(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z4803 u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R Z5354 u90 90) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2666,Z6082,Z2666,Z2666⟩⟩,⟨⟨Z268,Z3833,Z7279,Z268⟩,⟨(R u7 Z1145 7),Z4923,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z5487 u109 109),Z1963,Z1963⟩,⟨(R Z2875 u120 120),Z6382,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4171 u20 20) u84 84),Z7726,(R u65 Z430 65)⟩,⟨Z1391,(R (R Z5095 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2210 u35 35),(R (R Z5672 u107 107) u109 109),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3118,Z6584,Z3118,Z3118⟩⟩,⟨⟨(R u80 Z692 80),(R Z4563 u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1603,(R (R Z5179 u20 20) u84 84),Z1603,Z1603⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5810 u107 107),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7091,(R u1 Z37 1)⟩,⟨Z1046,(R (R Z4840 u76 76) u107 107),Z1046,Z1046⟩,⟨(R u99 Z1848 99),(R (R Z5390 u90 90) u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6136,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z298,Z3880,Z7490,Z298⟩,⟨(R u56 Z1191 56),(R Z4983 u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5542 u106 106) u107 107),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6430,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4239,(R Z7761 u28 28),(R (R Z488 u76 76) u106 106)⟩,⟨Z1475,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1475,Z1475⟩,⟨Z2256,(R Z5716 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z6660,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1649 80),Z5223,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2507,Z5842,Z2507,Z2507⟩,⟨Z3425,Z6858,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7135 u28 28),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z4867 u76 76) u106 106),Z1077,Z1077⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨Z2767,Z6192,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z331 71),(R Z4035 u76 76),(R Z7568 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R Z5060 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2049 56),(R Z5590 u109 109),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4331 u106 106),Z7812,(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1546 126),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2300 46),(R (R Z5760 u106 106) u107 107),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3260,Z6712,Z3260,Z3260⟩⟩,⟨⟨Z811,(R Z4749 u76 76),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5271 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2576,Z5980,Z2576,Z2576⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3799,(R Z7217 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z1114,(R Z4893 u76 76),Z1114,Z1114⟩,⟨(R Z1923 u109 109),(R (R Z5465 u106 106) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u56 Z2830 56),Z6264,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4124 u20 20) u84 84),Z7639,(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5631 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6526,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,Z4427,Z628,Z628⟩,⟨Z1581,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1581,Z1581⟩,⟨Z2401,(R Z5784 u106 106),Z2401,Z2401⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩,⟨⟨Z882,(R (R Z4768 u76 76) u90 90),Z882,Z882⟩,⟨Z1750,Z5296,Z1750,Z1750⟩,⟨(R Z2634 u35 35),Z6022,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3546,Z6909,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7037,(R u65 Z21 65)⟩,⟨Z958,(R Z4807 u76 76),Z958,Z958⟩,⟨Z1830,(R Z5372 u90 90),Z1830,Z1830⟩,⟨(R u56 Z2672 56),Z6094,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z286,Z3840,Z7309,Z286⟩,⟨(R u71 Z1158 71),(R Z4938 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1972 u110 110),Z5499,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2885 56),Z6394,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z443,(R (R Z4183 u20 20) u84 84),(R Z7736 u28 28),Z443⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5101 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2243,(R Z5679 u107 107),Z2243,Z2243⟩,⟨Z3123,Z6596,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5185 u20 20) u84 84),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5819 u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3384,Z6834,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7103,(R u1 Z41 1)⟩,⟨Z1054,(R (R Z4849 u76 76) u106 106),Z1054,Z1054⟩,⟨(R u99 Z1852 99),(R (R Z5395 u90 90) u109 109),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2735,Z6152,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z3884,Z7508,(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z5014 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5549 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6442,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4255 u90 90),(R Z7765 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1487,(R (R Z5122 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2261,(R Z5728 u109 109),Z2261,Z2261⟩,⟨Z3231,Z6672,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z788 80),Z4679,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1654,Z5231,Z1654,Z1654⟩,⟨(R u57 Z2524 57),Z5862,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3434,Z6862,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3742,Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4871 u76 76) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1888,(R Z5435 u109 109),Z1888,Z1888⟩,⟨(R u126 Z2803 126),Z6212,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4064,(R Z7589 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R (R Z5609 u106 106) u109 109),Z2061,Z2061⟩,⟨(R u57 Z3019 57),Z6492,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z561,(R Z4340 u109 109),Z7835,Z561⟩,⟨Z1557,(R (R Z5143 u20 20) u84 84),Z1557,Z1557⟩,⟨(R Z2321 u61 61),(R (R Z5764 u106 106) u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3293 126),Z6720,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z5276 u106 106),Z1715,Z1715⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5990 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3517,(R Z6891 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3806,(R Z7238 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1124,(R (R Z4907 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1928,(R Z5469 u106 106),Z1928,Z1928⟩,⟨Z2839,Z6284,Z2839,Z2839⟩⟩,⟨⟨Z387,(R (R Z4132 u20 20) u84 84),Z7663,Z387⟩,⟨Z1369,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨(R u57 Z2102 57),Z5649,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3069 u107 107),(R Z6538 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4513 u106 106),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1588,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1588,Z1588⟩,⟨Z2405,(R (R Z5790 u107 107) u109 109),Z2405,Z2405⟩,⟨Z3335,Z6756,Z3335,Z3335⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4775 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u106 106),(R (R Z5317 u90 90) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2644,Z6030,Z2644,Z2644⟩,⟨Z3564,Z6955,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7044,(R u65 Z29 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4822 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1834,(R (R Z5376 u90 90) u106 106),Z1834,Z1834⟩,⟨(R u56 Z2683 56),Z6108,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z290,Z3860,Z7337,Z290⟩,⟨(R u71 Z1167 71),(R Z4950 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z5510,Z1977,Z1977⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6404,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z453,Z4197,(R Z7744 u28 28),Z453⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5107 u20 20) u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2248,Z5691,Z2248,Z2248⟩,⟨(R u126 Z3195 126),Z6610,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4627 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1635 80),(R Z5194 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5824 u109 109),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3390,(R Z6840 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7123,(R u1 Z45 1)⟩,⟨Z1064,(R Z4858 u76 76),Z1064,Z1064⟩,⟨Z1858,(R Z5410 u90 90),Z1858,Z1858⟩,⟨(R (R Z2744 u54 54) u61 61),Z6162,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3983 u76 76),Z7517,(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5020 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R Z5558 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6450,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R (R Z4276 u90 90) u106 106),Z7787,Z514⟩,⟨Z1497,(R (R Z5127 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2285,Z5748,Z2285,Z2285⟩,⟨(R (R Z3235 u61 61) u64 64),Z6688,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1677 1),(R Z5248 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3445,Z6874,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z156,Z3760,Z7163,Z156⟩,⟨Z1103,(R (R Z4876 u76 76) u109 109),Z1103,Z1103⟩,⟨Z1897,Z5442,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6226,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4084 u106 106),(R Z7594 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5068 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R Z5616 u106 106),Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z6502,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4380,Z7846,Z599⟩,⟨Z1566,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5770 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 Z3306 126),Z6732,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5283 u107 107),Z1729,Z1729⟩,⟨Z2602,Z5998,Z2602,Z2602⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R Z7252 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1128,Z1128⟩,⟨Z1937,(R Z5474 u107 107),Z1937,Z1937⟩,⟨Z2864,Z6356,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4140 u20 20) u84 84),(R Z7693 u28 28),(R u1 Z398 1)⟩,⟨Z1375,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1375,Z1375⟩,⟨(R u46 Z2141 46),Z5656,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4523 u109 109),Z657,Z657⟩,⟨Z1592,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1592,Z1592⟩,⟨Z2418,(R (R Z5795 u107 107) u109 109),Z2418,Z2418⟩,⟨Z3352,Z6775,Z3352,Z3352⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4784 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),(R Z5321 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,Z6048,Z2648,Z2648⟩,⟨Z3572,(R Z6972 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35830 ok35830)
