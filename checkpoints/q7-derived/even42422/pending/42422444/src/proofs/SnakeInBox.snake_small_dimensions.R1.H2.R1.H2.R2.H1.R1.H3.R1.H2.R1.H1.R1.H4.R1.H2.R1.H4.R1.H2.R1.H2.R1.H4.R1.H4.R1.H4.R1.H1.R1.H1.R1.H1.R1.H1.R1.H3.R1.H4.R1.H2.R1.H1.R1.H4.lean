import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 8191210140627843104918) (lf 9150404810258172526636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495683) (lf 5903624713299868942348) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798886) (lf 111063023091786) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9740205138888510980100) (lf 774704906874748956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920688686960707141640) (lf 9150566945342316298294) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 128107668906121) (lf 8560027921910960783380) (lf 128107668906121) (lf 128107668906121)) (lf 16040911055)) (node (node (lf 5436088337) (lf 109960223178824) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 6051162634893771505672) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 828750302701420570) (lf 981901281160872082) (lf 981901281160872082)) (lf 3252619)) (node (node (lf 828750302433935496) (lf 9150449837458353291292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819259547) (lf 738665111048454152) (lf 12819259547) (lf 12819259547)) (node (lf 1810525) (lf 1071946878650286116) (lf 1810525) (lf 1810525)) (lf 3457321))) (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1053965469650599980) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 675616915288408076) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 7969885260326791331908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 100064618266664) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 123158187917376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772377291) (lf 882786896194338836) (lf 15772377291) (lf 15772377291)) (lf 2023635)) (node (node (lf 12013707411) (lf 126452897726550) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 828743704423596040) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1044919782925271066) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 1286173) (lf 1117015863360159772) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 765686708812726280) (lf 4362592311) (lf 4362592311)) (node (lf 6376087631) (lf 1044936279760633894) (lf 6376087631) (lf 6376087631)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 981894675969933364) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 8781388846397831544844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257865) (lf 999917870841004112) (lf 15638257865) (lf 15638257865))) (node (node (lf 647185) (lf 123156846141484) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 1008926176720928840) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 693636811356061718) (lf 6376005711) (lf 6376005711)) (lf 974903)) (node (node (lf 14295408773) (lf 123155771621404) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 828744803935240200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 882793493264105504) (lf 66526426882133) (lf 66526426882133)) (lf 3277077)) (node (node (lf 121506572230805) (lf 954868679756480552) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 1071957875511640072) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764448) (lf 828759099868315690) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1053968763756265524) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 6051225691885624573972) (lf 48933166948361) (lf 48933166948361)) (lf 131407411765419)) (node (node (lf 1302663) (lf 136348502523956) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 128657893703766) (lf 7449485359) (lf 7449485359)) (node (lf 184723389923344) (lf 101165136740374) (lf 184723389923344) (lf 184723389923344)) (lf 136905708339384)) (node (node (lf 10805764233) (lf 1035913683047710748) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 6051252706886319079432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 7305703376888051138596) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 2080595991) (lf 126458870415400) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 8191246156226359771144) (lf 5570601027) (lf 5570601027)) (node (lf 15638225093) (lf 972874282441506864) (lf 15638225093) (lf 15638225093)) (lf 3293515)))) (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 1297054836638056464) (lf 7822320301741961707564) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14295802051) (lf 6493920523659648335884) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643239) (lf 127555697705040) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 13490004101) (lf 900805696441352220) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 9150620988537844842550) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 7305658332095684329492) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040927409)) (node (node (lf 11879456909) (lf 123158725222472) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 7231754255613330292744) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 7305649328194964455450) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163)) (node (node (lf 972878685320429704) (lf 1008916278163341340) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466222563482) (lf 6494001586253917896712) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101305051) (lf 828759099599880230) (lf 15101305051) (lf 15101305051)) (lf 3260715))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1035927976698888244) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 7010456379322219577356) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 999906875724660804) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887652997286160605194) (lf 109960223064104) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 1117015865776078912) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722117) (lf 8191246162823429537812) (lf 14832722117) (lf 14832722117)) (lf 1728691)) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 7453151213295266594824) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 828753601639006240) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 18143888187405) (lf 105557411659816) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 7305703361494888349704) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195679) (lf 7305793449980110340134) (lf 123710025195679) (lf 123710025195679)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 123159530078260) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7305703363693911605260) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908937) (lf 8781650096957661364312) (lf 1908937) (lf 1908937))) (node (node (lf 385055) (lf 100064618266676) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 9150620998433449492552) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 6493992586751244533782) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 47832447049751) (lf 774704901304713244) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 675614716265152520) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248486510664) (lf 909815091028377632) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227927)) (node (node (lf 103914386137229) (lf 123158724673576) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 7969849198544423469064) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 891813893100847152) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 7822320307239519846454) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 7305604288900155785236) (lf 57729796874249) (lf 57729796874249)) (lf 129207784521898)) (node (node (lf 1695903) (lf 123157517230134) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1053965472737607770) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 882787995705966614) (lf 5839167571) (lf 5839167571)) (lf 893021)) (node (node (lf 14563860617) (lf 8043600157037493141532) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 7010483398720960593928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 891813892295540772) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211553)) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7969903241739952013320) (lf 13624713411) (lf 13624713411)) (node (lf 15571108036) (lf 999903583229689918) (lf 15571108036) (lf 15571108036)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 8043735273822407524396) (lf 12953329821) (lf 12953329821)) (node (lf 14295834821) (lf 7305577262904345001996) (lf 14295834821) (lf 14295834821)) (node (lf 135805324288199) (lf 1044957171689521246) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 106507) (lf 123155772399644) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 1008916280579260480) (lf 11745468587) (lf 11745468587)) (node (lf 12175328513094792527882) (lf 7305676346494193844244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15973810352)) (node (node (lf 792721505079361672) (lf 1117002667811340360) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 8190984947447971807240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 747682205907861530) (lf 119311307530437) (lf 119311307530437)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 8634031075386093895708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581245) (lf 747672310303211528) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 8560081975002093977638) (lf 15101305045) (lf 15101305045)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 954868679756480564) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 828750301761896460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 972886377069412422) (lf 1908841) (lf 1908841))) (node (node (lf 10537246853) (lf 15033491496) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 8043735289215570313288) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765605060) (lf 972858889278717972) (lf 14765605060) (lf 14765605060)) (lf 958517)) (node (node (lf 1220629) (lf 136354475368568) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 8559955857719852957704) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 65427317907479) (lf 7305703374689027883040) (lf 65427317907479) (lf 65427317907479)) (lf 3211535)) (node (node (lf 10478164982626875817996) (lf 126450682724392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292319) (lf 855785093397463048) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926708908190) (lf 7969885243834116915238) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 15033090100) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 882782498147827724) (lf 44535120453641) (lf 44535120453641)) (lf 61030211084363)) (node (node (lf 1187979) (lf 15033491508) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1035951073825439828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 828753600967917590) (lf 13893198023) (lf 13893198023)) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 5903651732698609958920) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 828753601907441700) (lf 15101272277) (lf 15101272277)) (lf 3162395)) (node (node (lf 8117414157133615939724) (lf 123159530078248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 882780299124572168) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925347) (lf 1071957878195994672) (lf 1925347) (lf 1925347)) (lf 3227975))) (node (node (node (lf 581639) (lf 100064618266635) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 8043735279319965663286) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 828750302298767380) (lf 128106595147973) (lf 128106595147973)) (lf 7449960551)) (node (node (lf 1140957193) (lf 900825483422728203) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1117021365481701482) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 909809593470238742) (lf 5839151123) (lf 5839151123)) (lf 7449862207)) (node (node (lf 14563942549) (lf 9150404801462079504412) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 720650712538939400) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 7305766427282834440228) (lf 122610379350171) (lf 122610379350171)) (lf 3178789)) (node (node (lf 12819112095) (lf 123156845461548) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1071931485487497224) (lf 14161600707) (lf 14161600707)) (node (lf 15570862244) (lf 1044942878038360132) (lf 15570862244) (lf 15570862244)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 15101075617) (lf 9150539918246993887276) (lf 15101075617) (lf 15101075617)) (node (lf 1613957) (lf 8191020978444014092300) (lf 1613957) (lf 1613957)) (node (lf 131407143526567) (lf 972881979022901310) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 1008922877649125440) (lf 15772000427) (lf 15772000427)) (node (lf 14698537163) (lf 891813891221798932) (lf 14698537163) (lf 14698537163)) (lf 811059)) (node (node (lf 1812127763) (lf 123159530528852) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 5903624711100845686792) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 101165405175834) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 14698127515) (lf 1008926173768138780) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 6494019600652427411464) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 909828290939273254) (lf 14832803997) (lf 14832803997)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 1053947873035026484) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 6125057699778824273932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500509225) (lf 8560262136579375169606) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 139275) (lf 136348770959400) (lf 139275) (lf 139275)) (node (lf 11068532859376786243596) (lf 123158724788296) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14765555852) (lf 8191327227616722354196) (lf 14765555852) (lf 14765555852)) (lf 8121147479)) (node (node (lf 10182836931262867980292) (lf 1117019160754192486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 6051207670890045292552) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1071957877122252832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223)) (node (node (lf 88521223397517) (lf 954863182198259752) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 101164197216264) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212065) (lf 999890383050244134) (lf 123710025212065) (lf 123710025212065)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1053962166686400564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 1044912086343876620) (lf 48933703852101) (lf 48933703852101)) (lf 13355929156955920744490)) (node (node (lf 1695889) (lf 128649974415367) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150621005030519259220) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 765694405394120726) (lf 16040714439) (lf 16040714439)) (lf 1693419988130267224)) (node (node (lf 819742003734659206) (lf 819740897712701468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 7305604282303086018568) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 8560036937906308562980) (lf 15101272265) (lf 15101272265)) (lf 3293467)) (node (node (lf 2214846491) (lf 15033090088) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 8781532959386884407304) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 891809488611885104) (lf 15504007363) (lf 15504007363)) (lf 3490121))) (node (node (node (lf 1630343) (lf 15033491467) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 6125057704176870785044) (lf 128106595147913) (lf 128106595147913)) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 123158188318784) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 5460866824533992112136) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8560289131788860375062) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 12416458889) (lf 8043645193033766928412) (lf 12416458889) (lf 12416458889)) (node (lf 12685041835) (lf 6125057697579801018376) (lf 12685041835) (lf 12685041835)) (node (lf 999920078253867210) (lf 8560181053094384680996) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943)) (node (node (lf 14966579355) (lf 7379517379178834346028) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8560289124092278980616) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 972886383511928902) (lf 57731273252903) (lf 57731273252903)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 7822284272944942678060) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 6051198665889813790732) (lf 13490495683) (lf 13490495683)) (node (lf 108203214755541699262988326) (lf 1071967774337515594) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 79791760605864921497911300) (lf 85770967089180) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940892388331929636) (lf 1035951071812173878) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044953874296258756) (lf 6494001592850987663380) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911023)) (node (node (lf 5436219409) (lf 109960491614280) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 6124949611188743929864) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7010483408616565243930) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 972865490509791368) (lf 7822320292945868685340) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819194011) (lf 7969732104954111623176) (lf 12819194011) (lf 12819194011)) (node (lf 6241869909) (lf 8191327236412815376420) (lf 6241869909) (lf 6241869909)) (lf 3162411))) (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 1117015864433901612) (lf 3422855203) (lf 3422855203)) (node (lf 47834058006599) (lf 6051225687487578062860) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 8191246189211708604484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 100059182333963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1008926176184057920) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 7453376399873705295892) (lf 129207314800843) (lf 129207314800843)) (lf 2023603)) (node (node (lf 14161191059) (lf 126450683002891) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7010429355525432049672) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 828752502127362080) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178765)) (node (node (lf 18143888236565) (lf 9150620974244193681436) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 8781415865796572561416) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 1071957877524906022) (lf 6376054863) (lf 6376054863)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 123158724673588) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 828753600296828940) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1044953867785797712) (lf 16712016103) (lf 16712016103))) (node (node (lf 385035) (lf 1035922479140667403) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1035951073020133448) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7010483406417541988374) (lf 7449747535) (lf 7449747535)) (lf 7986798679)) (node (node (lf 954848892909928580) (lf 1035913683047612444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 7231799291609604079624) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 891800692518862880) (lf 66526426882121) (lf 66526426882121)) (lf 3326229)) (node (node (lf 103914386186381) (lf 1116998268757737512) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 7231979435594699227144) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095008) (lf 7305703380186586021930) (lf 123709958095008) (lf 123709958095008)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 1117019159478976564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 6125012668180596998164) (lf 57729259970569) (lf 57729259970569)) (lf 130857656139978)) (node (node (lf 1433735) (lf 136348770959412) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 136354475212886) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252492816) (lf 999900282413105174) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136905708208312)) (node (node (lf 12416458903) (lf 1053928081825628188) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 6125039683181291503624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 792723699739787300) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 4228112411) (lf 136354475212840) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 8560181037701221892104) (lf 6644342851) (lf 6644342851)) (node (lf 15638225061) (lf 1044931877553176624) (lf 15638225061) (lf 15638225061)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 1297071879269629968) (lf 900814489246040108) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14295834821) (lf 828743704692031500) (lf 14295834821) (lf 14295834821)) (node (lf 135805726957799) (lf 130854232637520) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 13490069641) (lf 954848891969896476) (lf 13490069641) (lf 13490069641)) (node (lf 10994466657705893576714) (lf 9150639002936354357302) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874296242312) (lf 747678907372978196) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1949928)) (node (node (lf 10805715081) (lf 1035937874518523976) (lf 10805715081) (lf 10805715081)) (node (lf 26941055115281) (lf 7305541231908302716936) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974708232082422267924) (lf 738675006653104154) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326211)) (node (node (lf 972878685320413320) (lf 8486403079600620503068) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104466222497946) (lf 828753600028393480) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853205) (lf 7305703377987562766374) (lf 14832853205) (lf 14832853205)) (lf 3309867))) (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1053942375476805684) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 7305604284502109274124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1044942872669454404) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940485) (lf 109960491499560) (lf 9731940485) (lf 9731940485)) (node (lf 26941055082509) (lf 9150620994035402981440) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 8560181044298291658772) (lf 13624713357) (lf 13624713357)) (lf 135255098540210)) (node (node (lf 12013756563) (lf 126458870685798) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 666607517010395144) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 7305658338692754096160) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 51129505521685) (lf 109955995041832) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 792708306576998408) (lf 12953575599) (lf 12953575599)) (node (lf 123160269373646) (lf 882796791798988838) (lf 123160269373646) (lf 123160269373646)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546787) (lf 1035944469373550644) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 792710505600253964) (lf 40136939708425) (lf 40136939708425)) (lf 16712016073)) (node (node (lf 647199) (lf 109960223064116) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 123159530094676) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 828752501456273430) (lf 6375989319) (lf 6375989319)) (lf 16712130743)) (node (node (lf 10256632915856606773254) (lf 6715389547731715719196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 7969669054559328321544) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248486494280) (lf 1044923081460154400) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 1035937872303685672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 8191210127429340741640) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 909828291610361904) (lf 7181492323) (lf 7181492323)) (lf 3342661))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 900819986804178998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 693635711844433940) (lf 57730333745161) (lf 57730333745161)) (lf 1071985919098699946)) (node (node (lf 1695919) (lf 1035927976698888203) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1117015867520909402) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 891795194960723990) (lf 6107603027) (lf 6107603027)) (lf 208914994790492)) (node (node (lf 14564139159) (lf 1008906382558543900) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 7231844327605877866504) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 101166076264484) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244321)) (node (node (lf 6375858207) (lf 864785690750517292) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 972852292208951304) (lf 14161584323) (lf 14161584323)) (node (lf 15571108004) (lf 1044939579503476798) (lf 15571108004) (lf 15571108004)) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 1008922876306948140) (lf 15100813469) (lf 15100813469)) (node (lf 13490495621) (lf 7453151215494289850380) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288167) (lf 1071984267011932264) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 221195) (lf 1035913685262712860) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8486403099391829803072) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519692063694858) (lf 765693305882492948) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1900720)) (node (node (lf 1204243) (lf 1117002668079775816) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681310224) (lf 8559919828922833928200) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530389) (lf 7305676349792728727578) (lf 119311307530389) (lf 119311307530389)) (lf 3547567)) (node (node (lf 10404368998033204142090) (lf 9150539909450900865052) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548461) (lf 7969741112153366380552) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 855785095410728998) (lf 1843421) (lf 1843421)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 105558888153140) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 7010483400919983849484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 999907975236288582) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988677) (lf 126452897726504) (lf 11610988677) (lf 11610988677)) (node (lf 11068262641749675245580) (lf 1008922878185996360) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13557596300) (lf 999880487445594132) (lf 13557596300) (lf 13557596300)) (lf 2023543)) (node (node (lf 29139004465171) (lf 1053968763756265483) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703188) (lf 8781316786604770230280) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 65426780905495) (lf 792721500716531744) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 10478164980977407000588) (lf 128649974415400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144030826654) (lf 882806691161735176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 8560181054193896308774) (lf 123160269275294) (lf 123160269275294)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 128649974693940) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745223) (lf 891789697402585100) (lf 57730333745223) (lf 57730333745223)) (lf 61030076604459)) (node (node (lf 1187975) (lf 15033524276) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 1053965472334954580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 7305658333195195957270) (lf 14966972619) (lf 14966972619)) (lf 13872496543863466164312)) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 6051225685288554807304) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 7305658340891777351716) (lf 14564368585) (lf 14564368585)) (lf 3195163)) (node (node (lf 8117414155484147122316) (lf 1035944469373550632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 7969876220142187741192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859779) (lf 7305766433879904206896) (lf 1859779) (lf 1859779)) (lf 3260743))) (node (node (node (lf 1122439) (lf 105562176487435) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 1008922876978036790) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 7010483405318030360596) (lf 110514274869385) (lf 110514274869385)) (lf 61030076833839)) (node (node (lf 2214731789) (lf 954868683179196480) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 9150639029324633423974) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 972859988790345750) (lf 6107586627) (lf 6107586627)) (lf 210014640652382)) (node (node (lf 12416360585) (lf 7379562406379015110684) (lf 12416360585) (lf 12416360585)) (node (lf 136352328261814) (lf 8191075019440519381000) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 855774094523088932) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 14966595743) (lf 1035922479140732972) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8191327221019652587528) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1071964475802632260) (lf 1892455) (lf 1892455)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 123156845740076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295801989) (lf 8559955859918876213260) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 999903577189777470) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 94567328481320) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 8486457142587358347328) (lf 11745452195) (lf 11745452195)) (node (lf 15772278987) (lf 101165002522644) (lf 15772278987) (lf 15772278987)) (lf 679987)) (node (node (lf 3422740499) (lf 1035944471588290644) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 6051198663690790535176) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 7305793443383040573466) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 14698143899) (lf 9150566931048665137180) (lf 14698143899) (lf 14698143899)) (node (lf 12684992669) (lf 828755799051681800) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 101166210482214) (lf 1810589) (lf 1810589)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1116998268757737524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 828752500785184780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059530792) (lf 8560289158177139441734) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 139271) (lf 94567060111404) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 1035937872303800392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 5903651740395191353366) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 819740897712603164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680279) (lf 6124994647185017716744) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215052822) (lf 7305766425083811184672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178773)) (node (node (lf 121506840682651) (lf 123157516566568) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028256) (lf 972878683709308936) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 1044926379995037734) (lf 123710025179297) (lf 123710025179297)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 126458870415412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8191327223218675843084) (lf 57729796874309) (lf 57729796874309)) (lf 13355938164155175485482)) (node (node (lf 1302667) (lf 128651921014836) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 9150639019429028773972) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7305703369191469744150) (lf 16040845519) (lf 16040845519)) (lf 136905775325369)) (node (node (lf 10805764245) (lf 864776894657495068) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 7453178234893030866952) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 8781397866791225835556) (lf 16711950553) (lf 16711950553)) (lf 3326235)) (node (node (lf 2214846487) (lf 136347495612456) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 7453376393276635529224) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7969885249331675054128) (lf 15504007331) (lf 15504007331)) (lf 3162443))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 123157516828726) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 828752501322055700) (lf 128107668906181) (lf 128107668906181)) (lf 16040943847)) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 5534653800828964536328) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8781695096670051434518) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 14563942537) (lf 1008911880116764700) (lf 14563942537) (lf 14563942537)) (node (lf 12685041819) (lf 6493992579054663139336) (lf 12685041819) (lf 12685041819)) (node (lf 999920078253867162) (lf 8781541981979301953572) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260711)) (node (node (lf 12819095703) (lf 7822239236948668891180) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 8781695088973470040072) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365639) (lf 999907981276201030) (lf 61029808365639) (lf 61029808365639)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 1008911881190506540) (lf 35736342732817) (lf 35736342732817)) (node (lf 14295802051) (lf 6124985642184786214924) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777123) (lf 118759604551760) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9740205152082650513412) (lf 819740903148535836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940892388331929608) (lf 1053965470321688630) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 972888033719779464) (lf 828753600833699860) (lf 972888033719779464) (lf 972888033719779464)) (lf 131407411994831)) (node (node (lf 9731940489) (lf 981894678989979720) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 6493884492663606050824) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 7305631313796454940698) (lf 48933972254741) (lf 48933972254741)) (lf 3285391)) (node (node (lf 972878685320429716) (lf 900805693153017884) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12013887643) (lf 8560027915313891016712) (lf 12013887643) (lf 12013887643)) (node (lf 6241869853) (lf 8781695104366632828964) (lf 6241869853) (lf 6241869853)) (lf 3195179))) (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 6125012663782550487052) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 8560181070686570725444) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887580933094851559428) (lf 100064886702120) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 1035951072483262528) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 891794095449096212) (lf 129207314768067) (lf 129207314768067)) (lf 1859795)) (node (node (lf 10403111059) (lf 136348502523990) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 7231790284410349322248) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573102740) (lf 7305649331493499338784) (lf 990910679573102740) (lf 990910679573102740)) (lf 3195149)) (node (node (lf 18143888236557) (lf 9150638988642703196188) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309039) (lf 828759097586614280) (lf 4228309039) (lf 4228309039)) (node (lf 12913148743045081579550) (lf 8191210143922015158310) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1035937872303685684) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7305658327697637818380) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1071975465952673872) (lf 15638257865) (lf 15638257865))) (node (node (lf 647179) (lf 1035922481624170540) (lf 647179) (lf 647179)) (node (lf 103915460059277) (lf 1053965471529648200) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 7305631311597431685142) (lf 5302214727) (lf 5302214727)) (lf 7986798647)) (node (node (lf 1237015) (lf 1053928081825529884) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 7305586267904576503816) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 7969885240535582031904) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 88521223348365) (lf 954873077803057192) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 7305766411889671651336) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958062240) (lf 891806190077001770) (lf 123709958062240) (lf 123709958062240)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1117021358502264884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 828747003763834900) (lf 57730333810761) (lf 57730333810761)) (lf 130857656139946)) (node (node (lf 1695879) (lf 900819990092513334) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1117019159478976598) (lf 4228243499) (lf 4228243499)) (node (lf 184723389874192) (lf 1044936278686892054) (lf 184723389874192) (lf 184723389874192)) (lf 1121531562716496056)) (node (node (lf 14563942551) (lf 1116978477548339228) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 6493974564656153624584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625001034) (lf 7969786163542802956324) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522845)) (node (node (lf 6375596059) (lf 1117019159478976552) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8781541966586139164680) (lf 5033746499) (lf 5033746499)) (node (lf 15235326117) (lf 8191327243009885143088) (lf 15235326117) (lf 15235326117)) (lf 3178833)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 1008916279237083180) (lf 15100813471) (lf 15100813471)) (node (lf 1646789) (lf 7010429357724455305228) (lf 1646789) (lf 1646789)) (node (lf 131407277777095) (lf 999917876880851032) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 900799099506311300) (lf 85770967367708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 7822320312737077985344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7969741118750436147220) (lf 1663051) (lf 1663051)) (lf 15973810352)) (node (node (lf 11879456905) (lf 1035937872303685643) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 630578719991365640) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 828753601236353050) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3350935)) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 103366039781530) (lf 7231871349203642138632) (lf 103366039781530) (lf 103366039781530)) (node (lf 1810651) (lf 792724799251415078) (lf 1810651) (lf 1810651)) (lf 3326251))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1116992771199516724) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 6051252709085342334988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 8191327254005001420868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 116557292929064) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416805) (lf 9150639008433912496192) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832722061) (lf 8781541973183208931348) (lf 14832722061) (lf 14832722061)) (lf 991349)) (node (node (lf 14161240211) (lf 126458870415371) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 7969660047360073564168) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 747685504442744864) (lf 47834326425623) (lf 47834326425623)) (lf 3326221)) (node (node (lf 10477894764999764770828) (lf 116553870114856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575583) (lf 7969786148149640167432) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 7969876236634862157862) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244351))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 1053958868151468084) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 891813890684928012) (lf 48933703852103) (lf 48933703852103)) (lf 16712016073)) (node (node (lf 647215) (lf 116557292929076) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1008926177526235220) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 7305649325995941199894) (lf 7449731143) (lf 7449731143)) (lf 16577781943)) (node (node (lf 10256777031044682629126) (lf 7084324429206577840156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 8191029983444245594120) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 8191327234213792120864) (lf 123709622493385) (lf 123709622493385)) (lf 3293463)) (node (node (lf 8117288054694580748428) (lf 1117002666804314152) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 8560145008904202862600) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 101166881570864) (lf 6913024035) (lf 6913024035)) (lf 3162439))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1008916279908171830) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 6051252713483388846100) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7315742765)) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 7969885235038023893014) (lf 6107619411) (lf 6107619411)) (lf 1810621)) (node (node (lf 10805747849) (lf 8486322014807327686684) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 7305631303900850290696) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 1044936279626416164) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277089)) (node (node (lf 10805829787) (lf 900814488306352172) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 999873890375827464) (lf 15235326147) (lf 15235326147)) (node (lf 127558517031076) (lf 891820490707484740) (lf 127558517031076) (lf 127558517031076)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 8486457131592242069548) (lf 123705863938193) (lf 123705863938193)) (node (lf 1745093) (lf 666609716033650700) (lf 1745093) (lf 1745093)) (node (lf 128108608413863) (lf 891817185193279550) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 352267) (lf 1035913683047514123) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 8633977051981774651456) (lf 11611234467) (lf 11611234467)) (node (lf 99740291233317385788735498) (lf 7305703368091958116372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974931)) (node (node (lf 1543675923) (lf 116557292945492) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 5534689829625983565832) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 7305703371390492999706) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 10404368998033136959498) (lf 123155771998236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548445) (lf 8560036922513145774088) (lf 1548445) (lf 1548445)) (node (lf 15101304989) (lf 882806693175001126) (lf 15101304989) (lf 15101304989)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 123158187737140) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 7305631306099873546252) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 1044943972181082182) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611119757) (lf 126453166161960) (lf 11611119757) (lf 11611119757)) (node (lf 11068532859376786292748) (lf 8486457146985404858440) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14765605004) (lf 1044916484390387732) (lf 14765605004) (lf 14765605004)) (lf 991351)) (node (node (lf 46731190509573) (lf 1117019160485757030) (lf 46731190509573) (lf 46731190509573)) (node (lf 11363716796102272647188) (lf 5682272789415183171592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151174) (lf 891813892027105312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 10478164982626875768844) (lf 136347495333928) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581121) (lf 891813890416492552) (lf 1581121) (lf 1581121)) (node (lf 122610177917086) (lf 909818389563260966) (lf 122610177917086) (lf 122610177917086)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 136347495612468) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 7969885229540465754124) (lf 48933166964745) (lf 48933166964745)) (lf 13355938164705535475786)) (node (node (lf 1302673) (lf 126452897726516) (lf 1302673) (lf 1302673)) (node (lf 846771849111306380) (lf 1117015867118256212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 747680006884605974) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583272)) (node (node (lf 12282224791) (lf 1008900885000323100) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 828747002958528520) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 747687703466000420) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 1053958868151468072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 8191237149027105013768) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1859747) (lf 7305793455477668479024) (lf 1859747) (lf 1859747)) (lf 3293511))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 8486457137089800208438) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 7305631310497920057364) (lf 128107668906183) (lf 128107668906183)) (lf 7449960527)) (node (node (lf 3288473613) (lf 954868679756480523) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 666607519493423112) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1044917583902015510) (lf 6107586579) (lf 6107586579)) (lf 210014640652350)) (node (node (lf 14563844233) (lf 7822284264148849655836) (lf 14563844233) (lf 14563844233)) (node (lf 12819341483) (lf 8560009900915381501960) (lf 12819341483) (lf 12819341483)) (node (lf 122610245066907) (lf 891802891542118436) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 10671579287) (lf 1053936877918650412) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8560262102494514708488) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 909835988728627270) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1008926174841880620) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8781316788803793485836) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1044939574134571070) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 9060122664) (lf 1400971) (lf 1400971)) (node (lf 15772016811) (lf 8634031095177303195712) (lf 15772016811) (lf 15772016811)) (node (lf 14698504387) (lf 999900282278887444) (lf 14698504387) (lf 14698504387)) (lf 13651122103079349665842)) (node (node (lf 10134659219) (lf 1035944469373550603) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 6124985639985762959368) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573217476) (lf 7453376403172240179226) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260681)) (node (node (lf 14698111123) (lf 1035951070067343388) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 7231889363602151653384) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 972878685722574886) (lf 1826911) (lf 1826911)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 954873077803057204) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 7305649320498383061004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908967) (lf 1044946171204337738) (lf 1908967) (lf 1908967))) (node (node (lf 253969) (lf 900814492534374444) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 1053952271081717832) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 7010456384819777716246) (lf 5436465227) (lf 5436465227)) (lf 974951)) (node (node (lf 14295408787) (lf 864776894657396764) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 6272568599774962565128) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 855771895499833376) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 86322065875085) (lf 1035927976698888232) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 999900281473581064) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 8191327237512327004198) (lf 123709890961569) (lf 123709890961569)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 128657893703732) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 7305586274501646270484) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962059)) (node (node (lf 1433739) (lf 128649974415371) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 123159932780630) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252492816) (lf 792716003158392854) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136904835801273)) (node (node (lf 10134659209) (lf 954848888547082268) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 693629114774667272) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 7305676355290286866468) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 4228128799) (lf 123159932780584) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 891787498379329544) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 8560181059691454447664) (lf 15772442819) (lf 15772442819)) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 85770966990876) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 1053942375477067830) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 7305649324896429572116) (lf 119310502109321) (lf 119310502109321)) (lf 16040943823)) (node (node (lf 5435957257) (lf 1116998270033264704) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 5682227753418909384712) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 6051252716781923729434) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 14564139169) (lf 8486367050803601473564) (lf 14564139169) (lf 14564139169)) (node (lf 12684976283) (lf 828752500516749320) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253801626) (lf 972867685371740196) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309863)) (node (node (lf 14966579351) (lf 819749695953223724) (lf 14966579351) (lf 14966579351)) (node (lf 1459205866317692932) (lf 5534689831825006821388) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61029808136231) (lf 1044943977549987910) (lf 61029808136231) (lf 61029808136231)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 9150449846254446313516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1614019) (lf 6272559594774731063308) (lf 1614019) (lf 1614019)) (node (lf 128108608643271) (lf 122058139484240) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9740205152083120300038) (lf 864776899422322716) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10920940892388331913224) (lf 1117015865104990262) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044945627757707400) (lf 7231871355800711905300) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1076488969238724782)) (node (node (lf 10805715085) (lf 123158725189704) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 828739306377019400) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 828752501724708890) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 972878684649324680) (lf 8043681221830785957916) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104466222563498) (lf 8781388844198808289288) (lf 104466222563498) (lf 104466222563498)) (node (lf 6241820701) (lf 828755801064947750) (lf 6241820701) (lf 6241820701)) (lf 3244331))) (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (node (lf 3422871587) (lf 123157516566580) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 828747003226963980) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 972885277557784644) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 105562444922920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 1053965470992777280) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 7969885233938512265236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859763)) (node (node (lf 12013723795) (lf 123159933149274) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 7305577260705321746440) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 738678305187987488) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 15944730714125) (lf 954857684640038952) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 7231916385199915925512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 8560145025396877279270) (lf 123710025195727) (lf 123710025195727)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 1053952271081603124) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 747674509326467084) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040041) (lf 8560289168072744091736) (lf 2040041) (lf 2040041))) (node (node (lf 385031) (lf 1116987274648551468) (lf 385031) (lf 385031)) (node (lf 103915728511141) (lf 1117015866312949832) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 720658409120333846) (lf 6375989323) (lf 6375989323)) (lf 7986667575)) (node (node (lf 47830836371475) (lf 1116978477548240924) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 7453160220494521352200) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549287205854937160) (lf 8560181050895361425440) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211543)) (node (node (lf 103914654638221) (lf 109956934729768) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 855758701360300040) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844512) (lf 1044928579018293290) (lf 123709823844512) (lf 123709823844512)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 7822284278442500816950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7010456383720266088468) (lf 48933703852041) (lf 48933703852041)) (lf 130857655943338)) (node (node (lf 1433759) (lf 100064618528822) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1035951074228093018) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8191210135125922136086) (lf 1728595) (lf 1728595)) (lf 136904768684216)) (node (node (lf 12416376969) (lf 7084369465202851627036) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 828750301493461000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625000986) (lf 8560081973902582349860) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178785)) (node (node (lf 4228112407) (lf 1117021358502264872) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 909801896888844296) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 891817192172601406) (lf 15637979301) (lf 15637979301)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 954857684774584364) (lf 10805813393) (lf 10805813393)) (node (lf 13490495621) (lf 7231790286609372577804) (lf 13490495621) (lf 13490495621)) (node (lf 131407277777063) (lf 1044953873154637912) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 981870489734168604) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 900825484362317888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 8560036929110215540756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1949872)) (node (node (lf 11879587985) (lf 1053952273028038728) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 7969624018563054534664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 7305658335394219212826) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3449251)) (node (node (lf 10404098780955983101962) (lf 1008922875233206300) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104465551409306) (lf 7305658325498614562824) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853149) (lf 7969786164642314584102) (lf 14832853149) (lf 14832853149)) (lf 3391789))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 900825483422728244) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 6125039685380314759180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 8560262135479863541828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 9060401192) (lf 11611021453) (lf 11611021453)) (node (lf 59926672416781) (lf 954873077937373256) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832672909) (lf 909808493958610964) (lf 14832672909) (lf 14832672909)) (lf 958549)) (node (node (lf 7748434236364146507923) (lf 136354475335800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8191020976244990836744) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 7305676353091263610912) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 10478164982626875818004) (lf 15032811560) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819292335) (lf 8560081958509419560968) (lf 12819292335) (lf 12819292335)) (node (lf 123160269373598) (lf 891803991053746214) (lf 123160269373598) (lf 123160269373598)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 1117009263874179124) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 101164465651724) (lf 57729796874311) (lf 57729796874311)) (lf 1925227)) (node (node (lf 81605370723245044590002182) (lf 9060401204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 9150566961834990714964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 738672807629848598) (lf 7449862223) (lf 7449862223)) (lf 136356019617974)) (node (node (lf 10256777044239291965446) (lf 7379472334386467536924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 8559964864919107715080) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 6494001601647080685604) (lf 136904298930389) (lf 136904298930389)) (lf 3326231)) (node (node (lf 8117414157133615939732) (lf 116554004594728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 7305793433487435923464) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892579) (lf 1044936280431722544) (lf 1892579) (lf 1892579)) (lf 3211591))) (node (node (node (lf 319495) (lf 9060024331) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 8486403093894271664182) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 6125039689778361270292) (lf 119310502125765) (lf 119310502125765)) (lf 1957999)) (node (node (lf 1187857) (lf 900825487650652224) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1117019166458445926) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 8191246163922941165590) (lf 5839151171) (lf 5839151171)) (lf 1802428)) (node (node (lf 12416458901) (lf 8633895967397272535068) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 7453205256490795139080) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 1071957877390688292) (lf 122610379350219) (lf 122610379350219)) (lf 3326241)) (node (node (lf 10805829783) (lf 954857684640104492) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1044909887320621064) (lf 13624729795) (lf 13624729795)) (node (lf 15168209060) (lf 107764488208452) (lf 15168209060) (lf 15168209060)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 8634031084182186917932) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 7969660049559096819724) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 8191246185913173721150) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 954868679890862144) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198019) (lf 792714903646765076) (lf 13893198019) (lf 13893198019)) (lf 974899)) (node (node (lf 1812111379) (lf 123159530496084) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 5682263782215928414216) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 891813891624452122) (lf 121510599237829) (lf 121510599237829)) (lf 3178761)) (node (node (lf 10537361555) (lf 1116978477548617756) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 8781397851398063046664) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 891813892429758502) (lf 1810645) (lf 1810645)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1035933474257109044) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 720652911562194956) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273269289) (lf 8191327255104513048646) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6346382602072256233604) (lf 128652189450280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 8634031099575349706824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120959836651660) (lf 1071938082557263892) (lf 120959836651660) (lf 120959836651660)) (lf 8121147495)) (node (node (lf 46732801187861) (lf 1117019159478976523) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 5903633718300100444168) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038939215151126) (lf 101165807829024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 88521223397525) (lf 900819985864507432) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 909828288926007304) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212121) (lf 972868784883367974) (lf 123710025212121) (lf 123710025212121)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 123159932780596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 999876089399083020) (lf 57729259986953) (lf 57729259986953)) (lf 13355938164705535279146)) (node (node (lf 1433745) (lf 126450682724363) (lf 1433745) (lf 1433745)) (node (lf 846773498580074636) (lf 8634112170965712289876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 8191102048734865047574) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256)) (node (node (lf 100615985488019) (lf 9150359765465805717532) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 7231817306008113594376) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 7969741127546529169444) (lf 136904298930377) (lf 136904298930377)) (lf 3277083)) (node (node (lf 1302559) (lf 1117009263874179112) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 8560172030501967134728) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772475619) (lf 882802289357127728) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 1368199) (lf 9060401163) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 8634031089679745056822) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 720657309608706068) (lf 119310502125705) (lf 119310502125705)) (lf 7449927759)) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 101166210785318) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8191327228716233981974) (lf 14698586323) (lf 14698586323)) (lf 210014640521278)) (node (node (lf 14564139157) (lf 864776896133988380) (lf 14564139157) (lf 14564139157)) (node (lf 12819341467) (lf 8781370829800298774536) (lf 12819341467) (lf 12819341467)) (node (lf 122610245001371) (lf 7969885242734605287460) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 12819095707) (lf 1116987273641361452) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8781623031379431981064) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 108863999836230) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1035951071141085228) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 7305586270103599759372) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 891820483728162884) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 9328558120) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 9150539929242110165056) (lf 15771984035) (lf 15771984035)) (node (lf 15772246211) (lf 7305793440084505690132) (lf 15772246211) (lf 15772246211)) (lf 2023651)) (node (node (lf 10403094675) (lf 15033491542) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 6493920521460625080328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 891797393983979546) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 1053965468576858140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 7305676339897124077576) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087639) (lf 999900283486847014) (lf 6376087639) (lf 6376087639)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 109956934729780) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 738667310071709708) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712016103) (lf 8191327257303536304202) (lf 16712016103) (lf 16712016103))) (node (node (lf 385041) (lf 954857688062918700) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1117002666804428872) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7305604289999667413014) (lf 5436465223) (lf 5436465223)) (lf 974935)) (node (node (lf 14295474325) (lf 900805692213231644) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 6493929528659879837704) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7305793446681575456800) (lf 48934106603593) (lf 48934106603593)) (lf 3227925)) (node (node (lf 103914386186389) (lf 1116992771199516712) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 1044936277747367944) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095064) (lf 8781695105466144456742) (lf 123709958095064) (lf 123709958095064)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 136354475212852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 675621313334919188) (lf 57730333745221) (lf 57730333745221)) (lf 131407411962027)) (node (node (lf 1695883) (lf 128652189450292) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 126458870415446) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 891813891356016662) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136905708339416)) (node (node (lf 14563860629) (lf 123155771719708) (lf 14563860629) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 7969687068957837836296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554312) (lf 828759099465662500) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391773)) (node (node (lf 6375612447) (lf 1117012562409111592) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 7969885227341442498568) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 909823887121399856) (lf 15772442787) (lf 15772442787)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 85771235426332) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 1008926175512969270) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 738671708118220820) (lf 128106595131529) (lf 128106595131529)) (lf 16040943791)) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 5903588682303826657288) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 6125039693076896153626) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 14564139145) (lf 8633941003393546321948) (lf 14564139145) (lf 14564139145)) (node (lf 12819259563) (lf 7305649318299359805448) (lf 12819259563) (lf 12819259563)) (node (lf 990912328639266970) (lf 1044925280483409956) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326247)) (node (node (lf 14966841503) (lf 1008906383632285740) (lf 14966841503) (lf 14966841503)) (node (lf 1459212463588810756) (lf 5682263784414951669772) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 108203214782563847118798918) (lf 1071965575314260038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p36018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c0358733107e1d247ce814a9fab0a8c1874fd3812a3d1a7e8c6150d153f3e3e687168e1301ac04b87091f513f363a987ce9f97026404f84b49f3f0f947cf4fc98d5a399a797cf2f019d3c161718f048fbb21443ee4fc7813a0bbc076472f80d6033c397884f0e2e020c0038f949f8b0c6c0764fc39e8612d27e0c06b1f813cc60678f3102993f0604080090855129e04f84a69f7f028425a4fbd80ee0bc40764fbb88ba13727d9c1e301263eca7d1c06b1f453ee61db89729f6f0cfc7884fb589b616d27d9c119067e3d1a7d3cfa7094d3ec601f80a69f5f0bbc3474fad9e921e1a7d4c4bd00d60f947d44fab80d63ea6228842c9f4b3e940674fa7805a03b27d2c7331e92020a7d1c00901011ce639c80ce9f4301ac0a64f9f8ca612527cec33904c53e6e7a487e88e0301ac3804f998e5e033a7cbc45109b93e5678382589073215c41c869c9f2701ac137804300fd3e4618c83d69f1f3d243cb4f8d9e02021a7c5c0f904e60b747884f89905e1db41044f87876e0c4a788c06b1e72205c3be8257002a001c7884f3980d61c7c3a68f389e5f3cbc12e47af905e1eba78cc0cf1e32082a7c2c2a3063d3e0e79987549e37006c0678f1b0df91e2e40b878a9f030bd434347c7907e1f1a3ebc7b30fad3dfe40b87588eeb1dd40674f7d80ba0b0c7bdc22b048d1cc639880ce9ef30bd43454f779ec60efa7bac31905a51d5e11487569ee73d243934efb80ee3bea145c09505153dc67ac82831edf1e044244f598d5a3d627b6c309077d3dae098853d03053da63f787b30e593d9e26184e29ecb0424164831e9e87026408482c91e853d8e42287b88e0f205c3834f6185e2098a7afc6d51ebb1bac421885710a91e0641a87808e231c443fb4efb85e23bea7adc2130b8d3d6635a86d49eaf0c04347480990ae20227aac66f0c4d3d4e18186311ea319bc3464845908e211239bc737019d1fce42b87f29e57041c795486190c621847744f4f89b616c2386c1050e193bfe06a80db1dfd3d36181868e8f0b033c78d87848f07213c3c14779907e1de27a5c76b1e9320fc38d4f4580de09cc7a24f4780da033c79881509e6f1e1479b830e9e8b010403f472590a21c92781cf03061d3d0e02e80b69e7f21443c24f2f9e5e1de2796c06f1e7d1dd6397884f0e451c3604c8053016d1c263eb80cf0e1a1ce237dc7750efa1bec38487170faa3cb23e8c733019d1c06067872f0e661bec38087170fa23cb679680829e8320fc3e84f3f844a096279ec3e50a5e10ca79dc1190e093ce603f800502953cde42887949e6b3cc406747058e0a033a799c83f0e913cc63a48f2f907e1cca382c7050e691e6638487989e5b00242164f2b8132071477f4f29909e1d12793c06d008603e4792c07f1e03033c78087168eaf0bf403b834704c51d2e41787568e0b1c143a5814a9e1b3c343ba4f2383c2052a790c84f0ee91d4e42887529e3f134c2da47cd909e1f3278ec0cf1dc61cba78dc8510e613c6678087669e2f035418f4f15819e1cbc37d876704113c4e3a5882f0ef53c460a5807f1e1f1d14786c84f0e2d3c2e3b4873d90a21cf2745c09f1d153c26384877c904b215c4124f078efa033c38487369e0b089412b4f03819e1e4c780c84f0e5d3bfe02d80b69dfb01dc17e8efb8452098a77cc6b50dea3bde73186d29deb01e41f3843c9de7009401c82468e2b1af437a88610e2a214e42986ea9ccf1ad47334ef188161eae2cb851c8e271c4c3d54eef846608d435547118e22212a776c0ad09713bae35b86330da53ba635a86f69dcf210c3cfc8570f3d1c3e422870f0f720ee2772c30307713b8e37d8ee18fca137a76fc7bd07713b7636184270a693b6e365836f0dc53b66117803a9daf1b0437b47a590c61e9276ac55d1d853b4e1ca8e6c9da3163c37747a18f420eec38787b89d9f2184431879c9d9b0ccc747c6eb1d1e1e8236bc6ad0dad3b2e2c686ee8feb211c3fa4807900e218c3ae4ec990c6201a763c6430dbd3b16087831e9d87193436f47fb90c61fea760c7611d7f211c3d04ebd863a0c5c0764ebb8b3602b410a81d09d7308e417d82a09d6f0e643774eb585ee0a82759c597082a12c227ac4eb09ea0fec00d87c3109e1be2758c58d094212c2757c6c107420d02756c6af0a7e13a42834eab87120e3404e822b05f20a82754c09f09a20fbc2534ea79d4e2fac2278bde9d4f3a745f7845317b93a961c9838c9d47035406c85ac9d43135c0fe85ac9d3f0e5c3774e9d88ca11345f1443980f210e274dc009000a000425f844d0a5610ac0a68e998fa63a5e417874a9d2b10ec749c6070c221aaa748c0df01ca00ea747c84710b108be116822f0d553a3603c84d108713a2e26984a69d131a2c34982f51d0f136c0764e8582461402741c59309693a060f985ac9cff12f42704811909e204273ec593097139ee06980e1043539e62ab86e69cef039c10d4e7580e604340464e7380e611fc04645af89ba1f3442787e48b5716bc07485aa9ce3166c1cd86ee9cdf0e64736c59b0ddd39ae2c986ee9cd318847294e678daa399637a8e639082398643188609cbf1a8472ec36f0ab61b8a72dc12d033d396635286a10c56189417f82629caf1ab435d86d69cab13e427d803a9ca708c417b826a9ca313b42b24e4f9542150c5484e4d94f6150c5364e4b84a20a0a369c6ad0da5) (ReplayFast.packedGroup 6 0x16b2861c06d0a5e215c74c8150a183011c03680f3217a213c85fcf290e4542f60d480a2a1770b7c1db83a6a173011407d827f08c6020a85bc5d70cc542d6022844b085a42ce7e78080a16315d472d50af8bea19e2856c5590b8942ae0868e7380b239ca854c6ab045e429e2e9803aa14b079c19f814aa14703dc02580a6a143015c240808c8e0f1c1c12c509f85c6089419f8f269ffb177c7fe509d8ac216b284dc0370242048c22086178c2e18743555075807e41d21f9c3f307e21aaa3c2c09505ca1e1284cc5930961425e7868258a12b0f3c377509385960724386509185e6043c1e5831ea11f1ca4052508d843e3e4c78682569c07130c25f8e031bea1834845c47108754226260881aa10f06a482d5085879a1bba841c03f08ba41da840c46720ff020483ec7210fde138a83dc5d10bd141ae1d9839520d541e617a831e9fc301d47f050779f0e020283ac72301491cae3c5872b106541ce1658e6aa0e3130c40d506f85ca1d443c1906f002a0a3a837c1e3031d41b616586eea0d70c9c1c65069875a03b2833c1ff1d0d41961ee842aa0c719f40765061823a056282fc5f30875417601b8438a0b7082482cc0a50e4a1da282bc259003210b282ac35b06a61aaa829c4d708813a1e1808e86a0a3135c21f504f8ba219a2826c73f0e4d412e1f3904989ae10e2823c727014941163f784e4a0871cec3b38139040e4106198879f0f6e0ee281fc471087140f63068440a0770b34377503987ce10e281bc33906e540c640d87390e2e1f5c81850359f361392819c467010d40c60418009085540be0a68f290e7540b62978150a057141409d50298342050a813c1ff0b5940961f38440a04700ac12350218f320c4a80fc5f3088140762cb86eea0373d24041501989b20f9c21d501781f6119c7b3501587ba10b2809c4d901d940463bc87e8a01f017408382cd201b071c05b500b86020eca804c5350ffa1a72803c11903b21c8c3a8818ea00b3fd403f4fbb81463e243944fb38e4a029a7d8c59304350fb61f683eb0d553eae15180b69f43079440d4f9f80fe3e667878f229f2b0cc41a08f8b8f4a1e7279bc2db054a088479b828c9f0f1c6439280a49e7b166c797c1c70ddd3c9e782877706cf3cfc147435f86be1a8c1b3473380ee1cca2d0c1eb0b411d2604887489dc701bc7ca44f580de3cba279c4f309e93a5603c8e948e13131438446fb80e21bea753c1db1e4d3a7607e8fba90c71304271485f85be3e1a42ec0971f3d216e1748fb290af131c79e48558c623a9a428ce4f1551213e0ed8ee28eeb01e43ba484783b63e8241fc1db1f1520d625f8faa906702447d8483180c2091a417c4671d39020e035808280ff01ac03f408580d60212040c06b0101021e0358086831f024c0c7425780de095a053c091014d0a3604a828c8323024c0c8419581260652217c071085d10b6038842c814702440514491812e1242215c071085510ce0388432886301c421841938126064a12dc06f04b5097e037825e84b301bc12c425d80de09720a8c06d02a10536036814c829f01b40a7414b80da052a247c097091d124e04b8492814b024405240a9812202a219ac6b106690cce3588332866f1ac419b450b8d5e142a287c6af0a1d1436357850c8a131abc28443318d620cc2147c095051d125604b84948dab1ab436a46d98d5a1b62283c6af0a0d1ea642387a8905b215c42a478f90ae1e3a3afc8570ebd1bfe41f86fe903f20fc40f473f907e1cfa40dc84f1f311be642786f88fb7213c41647c1909e1f6a3dfc7c10f7d1e8e3e087a28f231f043c847658f821d92406c81b10191ff640d87fc8fef206c3fb47d990361f623b1c81b0ec520a641a8828903b20d440e470b90c61c2a411c86310451ece3d9883290331ecc40c48058f6620123f7c7b30fdd1f2e3d987ca902f205c4184821902e208240ac82f1029200e41788028edb20bc3b646fd90a21bf23e2c8510f891dce42887728dd7217c375485990ba1baa42ac8550dd520f642d86ea90772164375469d907a1a7241bc83b0d391c2e41b869c80371c2c00d47038e06006a37fc6ff00351bf637e801a8df31be400d500383c60b941d34f0580de3c12791c11900da3c8a7ffc1d91ffd3d8603b8f609d73027475c4eb5813a3ad2734c0771cd1098e03b826284d701dc135426780ee099a132c07704c909a603b826885430274150443b80f210ea0acc07502b102de04c80b6811b01cc0464e5b8136396a0cfc09b033d10f603c843c887f01e421f4ec78d923b1a746c3ef1d1939d602b8e749ca701dc72950018546091a7ffc093022e068c0c74ffd8bba00ea38dc71b107e1e5c7c34f4581f63d120e6c397059d072e0e686ed03953fee16f80ff076e0c327fcc26d061d3fde1db83109feb1c6c41f876b04113fce3f284e08b43167c2d08f46888301e42204ff183e616d27f7c5bb1fdb07cc2d94f7f87260e2a3d8c8170f611df67bf877c9fd71bb41e947e38f661f8a3a8c84f0ea13c1e783825e8e0f006c383877c9dc704540a547459dc61d127f4c4bd09b93f9e1db820a9fcb07747f1c1011e393f860f780ec9fbf054c0974fdd81aa03642da47858f0a0a3a7edc2fb0d0d1cd603980570119033e39a80ce9fb3059c1b44fd78ab2171a7cec10d0056008c3bac47901191d263ba80a68e8320bc3a0473380d6)) (q (ReplayFast.packedGroup 6 0x31b40d28c02a2bb13ac284515b8a12456619987f98f461fe28a8c01f0062091a858c099013a0b52302c6050d553dd604c809b19fe318c0d48c2498e7131485847138e261b52619c099013a3dd2614cc2922a231cc0d38c32985330a46814c678f46319a8abc3e5220d1c4e389884ca2ab00fc0408f7310651fd63fa883aa2a7397c2834c67909a1b52614cc67035230a28a8c1a3034a30328a7c2f7046209928a6cf0f0295452e178914485631ac43cf882d05620cda38ac66d0ce21c528a4c23704721aaa8a3c09505b61cda8a2c22904c9450e037821f0df1422e1f3908aa283043c1e8831ea27f13241f285fd086544f62fe8430a27704647985139812e131c40d513784fe368289ac2e903d61f42899c0fb01fa358a898c64f054144be08781f101d944b6087912b83e603b2894c4d9087d449e1778663054121864308840a16742cc2155125820e30522bac4bf08a215d42184f378ca63cda891c03f014944862b1848ea23f078408c818ea057013c815511d813a0be4076511b8cca3aa288cc2fd04c5445e08a811917fd441e37e87189e6301b47984f83822a069c0f0818f1f0605327d6cfad0515441615390ef844a0a2a873c0650075435e2ec90d58d9a1aaa79ac0af05a53b2626685f5085924de07580d904ca008c046493383ea04940ac480d89a22032496c1db1e6a053a3dccebf0f7124a61d48327070d24762cd80b503a9243673086f2912b08642c885c6901f09446c9456d8b22147215ac6cb0c8e1b82047c933123a24b449490d5112a024c048808f101e1d94883408f856a24dc486856d10f6023c87385c70c9a3b22499c2b5126e15544968591126524a686a8895056a24dc2c38585123a24b4494854f09ee3bc42b650d59d7624b2499c56d056a24dc208864b0a3a248e35285e8921b0ad449b855b125923ee27b8ef091870be41d9486b89ee1472406c3ef087515b640686ef126615b4098890d0dda435c350851d12462474274853f0d5e435447d8509118621ac72f50d7856a24dc32386de926724cc46190d5901a43c2499c415123a203447d890d07f2105448e89330d5e397c87749338dd221aa2b6c56d125923ae36f869f0bd5235e32390e290d70ad449b866d1266191c2e886df0bd217ac36583f9047a248c4758ead11ae1fe419187a3066115b62b6891d101a0ad449b8093012e21ac86a89290dde435c1c988c30cda24cc32385d10942171c2f5900f1d05435e486856d123a203437788fb0d5e248c274853f1cbe14241ca90d71129397e3fb885890d715b448e880d10d623ee2c3910490d7203c3b2809301221bbc1ca88950362080c2e3480d8b2624b22b6c597222224a428f856d124620342cf886b0d7e1a8415a8937125a397c37188eb06e223ec1d086f6a223162c27b851e8cb31ab4416456d8126025c27384f70ada24a215ac6591086202449690e70dde0ad432c8843101224b488b90e7108239843af86b50d5a024c04b809107260e5441688c3112a19b40d889330406170c2ce86f30ad219bc49484a12221445e87386ef072a22542c28587125243d448e511589ee148a889c6490bd1442e05a84b8a20f435c0d950f589ee437e20a85228cb319644964ec98d26043c2df81f31d11196615a859321ee14f432c890d0a8a247420a85248cb343dc29e8593056a103429286588ebb210c87b42b58eba0ad448e8587112a24b476491071251196648e854112450ad6764892909ee1d742c086b5027e0ad436b853d056f105428e42b58eba2254764892909ee160437481310126025c0488095108621043af878f104a39840d686ef0726230c15b82b5047a437c25089330cb21724870c4150bdd437e3ae8ec91252160435a85790b3a1bdc1db90e09d931d742c28583112a04fc48e456d8ada167c491475d8262024c048892d0eba06cc44a8ebb8b2a437a3aecebb125204c404980970ec21d747648ebf0ad61a6c87a4ebb9d7624b4098910aa21b0a64752510b8d5a21643b18093012206cc8838894a213150487d85089d7724b42c481310126024475d84e709ee247449185410a121fe43b281b3220b437c44a4ebb925a16240988ebb0af244243774ebb8b3a1ad475d88650dee0e74379866f0b4e16a42c4887b011e024c0489107112a06cc3b08ebf220a442c2bb910d070e4444461829101da02bc74151118cda24cc887c5d10cc544361c9837d1186199c3368932a21715fc1c491098726230c33684a11265441e2c490de9d77169c2d4809301221d7c3cf81b3112a066443d808f072a44141c4838d05f23aec0765105864243d2881c39d071144062c684a10af143fe3b18858a1fb175401d50fb8fee43e642586d69017202c3fac7f50a1143de35a86d6a1eb0ccc46b50a78baa429a879c4f70af13f1618a8fc4a1e30e4c37750d58b064352877cead124543b635c86d721d73d8c1dd50e98aa216fa873c093012e16042c485911252435448e50e585321992871c5d10bd543861c888faa1bf0e5437750dd85320e1a86dc3190d1d436611582a09ebb3d7436b50d7826e235a86ac4eb0ad5434e03787d51e823c24868c7d100220962867c099020e03b2866c021048d432e37684b0a19316342bf50c787ce11bc21c48378c02207441b50c5894e0fa473e50b187ca115c7e7c42d0aeb3f3c041421589ae07b48588575042a) (ReplayFast.packedGroup 6 0xdf46494b1b834a413257ac07300ee2c7417582dd16661a2458f49218e1621021e0c07316420f0458c817d0c5f2cb42268b2a878301cc03b8b1d165e01d458a8b2100f201a410181db030614f48e985b70ab6154459591bb1f9e12fc22784450202179c2f08b1b0dde087c57a8b330bfa0bac490862f0d9a0f04591833f10e23c1a57ac07300ea080c0c18b2b0aa23f3c0808445089e12fc2ad853d162a2bd4213863d12412bd6337807300ee2c7403a8b1515ea01a443b892523de399a490c9351236248429685330a161c4436951d380e6474c597520b8fa63d0474b87d1001e05325d7c44917a12e562e785ea90972ebc5ca47d98fb2212a904c1771771481e1748fb6969b096419c8b4ca40b35f41378db6a3a311548e8520381ca038403c85b31c6d474607291d11c8d18b63cf83368c5318b434f86289be337c4231844b1bf937c66f684571be148066fb91ff889637ba0dfc029003a06fc0a151fd8a32157a8fdc13b0a06157a826c091007e029439387231e923ccc40d807f049a052a682c1a9209930ae6158d05034e30d2615c1a9034630aa8fccf29029547de437881aa1bf165c86f51f58d6a1bca8f9c4a10cc547c6165831ea3df0cfc174892c9c8b01cc03c8e44a3db13dc2d651eb888647a63d4855ea3cf0f9424751e583c244ea8f1c0e100523b4c0cf43c181c603841e083b2a3c3210c3cf8330962f2bf458c8af9034a2c5a57ecafd15fe069c5a84afd8352068c57e504d814a413409d51df80e6024404b8b0709562eda8eec2eb05ba2f043448ba48f53191c3d451cf9c762ed28dcc07900e62ed42278bbe9f9f01e40398b31089e2c9a67cc019000e3f3a5a7c07900ea01cc5a7844f16892dd603c807316ea113c5b64bf9916224ac5e691b88f531ea467c91d317f133e68e78cf8a3b7011404083fd0f8a1c628ecc8ff026e22228ebc1db103546ee03c91bb23ab114422e8c9ea37701e40398b25964e111459250b58c86475271dc45108ba37b21b6c6cb06da1b825fcc07900e62fe471d846917c12fe6228844f17f133e68e98cf8a0833e4c38b825510353b6e274850699f333e43d4807900ee01cc5f98dbd1c6e114476d82770c8e391a76dc07900e63b6a67cccf911613b6e6c588a899f33b6c03c80731b1633e26d2c323208133e66d287a900f201cc67c844d08ce39168e98be09c330f7485a4da580f201cc6d28d8b8c9a12226a9c07900ee01cc5c78d5304f2362a6d2c7a9120e355603c807700e611342338b8e99df01dc0398b911aaa09e46c64ce7920e14fc48f47a9a3a61ea266bc26d04de2eb25a6c0e100f201d46798e31067e17f470c900b1c89239e1ce83688f531ea472087a911ce23dc8eb807900ee01d45a68cd719de11541b78ce7115233e64728ec72375339e03a807919de01dc66b88f70c9a33e42fc82771d8e22ca5e6c8e9125609444584b4d80f2239c2958e3291ef01e403a807317e62d342958be091cf475c07180e11b4a23dc1b8836f07662f3447348f78f52475c6d288f706da22bc47382511d8e248247bc07523ae038c07088f723b20dbc1d988e70742339a8ecc8f723ae36941b788af11ce233c139826f067e0cf48204da581c6038403b837106de23dc1d988e7074236928ebc07323a62ef43d491d300ea01e403b8e0d1bf6338c6cf84550a56240476186c90d96475649088e704a222ba8e9c0e523a303842d94f1384be3c4c0a84bcd80ea01cc5a6833f17951ea63d480e101ca16cc36e8e068f53038c0708bcd06e20dbc45883b311d201cc47c88d107421ea25e6c0e101ca16cc5e686e10d92247c8e784271255473e2ae8906a39b24ac213891e979b01e46fd47a986461b0476b886510ce1e7c3d48331068209bc1388bcca3970e8476b91c98772471e3df886c975f09b45d751c5873602d416b491d873624728e1c427115d470615d831ea37f01dc03991bf2382355413b8b80a38301dc039827104fa2e428dfc07700e62fbc6dd826f1afd46f6139826f1abd46ee128890aa37301e403b8637084e36ca8dbc07900ee46d62e7862aa36701e40398bb504e637227e0c71d0fa611447e050bb83ba42ea37dc6fb04b146c635286a9047546be15091ad864e46ae1c98388a3530f74223842aa34f087c8d2c2eb04b1468e26e901ba0361fa28d0c4d90875467e30a9144a33b34ac2288d2ca337036406b8686a3333bbc13147e1892219e440b87e0a32f3b4c05b51958ac606528c9c09501262e841c18b5ca32301b40f48736a31f041c0dc80b6a31b0fdc355518b85c6097a8c4c12902b1461e0f381508f1b0414046430b812e194c112830b04b2461c3bf430b86160a36146878d230f1ecc33c430b861645868b08678a30b43ac36c4929872224a28c1c07500e608640c1480780ee099401880ec8363201c0d8515b87221bba34ac6950d2e456a8c0c5950b8545fe0f8911ca2fb128425b51718b9e45c2149c5d105261992201c403082600ea8bdc3a1077545e62a891109be737cc5e0844b1bfd45de6c38d990ca6368a8bac2511b4145ce01f8748a12f425c0415169813e02748b451718c8217a28b7c03104c545b62c98fca8d3b1a743fb8506a2d7166c25a51698d3e19a28b3c82d0eb931c641688430db131966388c65034a302a8b2c3330f46213436b4c33872e30ca8b1c3230665458640b8736a2bf))) (q (q (ReplayFast.packedGroup 6 0x317426589270a3601dc03a8b1508ae32d462f8c8b03d2109460a84af095632bc58c8c97012e01a47024b1981c6034c842906d063d109601f80f1084a325c58c908500ee322c07180d300d20c7c34482a3196e0bac3a44b1980ee322c03a8c5f01c201a4014859b0b1a05f40cf8c770c5e31aa212c0f1007e01dc645806904e610945974b1580e62caa57acc5d08a2249c227851b037e132c0398b3115ea01d458a81e900d205f458c810109c21f9489c881b165202442558af898bb06fc03c8ca718ba3292644c5170ddd317603c8073164e11a46558c8900ea31740f484c101fa01a46518d54992b1fbc2704c8980ee01e464482dd05d632543448cac994701e40488097182212ac6514ca7924e326e0bb851a993303840148c7f872a067a317c0f90c5d2c6e3d18336924f146c03c8073124e14645908c9908a2326a493c0730a3606fc03b807500d22c6c265892719362ee46708d9b08ae07a42978e090bce05c46b58d37008609bc07c807f0e2e1f34794814f108e003c00b90410865249e0df8b1b124e01cc28d859d08a22c840b885c300e601d468c8b409637146c03c8c991bee05c40398079176a40a469a4927837e01e42c9858d0952478c63f8b1b1bea249c68b4c7f80e616348f184a90b262edc5aa89278ac6249a58dc01d0a36145c2cd802908a2050c64d48318d721b5a317c1191635146e41881bf0b3a01e45dd862f194e32c46598b2d0782146c718845d18fe388228dc44300f201d4673846108ce387c675851b0a522452658c59d194e110c0398cb119ce11542268527088e245428d8bd09963245c03b80751f9e112c2288e271b6e33cc2f3852f1afa09bc4574ca782de1712418c1bf0b3a20c43178ca719da32c42df8fce996333b42ce8527196133b603c80730b3a01d45ef8b450a5232c62df891e994f2eec03c807519622cb4676846719d637642948ca699db01e41e08b2d0b3a01d47188ddb19da1174260827305ba38842f38b1f0b7e05bc6a288791d4d32c603b807508aa11446db8cf31962378285ac6d51dcf3b9c1994e0581f609cc16e881b1e621c5c002807e9bf31c5c03f4cb18a5e329e13988ae98fb24941b790b4906320c4317c0790c5e31f46538467194931f622a8451196118be03c80730c5e2c9a418c1bf0b3a00ac37785bf106231f46598fcf0a4e247a63ec07700ea31f422a845119e6481429788ae98fb01e463e8b2c977701e45dd8df908aa11447024df99bf238e62338df6922f01e403982a910aa245c2268bee9c4b38e4710846b1c4938e623084631c714746225845708aa38ba154c45505513f3e03a807316963466297891e996701e403a807317be2d14294891e922f01e4039885517e90aa622884571c8506fe48b85931f9e346422a84510552245c0df8cb31c0947361128ee29a330aa448b81bf1f9e01e48e684671a3237da8e6c0791a3237e2796c2e31e5920c61638830a2bb09bc846504d860609cc6a94fcf837e245c1548d19177521864308f589a33164c659c16f0b8d2eee03c8073176a2eec2268bb8884b0b7410f82ab0e92029c21287270ef209625d8c1db04150f0e6339162837f06fc1548073078605dc5de43c38552245c0df8cb301c6034c03b80730b7616dc68c817717162d9c3778fcf05c60ba416e8b9b17622e9415e83c3063d3f3e22280731766477c080807516823c1e0ed84bf00d2355640d8ff29a330aa40df8073241132ce0df8d550551324e2c1915c837f0aa40df845d07f2324a0dfc917055201e403b807500d232cc2dd85b71e0e03e40bb85511f9e1bbc0df90291bee338468c8d9b08ae024c08c8e090bce35ac021821f1f261c5c79486f9083e211a814c01d01f201e403b8075005211442348cdf1bfa365c0ed85e71ad23e4c38e876d205208227e7ce3b1bdd3c1e03c81771ccf34dc2288d349be334fc2288d40996701e465981771bf532ce22881771c0d32467fa8f92922f245c8e68c910f520aa422191fd0552245c6488cb300e637c471acbb3088a2ee26f8cc9102ee0aa2659c7a9088601e431e817723fa37c2649c07902ee4802648c9171922114422b84551966324c8e84c9181ca03840398c910b662fca659c44b1953114471349178f5224bc03c8073195232cc48b854523d636c65ef8d779c4211747184cb39aee0aa46598ca900f205dc71d920091830e6c4604d77855232cc6aac07900e605dc5da4cb3995203940708079192238dc2cb91ed0a3932a63d4892f0886105448b85450abe480a649c0770bce48144584c918f5224bc2a1891e98ff179c63ecb23163d2cb603c80771b6235546d74b1f9aee119c6ba43c18782119c2348e38878338c42358e3485530f0403c8ca5055201e40398b2708d232ac8dd80771912179c5918c7c85530f0403c8073164e32942348cab08ce329c07e91bb195201d462e80771912034c00e85bb0b6e31d40ed85e718fa1bbc021821f04de3e4c38c871d0ee61db412082090546068405b8c11034a0aa4634837d19210f061e0845108ae32d41e08b1f16592cce13988b0965b112c2288ca1165a2cbe2f38c7e965b01dc6458b2384de22c258fc3c10896115422880d300ee01d400e8cb318be322c6508cb10b7616dc63b80f903b6179c63f86ef0086087c1378f930e321c743b9876d0482082415181a1016e30540d282a918d6) (ReplayFast.packedGroup 6 0x1fcc28385831d96223a5f2c1db01f23fd25e6c46d037e03e4069807900ee01d400e81a10352068c5e68daf19d6314c68f81db016e0a8c5f28f43057e35d46e28f93043e0b8c7d64be580ea01e467580771b5e37645f28f4504e63edc38b8e150f060e0c8778dc4989312bc3774bcd837e03840d0802908da11745e6819f11623b2a61ec58d0969307e07080291d96067a5f2c07905ba0ba41718dd30706370a5e6c1a301f201e403b807500d230ac6878d17197e346c0ed84af0956347458c8097097a34547a282dd1e0122c623681bf00f2034c03b8075003a1bb445885c3187a2f340d081a3183e11745f28c2b1a1e346c05b84ab058a0b3468e8d171632344c6848097097a32fc5c78c4585c63a9a60fc07918a62fe468f4bcd88da06fc45886ed0b8e170c2ce8bcd01f2010403c807517ca307c03f871d0eda08240ed81d9197d307e1cc839b01c6034c60f4be599322fe45f24c3d8dda22c42e1859d0b8e06fc0d4839517992f962bb8e82979b14f42a8855b1116223444b84e90ffb1ae429a87fd21f122c66358be5037e04c403c88b1039630ac44848b18dda11b45e688b1171e42145cf4be588da01e403b8bf917ca311461e8b33189130f603b8079188a1bb407180d3210a22c418f826f058e30f2635c1bf0262317e03a807303012f960df81a917f22f94236804103b603e407180d31f76224480282a30732307e18f8b7f171d2f960df807900ea2f9460f4bf981a600740e18c5e97cb06a41ca8890975340dc8604b9f81c6034c8f84b8fa09a01e46a9826f1ac12dfe00e90229033038c0699085063d11b6039807900ea2d140df8bb508da20645b681db022a0534799876b17ba040410481a103522c2c039807900ea2d140ed8115029a1d343cc80d3003a02dc1518b8f16fe2e7a5c7c07300f201d45a281db022a05343a38f3f00ee2e3c17190ee96ff034c00e80b7054601dc03c8073171e2f6c15f8b7f175209b416e80ff061d2d660d48b5897b7034c00e82c3016d2f1604a82250df92d6607980a4903301e4039881902fa2f7a40cc07300f203840698c8b0a0a15145e78bf916b220642c9821b06e224ba5acc07300ea3daa40cc6ef00e601e403a8b45022a01dc5c780e501c631ac0a687470e9a3cfc784881916b20ddc1be8bc5173e0ba419f8225051e097c338864f0be61a1c5f2481980e601e403a8b45003a01dc5c780d301263e0c58584ab016e2f6c5ee82c5059612f45d48819020644ea5fcc443191601e40398505179e01d45a281150b36325c64d807300f22c2c0988b6d03aa03cc5fc4c9b8426339a64bc01d0b3601dc03c8073171e01d45a284ab016a2f6c5ee8097097a2c645d482dd02063cc40ed81e116da463c5ac4c8b80e601e40988b9919162c2c069801d192e02dc878807900e612bc5ee8459179d325e039807900ea322c585853d02623cf40c14c8b80e601e403a8b45022a322c5ac81e1205e326a645c04700e601e403a8b45022a01dc5c780e301c200a40cf81a102761cec39f8f290e4e42940a68bc5017a076c1c180a316da2e7c15182a722822ea25ccc53d22222452236c1bf00e601e403a8b4501a600742368b9917be14a429f8be10b26171c7358c8b178a325c5ac8c990aee0e4c8cb8e82992f01cc03c8075168a045403b8b8f214a1d1c39e8c971e7e0ba4069801d19362c2c80780b7058a2dfc1518b9f043e0a2a64dc047034e04ea64bc07300f201d45a281150342071c09d80471615322e039807906ee2d64039807900ea2d1408a80d3003a0e4c8cb8b0b008e069c88f8c7782761cfc3aa4c6b80e601e403a8b4503ce07845e2837716b12e660df807300f22ed4236817d17312fe6039807900ea2d140ed811500ee2e3c5fc82090ed61da47998753214a2f141bb8fff16b12fe603c807318d52e66039807917ba2db40808075168a076c2c986ef17321a2c349908517f23ccc3b5820918d706a46358b0a97f301cc03c8075168a045403b8b8f01c201a442790a50672402c5e24b9980e601e42c98bdd17322fe2635c0d3003a068462fc393016d2e66080807300f201d45a281db0bce2dfc0268b99210e2c2a5ccc10100e601e403a8b4503b601dc5c7806909562c645ed8ba9012e12f45cc4bf98c7a164c07280e309722c643478bcd0bde17443434bcd803a00ac81d824695eb011c0798d048fb317a4298c6a50a45146e20a892688db01cc03c8bb500ea2d1428d8bdf08da1b7436d836f236e2fe2236c07300f22f740df8bb500ea2d1428d8bdf02fa2db472284c10a6204040ed811500ee2e3c497846d07f22f8c43c80690c7a24ac5e688b10672093c382446d88da18e4458446d8da61f64236451b8a52150c3d4892e837f146c0df807900e62bd471a8bb495eb06fc28d8af498bb01e40398b6b96d62dc42228b6c97c701e40398c5d179e2f7422d8be298bb2ca45eb844517dd2bd664d8af4975f11145c84b09961a11145844ba7974e11145d54b9985ba355240cc2dd10312cbe03a8073168611145a44b29889e2eba57ac07323762caa40cc2e31731146e57a845d1032146c03c8df702ee329258ac2ab014d2bd603c81bf103237b428d8177193d249e2e785e8903311440df80792402146c0df844b08a205dc65044258b4a20643a741bf924e146c0bb8af518ba06fc03a84250a5e317a212caf5037e)) (q (ReplayFast.packedGroup 6 0x4e41e4845108aa112c71380771b6e245c2f38b231af90f2609c83c90a56247c09c83c9089a01cc03b8b91122e14ac1de8c7d02720f2422681bf0a5604c42a28b9902620384069807500e600a400e81830426067c5ae8f83161a02dc474c3931cd522c64228f58879306fc098807500e60f240c148718b26171a1e4c3bd027206fc039891717d6111425f8bd311d221c42c983c911ee23e40f388b1179123e608a807300d21c140488097161e12ac5f448f780e603dc0818b0f16322eb2458c07310e2164c0f08b5f06ee1bba1e4c07302722fac1de81bf022a12fc1e480771726038c0708339067e0ecc5e44871877a04e448b88e9037e04540398beb097e0f2407280e101a601a410d81a110e222c447c80cf1e621d2c29788f7223e3a040cc8b5e91f323e40a4891e91f30ef409c891700e62fac0df8115097e0f2445880e101a6086c438839511d201a438281e116be06ec37748e980ee01cc5c982dd05d62eb43448bf6916301cc07b8103161e22c45d648718122024c58781b916bd0f2603b8073172601a41e883c9175a2f2416e8103067e079c382836b10e10ef609c81bf00e60ef45dc844523722ecc474804d0bce2df2474cb1f00e60ef40df8075168204545dc8139097e11145d988e903d214bc47c8747237201dc5c580690bce2df410f86fd07ca2edc2558b0701ee47747984b1f877a01cc09c8bb9088a477c5d948e998d60ef403981391772113c5dd807700ea2ef42dd87a9125e2c7c474835f073a218258fc7a9125e01cc03a8b4100ee2e2c19f886091f331ac1de807302722ee42278bbb037e01d45a0811500ee2e2c852872b177a16ec3d48861125d225e0238091022a076c5ac80f30e4e1c8c79986ff1036094c0a543bd877a03ec09c84511b9a0ef407c80f1027211440698079003a48046278e67095e1bbc165900c877b04e422b845100f201dc1de92011b3638247c98896877b04e422b84511c121c5c7948719027211440df8075077a31ac5dd8ce1022a23e458f85bb0e56381a58fc1bf027211443928041095212ac62780a50342456c73d48f9837e04e4228807519c2045403b8d9b0e2e0104700809707ca450c44bc5e71ad51d3603a81868e5707a4236c52f02990ef609c844b08a237ba09cc07908da1cac09c8e3b1bed04e623680790e5604e46fe84691bed04e603c872b08da01dc6cb8df701fa04e438b8f930bce35a209cc72b08da06fc03a807919be045409c874d1bee03f41de85bb1bf607a426088f90b7a034c00e87510dde0ddc1ca83931a2e02dc88f81a718990ef6236872b00f206fc03a8cdf1bee03f403b8d9700d20ef46fd81e909822c7c6e4889705ba3d148fb8716963f1cac23681bf00ea01e466f8115088604e43a68df701fa0ef46fd81e9098223e407080d30796086c1ca8c890c8e157a47cc07500f2337c03b8d9700d20d7c6f382e9067e21c438243bd8e5601e409c807519be1d34318853d00ee365c2ce87a9125e2c7c1de839d067e0d7c47443bd80f237241018de7079623e41de8f630db12c7e23680790e5601dc5998d968e9b06fc03a872b00e604c40c3472b827211b40df80790e56307c3a68ddb08ce37623a6cc1f0e9a04e40df846d008201e4069801d171e30d459682731e8a1c643b985e7163e087c257824105463cbc05b4c3580f20f025c7c079078203ec0208079165a3d1438b87191e521c942f38b8f18a6119c62a4b8f80f2029405381a7162a0a9c5c78d090706357260fc17d02712f3615580a2971f01e403a8ccd1ae20454852474d827211b403c817d1aee119c2308e1e8e572e3c1e880790262039407180e101a600b4395874d0dde1a248a084b507360af4163821b02fa2cb458f826f113a21f409b88ad22f2147c25386a50cc91d3603c874c971f0f44458c72b16311d360be83c08e570384069859b1f6104e623681bf00f204e469a88b11a621cac03c8b19095e1d32395c079008230d4078872b208e01e461a80f100ee34ac0208f4900fe3e4c13b8d251a8e179c3a6cd3f08ba350a395c079186a03c403a8cc5022a01dc69580e301a630ac5c78d3b03ce0ba419f90a51f6e1d3413787b11a4a0e9c1da831f05460aec3958d2e971f038c0698079078e0e0c6978f850e5701dc03c8d2b044a0b8c078872b051522c60df807900ea04e4662811500ee34ac2368f4505ba1c5c3c18f29214a34ec4588b8f186a30ac1c191051a5d2e3e0df846d027201e445881a100ee34ac7a2871f0f320b7413980fb01a600747ea80b6916301e403a8cc5022a04c403b8d2b1e8a1c5c79490a51a761c643b987250082350c03b80791a5609cc07d80d3003a11742348df11a8e179c692821f014a090461a82a3054a12bc05b8d2f0706073e1ca81ce827306fc236807900ee01d407c8bcd027222c406581db19a633ac66d8f45192a1c82458c46d037e03e4020807900ee22c46d78dd904e64012458c46d037e03e4020807900ee117423482090ed63d2403f8b8f11623d146d485e71b6522c603c8dd50bce377244bc07900ee46cc6cb488f8b2a1bba09cc8b11cda0c0c5e688b108da06fc098807900ee01d403980690306307c4478daf19d6347c88f81db022a03e402087550ea23d2439f8f331f2604e4852884f0646410a447c53d08da117423488910aa2156c445888d112e13a435c86d31086) (q (ReplayFast.packedGroup 6 0x2c345818b05089e2c4c2f38b0104da21ba160c207095612a41e4824b077a05f409c81bf02620384039802905822dc45b28aff097e2dd4081874903d207845b98b510aee32640ea819e8e93011c039807716c60b7403487490556179c5b042c1840e12ac1e4824b077a05f40df81150272038403b807300d200a40ed8873161a2c0c58284bf02020b7416084230a5e082458881a115fa21ee2bb819e90e7076c0df86dd808e03cc843451781a600741c991968583076c07f8f30850f091c2f74207849604e40398207050e02440498b0917f22d742228b56850f081c09c824b0a2e01cc1438ba705ba0f241de817d18ba03fc0ed81bf022a01a41e686dd17a20b041ee804f17890b06039806917a22e841ee804f0dfa087c5c082c116fd081e09c824b0a2e01cc1438ba705ba0f241de817d18ba03fc0ed81bf022a01a436e8bd107ba013c43d887308460f341038bc50dfa06840d48ba1043e2c245ed8b8090e701cc04a809310e62e845ae838307ad21ee28b82dd01fe01cc1db8bc7232601cc5e8804f07ba076c28b811500d20f343928bc50dfa2e8410f8b8116b23df458443cd8e8e0f3439846dd8272092c28b8073050e2e9c16e83c9077a05f462e80ff03b606fc08a8069088a12fc43d83b717861b7410481a316ae0e0c5ce80951aa921ee16e80ff03b601cc034820b0ed6108c7998095012642945ce8b5707062f0a381c58d033d1be6145878b228d1b760ed811500e601a4211809501262e741c18b5688471dac3b38f3310360f36211814c850f092c1e483bd02fa04e40df8c5d17c61b7414380730dda0f345cf8819115e2c222dbc3c707650a1e09c807304962f8c34485b70dde18f414345b797e211145ec42878272092c0df83bd0792145c5f186dd02fa31740ed807316520c0c08a8069099a17f4175887b116624d41438bd102023cc4495852f0b6e2f52143c11507ba013c7ac88490f020a1c10f87031d2e23e228bc07700e62ebc5c6424b8272115c228844b037e01041e483bd02fa01dc37c8517113a03e412588931b7636ac450807f1632179c67748a188a2112c03b8dab022a039407087171e521f0439588471b72107c21184ab0b5a36d42b0848e912703e4225845100d2228444988d5119e2c646eb48d59f262c646b148cf80d222842288041022a1c5c7948847083e12ac58c8ddf1ac6025c8a1489380d2228422884571126378c16488189143076c07c81151e8a09cc16e87171e923ca47908847084e108c868489383b603e42258451022a01a42f38b191bae3d1413982dd0e2e3d2443787d11e52108c423424b8896114422b8893049631442f38c588497115c228844b00ee092c47b8dba849706a404880f9008201a400e802b114201fc12587470e4a4004051424b83b603e40208115109e211c126824b083e108c78d489381f2115c2288041022a01dc03488d5119e36ec4498d7e91ab03e422880e501c201dc6238c3f1f261c5c794872b0b66315a467c6dd01f2110c2288041022a06a446a88cf00fe1c6439e91fa919f233c67748d58dba03e42288041022a01a444988a11e8a358c467c6ef079a2064457c2a3175122860d48be491270244449489d8896114422b8041022a01e403b80691be234b46a5889d186e024407885e71a4e224e10f88931f26107c883489d913a179c693489d80ee34b40208069043e12ac58c8d491a66025c1f291071e89224e10f826f012203c47c987171e523c848a1814d0842032412c4517837e04e41de83c90df2115c228844b008205f408a807900ee01a428b8df11a5a352c25785e7186e349c254809101e23e4c10f91571a91145e09c845708a20f240df81150886224c28b84af113a1cac8f4489d81f2010403b87471d2e1c9438e8b5900fe311c62c826f0bce30fa449c13908ae114422583c9077a110c71586dd10fb165c2af483f8fe6141a37cc5930aa2112c228845702fa1be441f887d11262234715489388a2115c07180d300ee00744468dbb1a96224c0d081a918b212ac05b8f651c7a0afc8df8d7f012e13146228dc69127076c07c804101c6401410491bf0ed23d943928b5918b1223607180d30dde18f418f839b113a228409b888d084e224a450c915084e246a44ec8cf084e235243ec04101a601dc00e8d331bc6375c6c680f903b6179c6b1826f1f26087c8028719034206a43b98c4b1f56090241fc077107e42146f18dd71b1a179c1378d62907f22b444e81371d6e21f237cc45708a2112c020817d022a01dc03480fb122e01fc41f87170e3a0ed41b5876d114221bc4578149083e108c10586f91036094c6964917860601dc1398dbb19de23de2f38daa907f03ec22b8451008205f408a807700fe1c5c794883f1b76352c85281db200a1bbc70e81a306ee348241fc0fb008201fc38b8451089605f403b8069107e179c43788af1b56350421182dd23ad20fe08a80fb008201fc38b8f290e321c94790845100f201dc41f919d03b640145ac81a3188e1bbc5fc8d10907f03ec22882dd214a245c47b8339107e4234693491788a234f46b98847043e109c12c48f781c603841d943c9837e0ef409c813100ee01d403983c908aa112c22888f7122e36dc71385930306460c5878de101f63d1413982dd0e2e3c842f38d7d211a087c5a64b0f81c61bbc1c9914091f31cac852886091ef) (ReplayFast.packedGroup 6 0x23de47b8188978f109c2ff4bc58c8e17aa5e1c5cb0ce2196a5dec22b0bdd2eee09b86b922112ebe19181371dce395a5d6d0eb1cad2eae20c8ba9848a17ba5d3c649081a121a5d0c1ed01d92e7e20c84b8973b20b44218f5897331634878492d80da24b2465c01b11952e3e76083369703061423e81809113006c4444b7f803623fa5bac08d03052dce17d868c96df09447b84b65823e050a5b1c68f0d260bec5b0c63d0d0d2d7e0f6821a96b70a440cd80ec96b3142434d833296af03f48d147e189921f823c2c1e30f09227607e889c969f03f47e04b4d8c6a45d25a5c10306252d260379134968f03e4104457581fa15d25a1c1e921852cfe26690ae967b136484d470981fa1c2249ac6a71269249608789248a731ae429c48a18132228258ac04916292cee8e88e24967307948ca4b358b1a45f2599c4cd22792cbe07b80a4965b0bcc8974b2981ee420a591c2e50515218e080886290bf03fc42f485d898a217242bc07110ad225e2c58896925708cc4954819897a2062211c1f908452c7e0fc887a838f04240e34b19808e2d62589c59b22152c461d08ed6961f07fc805484f80da213a586c10d0ee920ce078883285831824160478d80a61e32584c5fd0df52c160cc857b0d520e32581c4db05f603b2580c4d7218d225e0cc889695ff08a41314afd8d721b4a57dc2f104d124d61c4838f07263ae2497c107201924ae1a18266924b0f4410d49218452099a12dccf904b5247e353862a923703ec37d49178d520d9247ccf0f010123de830818a91ab0a947fd46fb99f21bea467c4db204d2306112918a915f01840a145398a8213a429c48ad8b22147a42ac6cd0b9e1892154c2a910a920be1c682bb1d550f061548bef105e2fd2154c2a90781228603981051d0d227623384dc912f13dc2bd48938d560fb4446c5db007521de35a8ef70de520661ef848e8f530ecc1c8838c8ee718348d0470784623ad228bc05108b60ff2211c4d30aee16c2210c5dd093e198a1e6c09f00ea0d741aa8eef0d560fdc01d43c983f60eca1dec22904d50b0634f86a51dde081e1788264838f0afc0dfc05f016d04e649086d480d317f48d2401b80ea04e400d8069037e11542288cf2837f01d40398b4b089a2d22034c07500e6006c1de813900d206fc0be8b36837f114403a817d198d01a6034801b027206fc1e4804108a2115c0e386ef0b1a478c03b80750582335467a8c21198212a42f3809116b2045c6788207199d0f260df801b00ea01cc1e68afb0352080c03483c9026222440eac59b03a90f3600d80690272071e62482c080d3006c09c806907f2112c5974069877a0f240be807500e6006c09c81bf038e2cdc5a18b4900e6006c03a807716760ef409c81bf097e2d3c08085e71672013410f83cd167e0b742108afb17f201a459a839b03462242210c1bf03520aac4608890879b1bb403a80731632206457d839b035222420e3c17d0dda01d403b804108a2115c1608cf519aa179c667826f198e03e47c987170e321c940e38cdd1632206461082a32179071e790807500ee335410f82dd04b210840e38c2117f2330404981172285071e0d48bcc80d30f34069807500e601a400e8bf9016e2cd425581c7022e2d1c59b83e503b23c6a1e6c07500e602540498b3d06fa2cd21e4c075003601cc1e48b49077a04e416081bf169e164c03a807302fa154459b85e716720f3459f908511190f36039807500ee2cec10f84bf05ba09b41e681011fe50f3679091c304b10f2609c801b0582164c03a83bd037e038c03b802b0082114422b8cf519aa05f466380f90bce333c137821f1f261c5c38c87c10e4a1dcc5ac824118420a8c58c84ab19ba33c415284c507ca12448988cd8858301d4597844b08a233a2129c5970a4509362228bec8497160c2758506826b1bcc73186d680370f240df83bd00e605f4125801b014204d42c9858d23c6166c57e8890840f1c8c1f29142826b0b047df801b8496081c03b807300362c0c25785170ddd006e0df8139077a0f24125820705820f340be811500e601a42118593096a006c5b78b750f52025c1f285e71632109c5b08b65009a087c13682dd0e0d006e10383c9084606fc09c83bd04960b041e68593096a01cc00d8135012e024c5ad8bf90ddd04d60808f06803704e40df8115079214f41de824b040e0b041e684bf089e108c2ad855110ee107c08081db00d2030c449874f0ede213c104824d04a6006c09a88ac912704e408084bf192921de08081db00d221dc492814d1e6647bc798876b05ba082c43cc70f0db11ea625f811501ca038c039806916de2dd404b83e50bce2d84026821f00361f5c3f1913f086612445bb85f30c9e1a1a211c7a907920ef40be824b027201cc07280e1123e14bc21147a98272247c2978139037e0ef41e4824b040e0b041e6844f10f204040ed84bf00d235543d4892f05d22182439c209192a1dba211c5b316e50f360be807700e601a42118b9116e2011c048811503b603cc1e68b58884705f40398b71161a12bc2118b191755108e25781db00e62f9c262809700ee2e4408a806901fe0b742118705067e2f1c10481a30dde0ddc5ae42c1840e12a443982c0879b1c9c3928f33079a0534066841f112d21ce1de908501c6034c3778393063d1d2615e831e8583081c255824b027201dc03982c10122))))) (q (q (q (ReplayFast.packedGroup 6 0x267c2a286b50dae210c3cf8825195626742e7863d192e17a411e8419197e0cc401d896b0d3209843668f550ca91fde3fb88830a8a26223fbc6af091a26944c689570cda216441e87f7105232ac4d185cf0c7a17a41fc8ead132d220e35a8c530f432554336899e841f0f04056809f0b1a06bc8ad849912b6220c3d085bf0b8614f410188c914aa25940be8165041a2a9c10747a18782257c056c3950b1a12640cc8b050af61a943548eab071217bc17c84ab05420744056802b22fd1d962c6840d0c9233642f485f1072a06643538eaa835f16343b285c30b7e456c0d084991192027c1e08c5719b22954106816502fa080c29e8587117604dc3d088c7035e2f8c55648c797c6281a3d0c1370b0e2f8c3d088c7035e30d45538a8a918f231c5538a00917716343b285c30b7e456c0d084991192027c1e08c5719b229540bd8e8d0a7a161c35788bb145e27ac51c8a3b146619b42748c7119aa116c224846317b922ee1e0858d22b61d9424c85c3119229542df8587117529563238cb320f21a4a464c0d7021e1a4c5b0868e91771bbc101853d0d5e027c246817d042e059410688bb14ca27dc52a866d09d220f466a882907f232ac25c8a63201e325a45dcbad11762fdc349868b1f7a0bd434380ed119232be19386cd06c92fde3188c710db219b442689b30f7e3db245dc8bb13d22a9e0768a05875e0d7c17f8fbd0d1d1d961e0858d0b0e456c357848d19ba338409b8765140a2a9c554866d10b220f43fb882919562a947638ae10a7a0fe4287476599c204dc1e0858d19ba027c62b81a119b2161c3578765195e191c5fb82b519b629b429f8a7a99b70ad466d4bf78d820e848b18bf70f3e19bc3db8ee50d19336e3578a7b150a13a433687f4995f12345788ac70cda20f44148cab15de157c66d4765944628343b2853f14351d9609b8587056a286c4ff84e917b6458a0d7c5870d5e19b437588590eca1fdc0d78caf0a1133861e0858d19ba027c62b85870d5e127424689f114be2974468866d10b220f43fb88291956296c64b8ec70d922b8429e83f90832141c01d84e7045d0ad61b782b4993b1abc375885918e21e8c3fb86310a12143c34d83f9193a0cd266eccdd026e027c1e0858d18ae068466c858717c6337e2a085451571337604f83c10b1a315c0d08cd90b0e1abc4f88a5d148619b42a28c710c7226ba66dc63d192e3a343498e75055133662068649097217a438686a7174e01e42068649097217a42f886a50d3e01748544cd58d5e454a62cc6cb1989256662c8e56841f2eb44ac40ad815a083a669c137066e161c666c6af1d1d331e3218cc586de1b82660c7bf105532fe1918330960b163c1ca8b0497f32fe45f14cb787ea463258dcb1b0dd532d64148caa9967191c3454cb18c7a325c314869110aa3bea657c4e7031a15ea656c54514890a1e01c8025050d0fde07580d907ed32ae2e586710ca9329e1c8832707520e221fbc31f17910a1e1fb83e9050d328e00d88e487830f0464fc58121e12f8e34a8be2993b08f42f84c9b8ce228da3d0c3a10f4132662af8d9c992f173c31e85ea992b16248784c5789fe06742bd4c538d623d721e0c3930b1a0f04582802c98971354343402d87260f045cc8c7d21e2164c25684a905a60b541228c4b005a03a46448c9503f6129c01b83f7028617a43238649192d00b61e08393173231f48788593095212b416982d5048a312c1218315063600b404f8c5718a6086c24b868b007619242f1832f1cea3a9472d8b65024a1aac1d9834b0301312e1c3838b0d4e0c9c1978c4b16ca17a40cf86470c9207d464bc3731cea0602629c09f09aa0c046294c9583da07c41c54c8b8a822652644c32707620e1a63ec393063231ae16782d3095a40ea62ec01b120d31567e28c5504860b3a62cc32323c1315e7e28f5718a531567e2803b01660b4a629cfc51e6a03b2628c62d0dad313607483b2989707b410d819f01b200dc2534c4987d2311e2aa851c988b165c8784c3f8036244261bc01b11dd2eb61d08bac986b006c4874b5b8aa63bc2458c19d052a165c5ad803b015e105c25c483f907e1eda016c02d11610f0673883c098433ddc36b491d8262247260fc6c107421bd2107c20f03a122c607284a68273172c35b8138847308e411585ea90cf22c44334bf98a8a2b125fbc3a122c63b3c37a4bf1881a45c25f4c36317cf07d4092819e97c71b5c5acc8430f3e1fcc5ac4bdb8ff214225e1d1e10db11e863d0916296eb067c8d54b638a82294a428c63f0b9e2142570c63f124d143672f850c90a31b24312465b826e32722e4c8271d7e0cda1e0cb99051212345e68b6301b203a426a90f10b2612a4347868b06060aec31886470bde192431e85c90d4e157c57083c10cb62b545668ab315a22b2c338859f0a8621da32dcbe30d6a3d644218841109a1fcc41287fb0f7e2f0c32d83b915be2b0c37884e90a7e14d475684451c810f064288aa915462a841e08aa495c3157c10d8ae1073a46ac0cf8021023e04945ba462d8c5a210a1e0c59f17b50aa615483c097cb167c56f4be3958e2bac5718aef0a7e167c3388e4897b719c443b4ae993022f8c4be4ae195d22bc45ed8ae097c719c477c4bdb8b3e21825ecd1630f720efa5b1cb99094e0fa41fb8b63057617ba5ddc4e917752f3618c8bc906322d8a5e4c4d50d1d) (ReplayFast.packedGroup 6 0x1ba4098886d091a288c32a85c911e5195611f89e2815b00b427b858b0af6315c04f848d015a127424c8655110a162c20a84f70a462244098851d0a7a1ba43ae886d0f3e209419b8cab143e08fc4f0488589ee2d6c422cc9518ba066a32ac4f70b16105428e853d10da148c2bd8b5b093212743748c57013e123432a889114b622144224655992a23440cd40ad805a02b420a84f70b16195428e48878d5a459a0cdc19b072622c462a484594b63bac52140ad805a13dc2c58b5b082a21b429181310a3a14f442280ad110e22462e18f2b1cf9221e33686b50dae210c3cf8333143e283434c86710782286a422c66d005a105443684f70b16148c098851d0a7a225c2bd8b5b031a02b44a4884513d921b62e7863d0bd1211633689f31dd6210c3af89f1036620ae0508e7c90473a3431447158a86286a32ac6ad0a7a459a056cc45005b02b432a8715005a208c45f8ada904702b40168287094e135407587150caa285c4118ad7149a21148ad8bc90d1612a4181863110562754494823f1ee2094453b4845815a00b441448279dd206348814715815a221c38a47a3864e1b2c35547158caa02b43d1839122b6160441384a90b26208c14384a701d613545e4868b060618c4524882b12521c544228ad48e2b1ac411e85ef0d4e0e1c1ce8a13047e1c544e948458d622114336883b14e63afc65f4845934e27ec5b78a14905723341504827979a31f2387c70f0da91e8e0568965015a195443688230f462b52411cea90b9e18f465885e909aa101c25347a38d6a19540568ea9091a208c3748ad11956209c4228f590dae18c4319853d0f462aca411c6b10caa12344158a130cda214c411889093ef19bc7a649ef864e0e3a4c8c3a11b4921b643680ad12cb23a4414486d8caa292241ec59b1dd919560568655005a21b232ac83d0caa2576769899e919b17545de47a3881a120a34bc7a30d2d20f641e80ad110f00b445f486d919a221a016d0f10b02166c016483d815a20f44748287094e23341fb483d8caa02b4246886d050e129c26a882922b61a2c2c0859b1342192435789551312151441e49578ce21af4379486d8caa02b441585831ce22662415ce7100591a5e34b83308cab02b432a882b050e129c26a8cb31052233434586490b0e297409b8bf915e120ae2c381a100591956436858703421abc0568ea9091a00b441588cd0caa0a1c25384d5196232cc4a8ca230cda214c41188f399562bba32ac8cd026e161c3578ea9091a0a1c25384d519621a2c32486550cda214c64e88230a8a32ac56146558caa2832466c59322b5221e1fb888691930c9c1c68c89033d221e2c984a7218a1bbc44385c29103220c625486d815a21b42c381a1005a23243578ea9091a214c4118287094e13546598880919319b44fb88bf850e191c253888b89aa1a2a443c025125d22066588cab14c516fe2c985be90db02b44158587034200b443686af1d52123441d8853108a208c14384a709aa1a2c65886310c921b646558cac90db19b48ad859313e120ae2c381a1015a00b4414c28707ee129a3c8c52f18311d968ac850e8783109c319854307811c2e29f84e917b50f061e086d68cab15145f143c1909220742ff420f86461b1438541af8d6e28a2056c58d18ae0f0424681af041e02b48ad8951132225744ba87651326263c2df85c30a7a080c32a47659116126424e809f1052191c463858d19661a4c4418f430d0e12e42e786c9083200ec11490c70c55083e0d7858d18ae12641e0809f091a1d948ad820f0b7e170c29e820311922954106886d0f22221c54f8a9d11e619b407688830c6218f436c888515351e4604f88bf013e12345bf80ed110618c431e879115b622044ea47918cda195456c89d7195608fc1848791105522fe45f8a171432282450780ed0d6a220c36b86310c7a212450a881d1177172c3388bc690db027c24689ef119a293452780ed0cda220c318863d0db22214525420f835e16348ad809f0782315c3b2820f15322b4c5248a13013e1274336864716fe231c11e8cb30d2619bc181879110da307c15a8a72841f16348ad81af153206bc1078ad50782284c569809f0782163462b8765093a123433688bb16fe231c11e869306061e444268f5910b32acc31c89d08f231efc3c887a3077e216415c48c78be217ac20c90fc91771ad4318863d0daa210c412889199562b42443d15b1405195e31886928cab19b435a86d71086213441287bf077e0c0c34786930cde18c432a86570d320a945e1485983520cda107ca49035f0f04056809f0b1a315c3b281af22b61abc24c848d041e16fc2e1853d0406232452a817d02ca083442c897f129a221c4c0866d01da220c318863d0db225f4442c843104a32aa441cf790d25216604f848d10b2220c318863d11761ba444888851346251c6558cc11ed9221636c8843109a20943df8cab1eda250a441c6930d16220c17a80ed187e2eb444248bb8c6220f4448c9a5128a220636c8f631ed920f6336883d196a2202441c6930d163ef417a8caf0d0d2206318863d18e2268a42cc95711022eb40768a051295083e1e080ad0b1a06bc8ad897b078202b40d7820f0c8e0ad44b583a119661a4c33783032392307a414c6471d8e32cc3fbcf810d25083e10783c1015a027c2c68c570eca06bc24e848d0fee1ba444889891342)) (q (ReplayFast.packedGroup 6 0x3cee0f4902c9e6b0f742238f2f8a0a0fea427cb19217e213a78dc5d10cc93c5e2eb90e49e0f12fc3824ef980f201cc20584849def006c4804eed8b1a15ea775c689090d3b9e09b91629dcb10448894ed78b0e143a767c07700ea1a9c34f83649d9b2e2c2fe8bb49d830c643494eb980f201cc5d3490780f201cc00d8ba7120d3ad61c990dc9a27173c03c80771a2514c629885ee9d0f10448b84e7ba2b62c3a72ec2fb229246ba5a5c6211a6d2c561708b4a91cf165c47348a183fe228207ac0f5162921ae2c5886a9c071b2c72e462f80da18ba382c06d0e09324625e8e02969f03e464848e180da482a468c45d008a0202423cb4f08a23a5c4238017000a42ca41dc09323c90ac602b8ed8855f20ec15782b111c120ee416883b0f6e3afc46883be9cdb164c2e148ad8aa222b2733c2f522592cee04c809f096d112659d8bd308922fd2732c80d0961398e1a586aa9cbf054c1b24e5b8d061a42725c6a10d4604ba556c3950136027406d80dd20d62ab254ac5d3081217a2549ca930ce22a52724c7530e31391630f86aa9c7b1b343154b05960a2a1a6aec6cd1caa357271ac5d5048617aa0e9c12303a5272e2fc89ca9c6300ec0cb8a4e9c5329241258a569c4b07c44614e218cfe37843474cf199e215042a28a8e9c3b102427c85229c2b10544364e078cf61992702c4150971380604d809d071937d68cd869087d3027c1f44def83fe0e226f6c5e70971378e06880dd063d37660758dd89bc30bbc17a86649a8317442f58d411bbf01942f44ddd958618d44e44ddb81ce3c5a6ecc0d9063d2cbe0258b2e98931a9c1168c489baf00d486643e987d200ea6eac9d104a22b426e9c14d001e206a6e3c1150299371618c82d69b8707ec8c44dbb8aa214926dcc8b115d536d61b0816b06d136be17e82649b5306e40de818a9b4b0c043434d8d89ae10ea6bfc52f23c935f60848d469aef12742584bdf9cce2d9a224c44917bd35ce2fe8e189ae3006c5d288a89ad71b346aecd3d0d55354e0208080974b2e945be91bd1aa1352e09486aa9a9334f41b04d47a3361a3a6a2c44f08d22ed26a0c5d10cd23dec2f54d3d865234f269fc1fd031134be0a9818282731ab409c4ba59a5e2e9269ec32b007534ee00d88a89a6f0bfc1324c478d6a311a185c2eb061504d635a81349a6701bc7024d1d9a3a062a64dcc9b147134c63388af09a5f09e41368b8a9a4f2efc692cdcf04e63682690c4ed0b3e3b7268fc633135534761b981550305346e05a916a9a332b2c2cf8acc974b36248de8ba49a2f048409186aa9a2b157436f4d138c7e1b243154d1199e6362413b8ba49a1f07440b881d29913322460f4d0584a23aba67cc2250f0933d64f1825115dd33ce13a827f1715219e43391f487570eac8344ce199c23a0a678ca8d0a862a5a677c01b117933b606b80d507651bde35f86f699d70bcc1d94ce987420ee2673cf6909c1338626990c499bf1f743f3488d8bb22232473c40b09611bde3fd8e6109da167c29b86f7028a239a66ec59f1435209e2cf882699b710142914cd98fde1dba413c8431082202473088270acd331e1d9830105fa18a2660cf6909b932de08184de8df30b6c37c4cb58d92190c3704cb1813e3e9a656c30913a132ae3268a14993b1b246634c958e621f7440c4c899d9e32fa63ec2510c0131c62058a0698af135465b84a698ab01e4809483f89d220fa629c3f30881312e17f9198989317a40328246988f399436b4c358612392a50ac55d14292fe620185e891870e34461838897ef1af455d4bed8612472a5edc2290c552f3606c85b28de720b443286f2978f173c2f64bc387f221b25dec5cf21a9274e4e986330c6a27124e9cab50c72274a5d6c6bb0d6e29d25cfc5d5048d02c62cd80b1173d2dbe19186bb06812d8618483b896b7297c521854514912c16539854514d92b6e3c6818095af12642584aad8136009c5274aa7865e0e1a545caa719be2a2a553cacb15aa150c5594a8b958e14fc5714a558d5a31c2527c389071602741974a4b813602741c5432f865a0cbc01d4a2985d2457250fc6b11d99286617782a0942f155450ac3710dcd283e0368f3a940f166409f85530a4928168e486f4940308fc19849f38b3e47d24b2c62b0c4e254626c8438929308bc12348f3847e32fa470c7b7077d224e01d832d1125234615583369193016c05b475d9c5238cc2258bec8d6718b436c40ad805a02b4414875c815b00b42c590e9015a232401643f78d6243fa056c0ad005a162c24e8c57013e13dc2c58b5b186a1054291851d097204c429e805b00760cb42ea85ef0d5608f43598af118a22972056c0ad005a23442cb83f7094e0fd462443f7a2b643c41fb48d1805a232405648cd8c621fde3fb868a9193162c27b8415188d22fe02d8109016d22c62cf8ae2912f2bac2c289a091230c9c464811f071922161c6838905f20a82422c95f0b0a295a056c02d015a20a62cb915a904b165c09f8522815b02b4016875d8b2e43c441446558d4e0e1a2e4c59721d1066e0989162815b02b401684f70b1615ec62b809f093a126420a85230b9223840cd889114bd172601684f70b1615ec5ad8499093a02b462b809f0b9230fc0cd45c98b92162c20a84f70a46224424686b110da25422e4c4f70b1615ec5ad8499093a315c04f88450b16105427b85231122) (q (ReplayFast.packedGroup 6 0x434471c059011922ae2ad85aa914b1a4c44d85a91d1204242508e828e9315fc2d986a10d4a0354370866906e21d2244dc01b120e39ac349889b120e156c37683030dbe1b9c365908511ca472c477489b920e226c2ad86de913716743509101003624042cf8904804f18c4018801f01a2037401386d121aa2294455889b05460c7c47188b504ca30ac12383732085238e44d82a3003e00c4471489b9156226c06e80db11fa0ecc7bf489b803e00c4123889a915730cc318801f0062442c2b348a5804e18d431988a51155244e1c982d491db13a42a08508918b165c20a8b3a9137009c44d8635192e2312471c247192d23366378b10914b027c04c840d0965009e498802701be00cc452844091730b9438248a5804e037c04f80991d8e431c259456787223802124c6a30d4e1892013c249004e159a44fd15f18c121fe6168cfd034e31b2013c0270d963312013c8b901ba036c31888cd11c6229c45288ed10fe009c1d983a10132027404d838f18521a8c0be86de804f04c445288a7004e036c06f80d101ba4104318889f06460ccc3ce8e610f4a307c757866f0bee18a445a48ed8066007c55648e3804e036c06f80d101ba410445c801f00620ecc7bf831f048e195a466c0db01ba22e404e809b0c620ecc37086a3071d22e606d80dd0c620db404e809b1f9a1ea435191028caf09dc13f827d1a9d159e12488b904fa09fc13b80dd01a2007c04e80310136159c32b89ef11fa0c7c1238d4f068e357a32bc249117209dc13e856701be037406d802701a218c482083731a4a0c7c7c591091efd159e471809b194e3f34476839d06461b047ca428189da159a136c0f122a9092606e80310c62195c124828104ca0ad449c88b90c6e244c6f188cd04da026400f809d0062091c169839b21d5378e32b8249056a24e445c8637174e244a615c0df013a026c4f78da50d1923f604e809b11f90a0632b80dd01a2027404d8281063e23f61938ea4919b026404d817902e6072c44c8c2b0bf23dd461881a30f77069c61742818cae026c6534249803e00c464b8247192e08f432b86310b9e38f446683030492027404d8c3321de22e447e82810f021eec1dc839d13dd233664b910722a1195e3188657119a037c06e80db004e03446f18f7f208244226f1cde300623f347b09108a217091c35385ea919b435406f88cc9f17026404e88ed127222e447186c504a20c8c7bf8393073a0b541a0823d1f15318e3cf8cbe985730ac631510781320274883510981ba036c04e809b123e1ea2883c39305a5247e351891ea20b16cc2c4857ea2070dc437050ff813e027433450fd834a082287ccf41085943be3648cc58c6233127e6c09d01363f327bfc09d01363dfa7e6c3910715215e42b8fcd167124c68b68930a1d71bb42068649097217c47a186928c5b18b47ac50e9901a12d2872c597082a14c286ec393149e0a545534a4f8076067452750d5813a027c8274ba988362ea2868c5d504864382866c2bf0e1943262bb8e809f1f3e3c1894227843e089c19850c3897e137a633c6bb18ce32fa85fc0fd20fd42f625f854723521f343ff50b7853224a2859c725163142be5598137131142a605782d6a13f1f343e1509b83ce371a846c0fd11a1421e4d0813715a9420e26d8624a0f335ec3454f35809e3cd263ec6c518f937ae4188afb0d1933966d08ce5067e37aa733c3f50ae6129a6f7cd170075360614a8ea4856f165c15b4d7b89b6399a6b3c4db09a642da5c2c1f91bdd212e6b3884b1709359e6bd827304de359a6bdcd5904f236425a2c06b00da01c45a24d759b0235ec2618d749b0312fc2668d80a0d701ac07d82db019d0c3680782790619381e2c586ee9a03175c7034c27a0d63404613457b823e048c2bd506d8cf642da835c1a9184d41a60d481a31849379e6f385f91b254136174825c96131334584504781e2020a6e7c1dd02021ce2136d0431ada373c1368da0a087410c13d82711b11410e6af82751aa131d62cb852498df471c8bd4c698d5e161c4164c6398c63042618cc311809318e63a81a518d130c663181a518dd309e61881a3184d34060d38d009293015c4a45041a2de03b2807c043201d40de13f8086a05f010c040502d84d209941a78eeea05304640a650278b221bba811c2310c1e0992186cf8f06193c6616f8f18a02718243554cbd83ba32f2807c27900fd40362958546a01700fc04045c18b2215440c585c10306147c1b581fd231140161018ffb8b223fea800c79910bd3fee2a885c69feb30345fe8c05213e301a7f9c7cb0e593f5608082089f9f25ac4a0825113393f062e7863f0bd53efe11882f704c53eee26883ef08813ec6869842d1f5b004c00c8ee29f57113426e4fa789424322418c2ff04d11c4609b858717c5142e285871110613e2e7c58cbe9f4b09841234f918b2e12e2331cbc90cfa198a434c81d10d13e161cb8f909f0701941f44d2580f634446924b6d80ea293c092803a964f158c6864b0b8bfa17dc6fe491b85ba246a427cb6d164e2c2c4278b449f0301ac7d24f799dde099a7bbc615211539260208117034603e40c88e49010124ae495844118a600e41a782669ee307a42948dc69ed7132c8d44f63897e14ac8d44f5d87de3aa488d85d708813d5e26283e508553d560ef8b469e8b049458f4f3d83c205321e2c3c50ddd) (ReplayFast.packedGroup 6 0x7a40ef8bfd180205848ba8af8a3a71f348a88e691ca630442f9860f0862115c60d51d18606080c8e18110a39b130478e51cb83fe47263309105a20a16d28e3cc0b0eae300a8e1c10d08f21a4a6e9c7e90fca3ccc6e951bf88f2185449b843aa377007c04f80d1004e304c60d808d182a11e43398c10a3731a2460d51b380e6043407651a598020224035807b01de305c0c5834d0692301460682e903ba206c0018b88a33b30648ce85271a92305a8cecc191f2a1f3404480ef0856004c0048c0b01020d341a48f49180a2d24606519983ba0b7c40d504d812a0b943e8408981123524826919382c6302a6a4c16b1815022660a816700ea12fc25e84c31822304c60e809f07de3eec74691930d9a18840448d48a09b12ec57c818b069a0d441a28c05209a09dc60a8c1b097e130c6088c1d0c1a314a8cbd125232b12fc25e84c1098630446098c19183a3f447dd504d95f20ce406084bb182e062c1a883450692303460a84bf08ce30440438c530e2e17cc790904c9e1b095c7868086a32712ec04f84bf0982130c6088c19183a0fbc21c808b20cd463e137918998160d3460250e787da439a8bfcc0b069a2ff28b5c103088a463a339d1830ce646246044fab83b62ff4693916a8ce704041f284bd00e604348bf8c190ce607740ed81d9181a2ff45ff81690136305c8338fab183a1fa47a0842d0bfa24cc1ab8c048ce704041f284bd0ce610b47a0918f8fd23fa2339d12f02020f9403884bd012e3eac3f387e50fba206c2488673231b1a2460e517f820212f426e87e91e823d5c297852722fd462e3f28862a31346240ed860b17f946268118071012e12f4080881b0fca44440808d27182d427684e8818a0470b6416d82dd05c2301c602902318393fe616e84bf00e2040c26d84d51832304c04b8ff91802077c40d87e52186460e226912ea2ff2ff48b5c169182d3fe604b84bf00e2459c7fc8f410fa207a48b5517d885a17e460d5175a2ce302408182790086020c39087ef22e945ee0b28c16a2f3302413c810305c2453c18782a5180d45d625d8cb6a2e3042c8928af922ce09e40219168a2df0f1c6054f9d82b22ff2489c2310452244a168c23104520b447ce91709adb08a40118c0322de35b404651719bc61a2a8b7c235047a03648b784790bdb11cc2f6516f807210e28b6c43901b202323c8d0670f213fe67ab8ff922d705845fe4ff98a563fe28b4c0fd0105459e228844d15f23fe60bd8c169f2f0a947fc47db82061f6c3f284cd1f2d457e1a68c0aa293110c2279148851b0b9c146515785de455c18f51598de230328abc299015a45562698e66a2a73efc8a8c347181545267468c10a27f3c8c5ff513d88e6238a89dc06f0e723b8c3f18019092944e604a91cca26b05e46054b15982a07562fe84cd0206442c57c8c0b02fe05e460b8c011a4e11343f48f41085a10c41f28b150a4e304c0ea8c18a26317f42668f410ef210b400c8068a25f305c888c17f1815442e08182eb04e644262288b08a20f15dc754510389863052877c5f704ea221484bc0950126301c840c38317fd410e3278678910b0b740378ee30e6e3c0c10e8225102e0a8c603867906ea0e0c327837f110941060018011212d3f460f984d700f2183460d80270d063f44076501b812e12f43974fd183e6135c10b85b29f9b3a346094fb7810e2be27d1cfb717f9075610181db03b22ff45ff8f45072a07521b3c367181a078c0f38bff17fa3b4c7a2436789a602f40648da50c9e198426f8c0706ce1f9a59fcca918152c5600982e1020612fc0388f1c903f453c603431185c2040c25f8071089e3e8c40f8b1504fe09d413d8af91816301460181790eae300460681dd06223b240098f1c86233e8c40f8b1504f6300c13f8af9181605e46008275180a1d5c60681dd02060b8418882a3097e01c43ea8f41102e1f4459f80950c9e1c1c603481f903e09fc13a827b15f2302c6028c0302f21d5c60083b71819207e22784bf103e1fa465b481f8bea113c40f863a9f47113c25f879b0fde32da7cacc0b1f17059c0b58af908aa305a7bac4bf182932a60b18c0103b224cc5ff460b82ce302a302c60b0c09319623887728f732d843dc8a00984f309c6548bd2984f11142258bea9623309c6324a9f87262c4251dca9f130204dc51d4e8981fa406c7f44e3da08a1dba6b6cd6d1bc713645a58621007211026b6c4790d15357e0ed852b029d349e25f8faa9173025445c41c5838a3312692cfa31069331602d814298df3fa43298c6d8fce1f742484c6180c6050a615c4bd20f92fde5a58fd0971303f48404b8789b211025bed14f22960b52267c4cf1d4d2de679888e11677005c215427184e235b46d0826f177d09c659d827704e22df259dcd5104fa2e2a588cea503ee0e1a556c20d0b8924c66888d26915709c413b8b8690971a9c32f87a8901713ac40585648caf212c49886571156212c498865716f524c6425827b04fa09c45c448ab84ea2de2452c4ed0a69226e6f0867f0d1916c62d886ef0b2616342d545b191361a2c33e88830d2616c436f9169225a1a8437685c70b5616cc0fc8fa68e931afc5fb45b18d1619f44418693113643543a481f901da042445284230b6122963a481f921aa1a2c33e88a50b691d26455858d0d1622ac250855b0cfa220c34987490ddd16c661e85b091df)))) (q (q (ReplayFast.packedGroup 6 0x3a41008c0304f230246058689183a0c34608861512550c360eb82ed099a0c342978c1903f22ffc88b892d81261c12186c8e1125a02540098c07086617cc8a74201817e306c57c80f901ce467c8a28c110be6183c60e84cd1c32179c60740bf95f203e407380bf183a0c3479c827d18062bfc8a59219067217cc6088457040230640fc8bff1e461d3c74b87d70e3a0204004883518293ce618680bf183a2be407c8c0d03ae03a4073806b1e720ce477d8c03008620c41318fbf00fe17cc30f8621043a301c38b8f491dde3044172904d0f0631cc2658c131832399c810c64f051d3ce657c80f903ae03a479c8c0300863e7c03f8bff0e2e1c640fc8f290f8a30640a7814b0a5e14a400b8c11182e431c607851718293ce605f8c1d15f203e490c8c1108ae08040438c190e2e07e4794913e861b02fc60e8af901f230340eb80e718120b7c1db827f061a0ce48108f38861b2be413f8c0d076e0b7c07c8aff1806010c18682a3054a301c1188e691ca60a8460885f30cc231cc60940bf95f203e460680bf17fe07e490fc6f118314876753921b9f7e0254603521981ce18848a2420181f214bc2658847182902fe05f81d715f2024c1008c110bea133422b8701243209f41148c028403080c0a2818d0402024c05f80e90cde2be490d8039046a08a41188c03088209f43118ea71dde13249028c12a43702fc57c91032433046404981d701ce1cca05fc0e715f202fc17382ed05c2301c6068c09046207ec0fb8bfd17fe4854601804304fa3e7c90bc33904c548561d88efa9bf33b8c40d80071bf1484e03c802701da0bcc7a98c08a42312ec60a8469241f03f4271520d806a0d5c45c4dc384c2188430a8623183a454c60d8eef15f248346e18bfca41b08a4601804304fa08c460382e7012a0bf4018802b099e03b425d84d7183230540f48469241703f47c044cf83e207fc60084cf1831454e11485db004602348a98c110c2a17b28a9c023011a110c1188c07183a0b9c04a826104520bf401a85f3099a454c218920b11722ff2905d1351802076c4709209820230528a9c03511722ff48a9852f03fe30620a3c231180e02541148c0317fa420c17e852f183207fc10e85f322a64824609814718294826130823104660bf40ff8fdd0aee1ea2902c6651ccd454e6018bfd0a56305c2978c19043a00c401580ed09a6305460981470f23444457c414787ca01c40218fa90e121f3c0a386fc8aeb08c46038229180600c401591530c4215d43c88c10a2a708c46038229180600e4018802b170e3044297852b1832305c26d906723c63fbc08850838462301c1148c03007200c401582e7183a272c8338c190a5e30445c0c621170d272e1738c1d05b630242ba91e2917307ec0ac425ba2a6301a0b5c33900f601c425f80fd11721c5c7a487cd1e42420c0b58bfd04b630141a3914f181a2e04603425b88ae09dc2fc825a82d701ec45c87170f9a420c22b8631083a0d340b58c05091209dc4e548b988a203f481b8087205e302413b8c03180a08a477d834d11722ff2841c4bf15f203f42f98451106a002483f4bf79f7e301a5e3c52b0296305c0ed817d180122e607e82f1089e009c03b84bf06720d1c1a7834304ca30342f981e71c32303c45c8c03205e1c5c3e68f29106a005c0a548b983ce439c032824702260aec45c8c069703079c82645d997fa44d460091eb021a0bc460d8027067201dc13285f30d9a2f1c046844317ee06145c08477181e305460883dd097e10b43e98e971e46053c0a58bff0a5e044c60c803b03f2176484191b297ef0bc4132833902fe305c89a8c01182a480c5fb8c10a40704046af92019a4e1fbc3a74bc780ae01645e351fd85e2452c134918f18053f860878fe0a3f701dc1aa86ab07da04a472a8500a35312f41ef849080a301441ee8101097e01c43f487ef1e823d8c8d4842d17fa149c2f98c19229e07f4603809504420b9c37f8739022647ac0ac51f785ba47d63448c08a3e3110c231843b07ce303a8dcd1b9181147be2f987b3982a0bdc603809505e2302417f8c1d00da0b6407580e70206130c39c87310f661d4c33c86530de2304c60c85b50ac215dc5ff911703293c4e0f3806d067e3c4c3e88f470ef2005412f4f13801e004478951ed85fa0754602430b89920c2a8f5c1db03ba3eae5fe8357181915d604a8621182201c43078c1b01de036406a80d701a215d457c810b236630546008c09097e0b6c152827b1e060c3c3cd87ef1f5515d63108c110c1e306c077804308ae09f404187170e3e15d43cc8c0905b60a941874575982a15d425f84c31822188460e4575821e300460a80ef01aa3ca43e680430be602548f58c1108a215d441a9169002e1c743b691ed01920b941738c0d183a186430f8d4b17fa14bc0a58c1906722c3c1da820a9a970d5c0ac81271a9547b60358ea710362ff40ec81dd17fe30341ab8932a3d730540218615183611a48b485f30e2e1c7c790882123d6301430a8c1b04fa11a431d51eb84420b8c1378258a3c730548f480ef021a2be460a810f1802478c60280d723da30448f58264a3db043457c8c1501de114483e902ea3d700e406c8440a3d312f425f91e598263eec60851e3812a076c171826f22ba3a9c90383390982130c6058c0d183230748f0c3c7161d477e16d82a5051547762978f9ca3af) (ReplayFast.packedGroup 6 0x21457c825508f211cc60d8c0f08da055c6088fbb182a01f4602806f03ae039c60983df09ba1fa43f387e50f8e1f7440d851709220b8c16e8c030c9e301c604822b05760a8212ac157182203a421f40858be6055c6088c1500fa301403781d7010a133c4068c13012e3c72042c07d180a0ba412a824f181a35b404244cf8be6055c608807d180a03a42678c171e7a303c8458c1b04ee2ab400185749e7b305403e8c0500de075c02288d10aea1c5c1288f291036024c0078bff029607d45fe44cf82ae304403e8c0503ae11d42378c1b181e09dc0228f8108db025c2364157982a01f4602806f03ae055c5fe81fb03ea07f40f78c0d17fe306460082e9012604042678af908a247326afc081001210b2267c15717fa133c0b48d5e9e7311148324d5f982a055c5fe81ef03fa306460b85c5089a149c55c44cf982a055c5fe81f517fe024c0eb807d180a01bc0f78c01020207ec60682e903fa306422191cc82af305425f807d180a075c2678c010202055c2978c1903fe07e4496cc0d17fe445c174833f1259216e2d7843082af30542678c01097e04044238af902ae44ba267cc15097e01f4602913503da07cc0f88af917fe306460680fd0a5e216a0abcc15097e01f4602852b02ae300489a81ed03e22be45ff8c0d01fa216a0abcc150202480403e8c051abe055c2674dc38c162be26b6cf0f010d2d2e8638c0e955b01f4602827711aa306423580870e2e3d247948b49181a07ec0fb8bfd17fe14a488b8f3c8aeb01f4602806f03ae3c940498bff03ea07dc2ba492b8bae198431348d580fa30140eb81fd03fe2ff49038c0c8aeb3e8c60644cf867e3032236cfbb18250806234820085a303fc07d825b980244d457c415783ae07ec0fb81ff17fa445c2368c18810b07ec0fb913f17f901f6042807d15f2457c12d407d82ae02140f78c0101f201ac0fe8c1903f6303403e81d700fe3d241688fbf180e4134229c4c118290b468af808482af021407380e101b6010c0228c03181e08a413282630d9a0d540ab90e6810b0b44042442fa2a2303205fc61504c902165fe80bf01090b4688882d0840313047c04085980207c460681f3183201f41008085061b1bc460e4201980207c40f6823304620e3a05fcaf900fa03e41008c1d010a08a41188c03180e010c03f87170e3e3ca43cc830d181a02fc46a91b8861b075c0fb8575222e0532100caf901f201f40eb9103099e0c34001800500861c1460182e104024854604430d80fa133c07c81d7061a01fc007914c861b01ac03e81d701f2133c7cf8f2517fe0bb40fb8c0c85a3096c89a807d030a0d0c1a782d11ada0fcc04291bf0bb21a42168d135030a305c5fe807d182214ac1688aad13b10b46608825b069e0d0c1a3807d01ce07e41688231229e46bc04285f30bae3074186862484b7039c1318fbf0466096c0ff82d183f20e3a12dc07d1f7e039c13182331ada304412d8bfd181605fc60b852b226a17144ec425b83f607d41c7407d84b62ff4305807c84b70b4412d807c85a33efc603809501ce098c011826900da035403e9135011a300422182d10c42370c60e8c15181a0b9c2618fe485a3039c131802301aa01f40468443226a30047df8c07012a09a42f981d71822302c0bf8c170a56305408084bf08622de43e982e51d2e30340a681f7222d096e12d85f301aa0b443078615183a3044186c0d51ce6303c19c91351802305426683dd02021114186842d181a1f4c0fb81ff1d2e445c79d8c1885a3098419c8145226a300460d85d9181209ec6058c030e6a05fc2e78c170bd211cc217425ba26a300406a80e7228a09941348c03004600e419c808d04b6306c13d8c0b181205fc1b5831f182e0b44217cc112406305212dd1351802120473991bf182e303c6088c151abe3a647b1407d83ae039c57c807d228a453c1348c031e72301c19c918f183a02541738bfd18160d1c4958c15180247a407e81ed222e1c1203ec42f1836183c60e807d17fa07ec0fe921f181901f62178c1b0c1e307430a8c11099a2be4229807d183207fc0f9825a88a710bc60d80e704c608a46018c0b08a6190c1b9445395f2302c13c8c0907a20f1c12dc92b180101f6608852f183a17cc0eb8339029e1d3c3eb8ea7086601f400980170e0a0bb4173825b181910be57c81d701ce10bc13e827f1832300c6058c0915fe45141a6834706860ce41a78bfd181a02fc60081ed22822ffc88b82bb1e4634043a38753167206543788c130ac2315c60e408581ce09943078b4b18220214229442f83fa07fc0f98bfd017e3002042cc1b01ce098c0aa8bfd010a14bc60c81ff03e6300488880be810b039c131815517fa306c19c82650be6075c0a7874f1d2e1f5c38e911115f2115c0428009085d114e07382650c1e306c5a58c1104c60ce42f981d7182e114c0aa8bfd0a56053c3a787d71eea10c279ccc0304fa09e48dc4ea78a5e10c2267c66f0672035407382631f7e09a41148c07180602541738ea7099e454c57c4ea786723efc60382e7012a039c13182291806008c13481d701aa302c753808d1ada05fc2218c11182e1334295920916f13a9e57c80bf1d4e306c2668615182124ae05f8c1b15f203e460681d701ce01ac495833915fe3efc1348c03180e18543078c11183a13348268f49205e114460a492b817e306c57c80f9181a)) (q (ReplayFast.packedGroup 6 0xd4131435d81860b6401a835d04c51c1e59c8c1286bb030c1ae8c1d05da10ba0a8ce4502a10d7606182d9022600d438384d909b6135460a8c111832304c42b826b06722d0c1ae8bfd0a5e3cec722ce991ead0d7601a80c305b2215c135812502520d741ab8c0d1cba3f925a1c45123062be242bc70709b2304426a8c1307ca136c60c8c15018603340898037004200a401785f30c1e306c227842d0f9e1d4c1978b390eb604b45ff482f96862ff2383c02f05b200a40618037004200d4197870704ca1d6e30c8e448e0f00dc06182d9022601f409484ff025a2ff42538bff18261a1c2f986211822215c37fc5b51831031e8d58707071d030e16c8029005e00d403e8c0505ba0b8c6048c070186031c7e282a0818f30141718c0705d230341c180c305d6307403e80c7092730648e584ff0b69031e60282e3180e0bac60e86611826193c1748c0d07062ffc06681130ac62ce43ad87e30925030e60282eb183a135460984d918220f9426d8c19005230541718c0705ba30241748c0d019a031c0618113006e0084017832f07060dd45ff856316721d543ad8f410fc6125440c864f181e20bc601821f0dfe010c57c90ab230645f2636c1eb19520d246064b4b83d2077c5fe9193180117b603584c104aa206c3f28e9c846b130c6098b4b0ca60f7c6364201807211047dd8b87087a12ec26b8c13183a025c7c98c050462301c329820108f211c457c8c0f07be31b474e42018462301c1738229180608d460c8255183617b457c827d008608040f481eb17fa48346064f93812e135c60c84430976095410e806f05d63e4c60d877f15f244d4600903f83be47323bfc5f705d609dc12c877f0fde48427c9c44308f211c457c8c0f07be011474e8b570fce09bc3ee8c03092208ac586c653180d189e337821d004617cc2ed903f06721b341308627180a2c34175825f15f23c8438b8c1504aa23447c99065981e179c601503f806a01f40ac4031806a01f47ce84c304aa17cc036903f006230141188615180e306c04a82e70e6e206c40b87e50cf2194c609914909bd00c681f8255043a00c403e82eb20ca025404b8c0718260bbc11584d1180646cc57c826f04b23c8438b8f92a0cb0bac03684c304aa087403e87d10ef2097c19f8c0b181a0bcc2db503f806200ac0f481db03ce30646008c0d09ae2cb27f2c2e5180d378e0f38f4900da09548268c070e2e1f340a2800f002e206c17482df180a30246f18af9229e17cc31088351821378e118914f1f7e183c2ec481f83ce01b412a8f3d1f9a1c5c7a487cd1e52052c00780171dd630746f18c11097e20d482685f3103d3f3612a88d1181e0fb4040844308a211a46088c1b0c2a10f279ec1e700da09540018009000a010c0a58c030e9e3ccc8a587d70be620d46088621183a3bae26182ed0fa135ce60681e717fa07746b6c1631801014660884431ada17cc2fa85fd18363014240914b182e300c02888629adb30441ee84bf08860f362168f410fd2218a033cc0f18220f7425f8071013e110c12a807d09a635b460e8d731802019c039810d23663ef47e382f3180a301c60685fd03ba43e48264067813e134c6b68c1d1822303c03e8af9090e3bac2f985fd180a452c1788fbd0582300c033914f15f60994603803523c648141e68bfc9dd712fc12a8e189ae7304425f8c0f04aa01f489a810f15f23ef46b98c049adb134c03e82f523663baa692c44304aa13925a5c2551fd2304a00fc4d900fa0bd48d9801f004e2c3460d492d85ba03fc10f82590eee3c243e2892d183213048c88aad812e3f32496c4d920a22c0421c860d181e0f6c28b8c1a91f330548978255180a304410f80690efe1fbc69348e181f2020242dc451099a23840f581e903be30345fe8c0111f217cc42d48f988a2133447c885b84aa059460b852710b523e62fe8c0506ae2bea470c45104aa133403882e7012a033c40d87391d2e1c5c3eb88e111f217f4602914b15f6300c19c8043010647f45fe852f16763cea47cc09505ce133403882550e721f5c40d871708a23492470c07104aa1ce43eb881b0e2e11442f98d2491ab02541528f02899f238421541fba09207d61f783e70965055e03e82d905c246cc604407d82ae2be403e8443182a0354605817f182e238c22c8c0e82af01f460a8157182203a4233845d1696305a042c4771d1901f603e8c05182a02142608c1903fe30340fe8bfd03f2445c12a90a5208a1d3a042cc1503ae133c6008085181a07ec0fb81ff17fa445c60c81f5182e14a40a68aad0e9d07d646a8790810b305412a808511aa2be40fa807d180a01bc0eb82e911f22ff40fe91cd183123e603e8c0500de305412a81f503ae0ba43e88779067e097c00a870483eb305412a8157182201f460280e9012e024c0618c1317fe0fbc0fa81f703f22ff46068c191e2614a421c8477182d235660a825500fa301446a80930006003c5ff81f503ee2ff460688f9214923562678c01182a095403e8c05125a306c13b88d51832021c3908aad8fde218a496c07d180a24b460e91f7125a307460a8255010a01f460281d70e5e09cc8fa492d982a09540ab8c1100fa301403781d701d20bac3e88f4911a2303c2bac3e7207d133e60a825500fa30140eb81ef03da07c44968bfc88db302412dd18d1835095607e810104b502162f981571822) (q (ReplayFast.packedGroup 6 0x95c184900280d300dc0348c1d0ade39741898069183a0bd460482ff180a18141808c0d05a2030c605816715f23e2c0b180870e363002302c2731b8515be1898069183a0bfc60282fb180e089417a8c0905a20c0460680eb024a2ffc0948127018617cc30b86051822306c13a8e450efa0962034c56f062604945ff80930252049c061806918120bbc1788c07180a188c3bb87010be63cb43058af904ee306c3838e9318211c1e602806f099a357c39847018c460c4c0348c0905e23014037812517fe15bc04980c310ae1cc43058c0b15f203e46b6465f806e1102311c12517fe0c4c0348c0905de301c1788c05044a15bc07580c3022600dc79f8753051e065432786530ac2129c6094069862603ac0948127006e01a46028623182219761ae84408c4701a460282d10c162be42668035024e04a43118c0b024a2ffc2b78093018600d41a682670be63e2c380462384fe306c605834d04ce184c80940698626035c010806904e62c5413a8af918221dd460d442f810e110c21c4069a20601bc168856f062604945ff80930252049c06180370e6e1e647848069181a10bc57c913510be3002217c56f00de04945ff809301861f4418980eb006e10bc6088f95226110be22084390be6110c397406981d6035c17c8c07044a01a42178c108adf0c4c07580d7024a2ffc0948127018600dc014802f017a07940ec81e3183230046069067226a2cb417e8c1d15f230246028273085e3044584845522f510be03e921318363a4c22043138252049c01b802f0c460c4c60e856f182210bc6008fe1181211047a98e93183510be1898c1d220610ba249c65d182510be0928bff03b215bc6088493182610bc32ec5f31f7510be2178c0500de04945ff8093018600bc014807d0c4603b40778737102e033c3a5849318260c4c60e8113006e06542b09043094d15be1898c1d0f5200bc014807d0c4603b4077842f180a04945ff80c30bfa13342b78c0103b233b22b7c0ef226a449424ad16716122be2249c313183a1324246802f005201f431180ed01de10bc602812517fe04a406181131952441460c43138f5201f424a8c0d085e30140928129024e030c2b7864f06261aac32f884b180e0ce41128f268627188c03e8125024e04a424a8c0d0ade197460987a9005e00a407680ef17fe030c089835b0e0e0ecc1da8ebd18120c4c3ca87531672124a32ec65d0cc21c1c355456f8f5200bc014807d0c4603b40778495181a10bc6028129024e049406180371b4a17cc30b86051822306c6b38c131f26129c2b78e7b182a0ce425f844f1fcb137c808825c9acf1ea4017802900fa188c07680ef085e30140928bff0186131467681d9180244d489291670df62be2676cf951f6132a6037809303ca033c3a58b388f5300bc014807d0c4603b424a8c0d085e30140948127006e33e460d87a918223a5423c8af904e632a23d4c02f005201f431180ed092a30342178c050f52307458a8ca99812302c1a483c719d91ea6017842f180a188c67c8c1b0252049c30287a9180e1a1c344866118123054609827315f244d43398c008f5304940938495181a0a2403e87a90f130d24605470786b61ea2311cd5f0c451a162698c128c471254606862318160d246544623897610bc602806f024a2ffc04980c3019e1cdc3a588170c46307434284d109a630442fe904301591a160928bff0126030c25d842f180a01bc067874b0c4630743e88f410226304c59c8c1909ae30442fe83e51f2a10b2311c1130c4512560928bff02261a146b3874b092a188e26d84d50e0e306224acd670e961a146af812517fe078c1ce842f180a024c0948127018600bc01a807d092a17cc30b86051822306c67c8e45180e188c3c4864f0cc2306460984cb0ac644ea722c1e30186044c01b822522723cb40ca84c50eee15846098f3f2042129a67cc07d04ea09dc60491b315f11e268e48622892b359c3a586851abe04945ff81e3085e301408980371c8a3f9424a8c1319f21e247454495806e1a147f28b871822357c0928bff0126030c0f1842f180a01bc72287390fc60f94343807d0c9e12542b085b49fcb1a146af812517fe10bc6028037025239146b3874b022630643838bff19f23e4e77684a699f301bc327866119f2301a72ecb87182139165c38f751821359e3428d5f024a2ffc0f1842f180a01bc0498129024e030c0678c15097e12f46088c130c2e3eea342c6851abf095460a4685983a1a1490f8857006e414c6088c0b085e30142fe806f024a2ffc04980c303c61f447a48f4102ce3e2c6af8af890af133426491e48d0b30742178c0500de04942f98685220630745ff81e30126030c067874b0de230646b381e3022601f42da87898ac20652342c12517fe078c1ce842f180a01bc09380c3006a188c60382250d0a2c8c60582a302ce2be4881913904de375c60146858126030c08987891e7e1d2c3988195099a13242b08c111d52304a311d1ab054110be8af885686bb186c31186aa81870b6401a80c304c6391460e842f18220d7406180cd022601f419c832b1cba17cc30786850eb6306c09484ff17fa16d460c8f3b0e9e1f5c753844f1829397606182d9006a0992722c0c305b200d413182ed1cba30325c0c037170110be0618e45085e030c01b82ed1702307272ed1510185391606182d910af) (ReplayFast.packedGroup 6 0x2f4608806917fa030c04980c118120b440b18c19099635fa0b1c0bd18223dd401780c11812058c014807d05a20854076806917fa0784049806d0186044c3988753032a0be62b08fdc851705fc57c40c1851630740608c0500d22ff40f08093017a304406181131abe305425f8c0b1afe1c1460c8339067e47846064215851630740348bfd03c2024c05e8c1100da030c25d84d509b61ce46098c19182a1f5c1f2852f168610aa0b1c2d1051630740608c0500d22ff40f080bd1822030c089807d01d60c0417d8c0d180e0cfc0b18215032a132c2b086fe8517030460280bd182210bc17c80c1180a01a45fe82f3181a0cfc6af828a85f3357c05e8c110182301417c842f962a302217cc06917fa0304602828b18160cfc60682f9074f01f42db428b817a0a2c60842f9817a3044266806917fa078404980c302260ce46af8704818300d406082f905a2081c60442f9831a030417c80350e02085217cc0bd182201a4014802f006a01f425d84cd0996307460c82ff04d603b4195812f09fe3f72067d15104c503066af80c11836182430780cf017a304460e828b899a08560348bfd012607840b3c11301861c12067c0bd18223074266806917fa0784049806d0186044c01b803500fa0ce42b78c0905a2098c7df873101d61d4c0ca85610cca129c6098b390dfd030605e8c111eea01a405e818d0c62030417f8d5f0c322ff40f08093182201b40618113006e0084014802f006a01f40678e97074e3cec60c84db0b6a13fc6b582628183392c12486250d4a04ba05ec16715f2168c2f9821500d22ff40618037005200bc1458c05067e303406080bd03d2076c0f08c1918022ffc26b8383165a301c604822504e609647908717085d03060348bfd042a0a2c6028c0b067e30340b38af90182168c2f98339018601f417c84350cbb16dc604443582ce2be406085a30be6030c01b82d104e610d426c843908864104397443581860b4406085a30be6059c57c82732272301c0348bfd042a0cfc6068c1d110a024c84042f985e60be46048c0705a209cc89c428b842a0ce401a8f611f7e098c6048c0705fa0b441458c0c82cf168c2f98215067201a45fe8035226a30040ed843502ce303221ac65d00d22ff489a8c0103b603042d18029005e01f421a84792386305460d80ed04aa0c0417982fd183a30248778c048cbb00dc010916c8c47036421c40c18c46030460646238196168c2f98215067201a45fe803502cf0cfc60287b304c503060608af9097600a4017807d09ea03b4180816689eb470c0fd8c1509823062060c0c10976168c10a8339005e00d403e862301ae13d460d827f04ee30247de8c048c47098c6028277183613d63068166818313d406084bb006e10ba27ac07b0976168c10a833900d22ff438b8f21182a130c2609195183a306427a860d180a306c19f82770c46303460591e10221188e2d185f3042a01a45fe802900fa0cfc7968c0d223a301a2d1c0370b46110230dc25509bd18161c18c068b4701a45fe80c3022612ec26b84d11832304c60a81e9012e09547988c1504aa01a45fe806d0976135c60c81e901861344609809710361c5c01b8529087a305c2378477181e234457c4215842a135c60c806917fa12ec0f48c1504aa044c06184d11826025c3824215806e085421c45a19eee306a27ac4c31702307210ac2150e9e1fbc6928c148617020c0038256842b110c0348bfd09ea30342d080bd0196076c1858c01181244d457c8215180a09cc60a80c3006e11042f98fe4842b0bf410a45a180d22ff4089814a89eb01a45fe811303ce052a1aec6210d210c4e13b904109e90c2e0348bfd00da030c01b830b05e20bcc1778c05181a301c0f380950626357c3e8430b80d22ff40618113006e00a4017807d01da46cc077810f182a2be460081db02961c1474b809300061c745ff8081025604b422184691d2a306a10ac02f005201f4076806917fa00d40f481db03c230646008bff042a04ac1ae8264851702540348bfd0186044c01a81e7051630241858c0505e215bc3829103183a1884132456f85e20e9e01a921686170e9c0348bfd067e08941458c0903ce025403680c3006e00bc18987870fa20a3c3278675183a0bd400f868715f2183460d8cf91e210a2e0348bfd03ce025403680c3006e0a2c609830b180a0cfc1d383130fa212f460a430b86160e9e26b84d9061a3062185c30b17fe04ac096835d0cbd0a2e1858bff025a04ac01b84d105161974602428b89a20c2c5ff806917fa079c04a806d0186044c01b8225067e0c4c3c387ad0fa20a3c14583a70c9e0c248838f0518321dec2d18e97230d0c4e3bc901f11810c2e0348bfd03ce0e74144806d022600dc18981950ac2186c3028c05044a0c2c6098ea90c9e3fd43c2827304ea15bc57c8c1b08f21dca185c11300d22ff40f38313032a030c04a85610c361814602833f0b4230640368037088217cc18588c1183a1dec7e887af2176300230dc4d709a230642b18c128c0b030c0348bfd03ce01b41448623228e205c01b8605183a197c2f9861b2236304c32986788e0f3d1c380c33904cd188e01b84bb0ade181631084408adf12ec60e84c91eba304a189c06917fa079c04a806d01861d2c0678163180a12ec01b84410c42059e8818c1c82c71d643d8878b0eaa1de4112833f1646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301c04a801f1812014460d82ff180a09d403782d905a2305442f8793103612f460983ef170d07d633780510d15055e16e84bf089e17e465b87e91e821de482b40c5818a44d460081db05ba01bc0288c1b05a2009c0398465239a30640fd91c302ae130c60e90671a4a303480087ec82af0b740378f1c818b0b740288c1b012e03140088c1307de13440ab8c1708ca32dc3f48779203e09620abc097010a304a028c157183a0144608847903ea1dca028c0511812408c3058bfd182a44d46008255225e12fc0ed844d0a560c2c0098b7882af01446049023182a095489a8c010c162ff40ed806d0986055c6089111182e349c2958dd286171134185415788f22ab460a82550986182c5fe806d00a2302481191351802076c6aa406788f2185449b843e80a344d460091bb00ce30740288c0a80cf305489a8c0100fa007c2b78c110ce6304a028d135180246ec0ab90ab181e305489a8c0108f2304402886731832019c6094157a156303c3058bfd02fe305c0ab852b0a5230440fd8c1882af305460b8459226a300426182550c162ff40ed8ab90b8a07ec608867307ba133c60984d302ad15be26a82f523650c2e0ed852b099d075625f84452029033e25f9183196d03066088c050182300c2b78c1d221623e457c40c185ba01c412a84bb01b201a403e81d5183a135426d8c131832025c1f28b4301823ec439b881b0fa217e478487171e82306c21591dd0a4e0ce460b830b21422be2060c1df03d230045fe9135019e2be40608f568adf0b7418184d51826136c60c8b43012e095425d8ff915f2010c8ba8f8103be300224ac303183a136c60c807104aa12ec11482311806301c16d91d711a910be60482d109b2134460e8c1304ca08a41188c03180e09ec79b420183d207ac7d540bf840202fa01cc4d7088210bc60b846704aa00e41ed83ef182612f48a78d37180e31bc60e442f960210bc8288c0f1f7611d40228c1318360d9c604827f1d1110be221846918361854828436795f630541abcc0b05ef0ce41a68347069e0d0c5fe881f18190a2e034807d0a562ff41ab8158842b09cc1688f49010d059e5fe81e71f45058e2e885ee82930f9c63240cf8a4e45ea061c2f1019d02f61a18c0a80d302f46088f75182a01a40b18c0080d3059c6af80bd182244d48b38af900d203063eb8721010d01a605e8c1105ee30148b3802f0052052460e8215183235ec6048167226a2be448d85f300d22ff4061806d0182357c21790311eae10ac609801906cd059e0a48c1d05ee301410a8c19005200bc0b18c01226a35ec57c82731811058e0a48c1d085e357c060806917fa030c08981db1e61052610a8c190292357c06080bd182201a45fe80c3022600bc03e8167181230540b18c0103b6211c57c91b309a6304c04b8f3082c7058c0a48215183200a40b38c09182a03040348bfd05ee30146af80c3017a30442fe8f13181a00bc89a912d0796459c57c84d31bb22ccc1378c130faa300c40b82bb161a19e20b1cc15017a304417b8c050bfa357c060806917fa030c0b181db180244d424a4167817a304417b8b151809052606082f7180a02f4608806917fa030c6af8149183a17f47898c0d05e630248f68c148293030417b8c0500d22ff4061811306020bec6068c0703ce0cfc7e940c19abe02f4608806917fa14ac60b82f7180a085460c80c117fe044c0b381db0292300489a85bb086a2be42198c1d182617f41f28c15106a1f4c74b8bc71815059e17b8c05017a30442d18c0d02ce0bcc1808c09162a30720b3c56f00d22ff417b8c0502ce302c19c85a3181a02f4608852b182e01b4061807d0fa23d242db85d90cba09cc14545d985ee30140608bff018644e430245b784a2109c04387908b4701a45fe82f7180a0cfc0b3c16700d22ff406181130e0a15be10a8c1901822ffc014802f00fa025c60984d30aee3f740764167842a30640608bff00fa03ac0b3809718260c362bb85b482cf01a40b38bfc85ef0c3417b806917fa0bf460681e723dd0bde18682f7180e025406182f118120b440348bfd00da0bf460681e710361d9c2b78c01076e079c105456f861a0bdc603809501860bc460482d100d22ff403682fd181a079c39c87e305fe30740758215183203045ff80bd182215bc2958c170b7610cc7408c130ac221722b7c30d05e23024168806917fa0bf460681e705ee301c04a80c3022600d4383430d982a357c0608bff025a04ac0348bfd0186044c01a830d15f244d460081db0ade30743ad842f04d60ce4382456f81822ffc09680bd182201a401b8021005200bc01a826304ca35ac3048c1b0bb20c44604430d80d22ff460a8d5f0186044c01a830d0e66079c6068035019d10d626d8fee8867134c864430d817a3044228800320fd085601a8215180a0c3417e9217061a01a45fe81e9017a304429780c117fe030c0898d5f1e8e0254302430d9abe303405e8c11022601a45fe843303d214bc0618f47085e0c32219c215180a0ce40348bfd03d200d413391ef04c5085605e8c11086630742fe806917fa14bc0608bff0186085404a80b9180e3c4c1c18c0c842b357c10a443380d22ff40f480bd182214bc06181131abe3cc4217c0c117fe00dc04a8097180e304c26a8661033a129a10ac06917fa030c0f480bd182214bc0898f3082c7434c7d684328183) (ReplayFast.packedGroup 6 0x301c8ab80bd0d5509ee00f8af908a2095411ac5af1f51031615184bb003e2be417581fb04de300c15d8c0710b6089406241fb803e2be412a910883eb0c640ab416b9f7e3bec16a4157806200cc60d8689183a007c57c8c1508a209546ec84bb00d605ac60281571806302c1e883c71802303417b81dd1f7e301c8178f49209905ae00f8af905d6302c1e883c7180230340ee87091826134c90f41578c7a452a041cc1102ae020c6ec4157854600c401984bb1836007c57c8689183a305437782bd058e301c601822110b603161468c190ca61a12041d085181501be228916880a311747444033982a00c460d80330d1230740288c050bfa30442f9806f101a304c264809700f20bac00f8af900d601f412a808305de3f1c18f84d705763064601826f0086031460b8f2503be07a4600816517f9031623391a2810709540188c1b0d1230740288c050bfa30442f9806f101a304c00f8af9180e020c77a8c0e81071324041406f80a230140188c1b0d1230741758471182a303c037807d00f23f1c60385f31f7630542618255003e2be4609808387be194c24887df1e922342019c051180a17cc0188c1b00fa1a2418b8c1d182a0bac2fe8c1100f200cc2218471181e01bc7e380ed180e027c11a406f89ae134460c8c13012e01ba019c07d0066135c60c916f22b101be2388c0f003e2be45a585ec806701e40768033087501462f9806e8063007c57c80310be601440ab406f803e0d9c57c40518062009c03e85f70bf2307460882f518a900c600f8af9006201dc6028277116600c402886cd00f201dc318891f00ea0d94608801f15f205ac60a4051981600c402880e3074d014600f8af900ee301413b80751abe303417481668063009c00f8af900d201f4018827704fa30146018c0b1f7a3bec114834f09760d0c6af90e7181e014470c8c1080a31344259403180a230740138631003e2be403e806f0062301431480c51f8e03b46038d5f05e602547968c0d0ef23c8438b8087003e2be4231846b181e305c580910316923062018c06f00a23074013863100fa3ef40188c110492305400f8af908ae009c03482550106300c77d82290d9a439c60781d5008a1f5c3909168806312ec0348437182a07d401e8e9104c200c20fac01f15f230542348255234501be00f8af900de055e1b38c04819f3bbc1324083803e2be422b8043097601a403e8c730106304c38b84d30f9a30642188ea722fe4772037c051183a007c57c807d05d603147e38c071abe3cb47908717019e3044266806e819f007c57c91f1003e3eda062c2eb003e2be425d8d5f00de304426b84d1182a3064609846920361dfc0f281eb044a2ffc3028c0c80df115c37d4051804e007c57c807d05ea3054076825508d2136426a8c1118263ea43eb872100de031463980431806452c0288c04818b007c57c827704fa30148a58c0280df009c60a801f15f2135460984d918223ea43eb872109b63064234825500a2301430f8081003e2be40348005008a010c6078c031df608a4873833906aa20ba028c01f15f209dc043401f80fa01cc0288c1b004e07d460e806f02ae007c60482f50d0203b200fcc1502ae01bc2f9801f182207d460e80511836009c039807d097e113c06282ff01da13540678c130fd20f9487c415780de17cc00f8c1103ea30740288c1b004e01cc03480d7021a302460a84bf089e055c602861f03f609ec6018c0b00ae2bfc114834300761d6c87383db07ea303c2168c131e8245aa0fdc06f03ea30740ab8c050c3e18640288c1b021a302460a801f1822113c25f9135180201f40fd8bfd196e1fb43cc885f1a9630320fdc157180a014460d810d1812305400f8c11089e12fc077806f0be601c489a8c0100e601a40ed8cb70fd21fb43f28f410f3210b40ea843110be004c1f28c0f181a206c609805921060fa20abc01f1822014460d8c15021a302406c80d7004e33e40ab406f803e30440288c1b004e01bc60281fb01ae03640868cf91812055c60a41fb803e30440288c1b00de30142fc81f5183a009c89a8c0100e601f40628c0905ea15bc60a80ed182612fc22784db07ca0f3460c40c5980a007c0288c1b004e01cc03e8275018a03b40608c14818b014460d8275003e30442fc81f5183a44d460082fb0602301c60681fb1e5901be0fa8c1d00a2306c0139135180201cc03e82ff1062453c69b914523d6301c0118c0300de03b40468443122644d460081f5183a305426d8c1904aa12ec04a801f182201c427191cd0fd60b6c3b68c0904160ed46ec406f812a007c608807100a2306c077810d1812305416d82a504f612fc781401f803e07d460e806f09b2470c21f401f80a2306c0fa8c1d003e302460a82d1004e01cc03485f30c42301416e8275018a1e5c3cd87790fde096410e821f1806015c01d83e707de303c609845b1fd103161858c0703ea307400f8c0900a2306c3108c0504ea0b742f9806f182a0b4489a8c010c160c3c5fe82a323a213d4601892d018a305a27ac0571ef50c2e0fa8c1d003e30240288c1b0c42301413a82dd0be601bc16891351802182c5fe81db09ea44e2037c1f5183a007c60484d900a2306c0139135180201cc03e80ed05b20bfc17d8301180a301c6068275044a01bc2f9825903f71de43cb885e80df44d460081f5183a0c0460681dd05f6)) (q (ReplayFast.packedGroup 6 0x3e0460884690b41022611490e68107007c1ab8af880a30ce40198bfd181a079c01880ef01b2007c57c806b240e457413b8c031836305400ac05110361f4438287170ef2001400a88d10102097c60784510be6422c6084051806230540198bfd01de007c57c800f0296179c74b8c0f0e3a2342019c06900fa05648c48051181200cc608806900fa056401880ef01b2007c57c8273182a04442288217010e1c5c2d9919c80a301a403e815900a21e24606405180663044034807d02b2022419c8051180a020c2fe85f904b5020e01880ef003e2be4174915d1806043c60081dd182a114470c8313181e179c60d405180d201f48af81588067352460a8c1700d201f40ac8089067200c407780d9003e2be42338051183a00cc604810f1802062c17b834906a20d146028c0d18a60ba40ee85f30c1a0c4c60d405180a200cc6044051803e2be460b846700d201f40ac803101de036406980d1021e062c1a88345234a314c1f987170c4e00ec01e80808067007c018830323260442018c0831822023c01884d716963062018c0831822007c57c803100663014139808f00a22ff40f38c0d00fa01e488e8c0705ba0b4405e87170e3e3c843cc8f2d061e3e5c2f982a318063bcc2204051982a020c60880310066301416e801f15f209cc034807d02b20ce405e87171e42095c12e80070be63eec8128c1300a2303a05ecc150106304400f8af9006200cc602827305a203140438c0f088640e2047cc15017a020c60880310066301416e801f15f209cc168808f181e011422e8f812082025c249408f82ae301c04e80bd0106304403c80310066301416e801f15f209cc168806b00fa0f9c06087d1012e304c26880ed05f6307404785f3208205462218e8c811f020c6088097182613440198c052116023c2fb8c1a8183020c6088151087205440418c1109a2304c04b843d0be603020abcc15017a020c60880310066301416e801f15f209cc168806b012a089489c91470fa217cc3c58f49018a303c1f38151101a46846098c1d0ca60a3a0a8c01f15f200c40198c0508860852062c04508ba45a2060c0bd006200cc60282dd003e2be413982d100d637e205ecc1508a630640188033180a0b74168801f15f209cc05e8167181a020c6088079098612f460e8c13013e419a05ec06900fa02240ac4083982a10740188033180a0b7400f8af904e60b4403e910b0182114425f8c1d0106301c04e82fb01da01d45fe80c510de02f2062c1e7018a3032041c033180a007c57c803104e60b7425f82d108a21bec2f9910b183a10740608225010630346d282150c9e1e1c14740c580d201f40f081e903b62ffc60c8c0106ee1bbc0dd80bf8ae2067a05ec06b1f19020e0198c05044a025425f801f15f2114401882dd04e60b440358f8d003e2be422880310066301416e827305a23c340f38156806700c401982ff1e9900ce60a807700620c0c00f8af900fa00cc60d802704fe11a40768083085e30441888c1d092a136c26a826b1832304c19c820122fe14bc0a88f57000a1f5c390806e8107306c018830301060d7460840838be6007c57c846900620b441888c1d09aa304c7d487d70e4240da019c031003e2be403e8033182212fc04185f30c1e184c3048c1d05c202f405f82791806302c3ed875715fe0d3433c8c0d06862ff432786f10d56079c60c87091826134c2b98cb0817f007c57c806f008a010c83240bd897e007c57c845105a241f2041c033182200c4181801f15f201f48a28c03008609e4037871f0f3245e41328495100d00ce30a80be8063007c57c8c090062306c0418033180a18541b34033982a3024041807900fa07ec01984c3097a307460982f5013e03b2019cc090062306c8c68c09006602f460382e3182a095400f8af900d6087c04a87d10ef2230419c81fb010601e4034807d03ea304c04f80ed05e6031460641f5981200cc05e8c0705c6305412a801f15f201ac0fa821f83f602f46038225181630240418079006600c460d807d019635cc17983c701da1a2418f809f183a0a8c6098653051907ee05e8c0705c6007c57c8c0b182a09546048083006601ac25d84d709a2136460c8c13183a07d463681e917f907d6329809522c102f600f8af903ea302c1378c03182a0954604808300f200c460d806b00fa3f1c05e85e709ae134426c83d1078e303c60c8c13183a3004606845d012e0bac0ee91cc83eb305412a8c09010601e4019807d181607ec7e381f50976135c26884d9180630646098c1d043e025c8d382eb1e1209ec77141fb9816305412a8c09010601e401980311836007c57c806b00fa301c04a82e31e5a1de4784823503f603b425d84d70e6e306413dcc6d23222ff20fdcc07013e22d40fd8c12846b301c04a8255003e2be403582f505e630746068d731dd507ee303860d0cd6307432988b683eb3054604808300f200c460d801f15f201f47e385e709a2303c609816b808a0142041cc110066007c57c8c1504aa114425f8083046a304a0abc339167e2ff2062c33f1f39020e041807d013e3ef46028c11003e2be40188c1b0d12307460a82eb03f609bc6018ded003e2be425f8255006612a470c8c0e817b0bbc8e04083982200cc0188c1b003e2be425d80830dda055c0fa8689183a30540628c0505822df40b5861304f6304c2698c1910b6) (ReplayFast.packedGroup 6 0x33a135c2fd04d50d3e35787f4869b1ab47af434580960fec7f980a4861f3ff433441d183fe0c3c0e884db033216d21a1cfc9187d0c4e25f88468623076c10441d1872a0742187c58f0b2a233a185c6a706560ca45fc407f8ba2020c0b18b3504560174161807e85ef183c41842ef881a17c216ec3f308710b5625c858d094e12ca168c6470ba217ac2f480651ef50b067aa8f4b11c10a367ea8f0b20550a2e263912084ff3f6c6d2838684fb047c0cf427b823e07b40cf427787e610f212fc66909560b5212ecea91256340212dc64711ae019483d425984b236fc6c2826f17f509664558b9704fa356a12bc55d0d961b9212ac67b1e2d08d633f90628467105c129423180c2015c0c3422598fe0e1a10fc09f09a644aa10acd370cc9080618c83d2811301dc04441fb88221484352911283eb13b441341678e7e04ea0a3c8f31491030e74788f2818308f487040bd83fe16ca047c2990cd1020e250866880ff02dc06b8eb1054101f64d0858715a901a6353869f06c100f626081eb103500e675b831e80673d0c2cd8eb71ec900c61cc83d6803f0404844401589663aa42c684b88023017c1f4400f80720ce40348c0500662ff4007803100223bec60189cb17ed004600f8011002900e600f8011006204440348c05001e00cc5fe803100fa303401c8c071396300c11480c2807301f46068069180a00e40198bfd003e2be401880ef04620e0c5ff8f9f007a010c60182bb048d01f60188c1500d2301401c803317fa007c57c800f019a032407782ed1e7a307403f87171bc647e2034cc0b001e0ba460682dd18120f1c1718c0705d630740188c15007200cc5fe801f15f203bc06b807d07062ffc3448c1b076611a419c8f99010d00e6007803101b2035c0688039180a0b741758cf908d900e600780cd003e2be401c8c0d05be302460a8357010500e600780cd00d100460078031021e302416f8c0d05b6301c1708c1d05ba3014066803317fa007c57c8011182200e438b91d3051614bc60b8435183100e6018810f18120044608800f05be303416e8c0522e2471a008c00f05be303416d8c0705c2307416e8c0522a239a2007c031001e465c00f8011002b04440184011802a003c7ba8c11019600cc5fe803101de036406b80d1003e2be48818c15183a130425e80111832304c60283ef181647846068039240d00560078f751822032c0198bfd006203bc06c80d701a2007c57c8339002a301460a84c3097a307460983ef1e2200e667c903d1835005660a80119eea304400f8af90982130c60c8c1d0c4200e2007c00f002a30140088069a2a200cc5fe803101de035c00f8af904c609a477e8c0304f209f46048c1b021e185460a8c011822051c423401180d2059c38b878300662ff40f08bff001e00546029097002230241c18c07238e08848ef4069801e0054602909700662ff401880ef003e2be40358f25000a010c3828c03067201a200ac015006203bc0478c0901820ed47c78015006203bc00f8af900fe059c00180bc8183023c6048015001e00cc5fe8031003e2be484b80bd03c207a40ed8bff1832300489281670e2e1c8479087ef018230448858c1d161e0ce47828604818300c40198bfd03b63004892861b006200cc5fe81db180244940f48c19003e2be422e84670182303a0b3c03100662ff40ed8c01224a07a460c80ef003e2be44688087181e459c2338c1101832c0460b40bd811e302400a803317fa00c407780d9003e2be4035881b0fa23c9469987170ef2001c04382590886109c2f9843f1821023e00a800f212e00460198bfd0062043c60081db182a03bc06c801f15f201ac40d8f250e2e011404390330022303a00ac00f00662ff401880ef01b2035c068801f15f201ac1398cf91812306c0878c151802076c84b881b0fa21c5c7a088d1002a303c00480050e0a094441a85751821005601880ef01b2007c57c88d10102303c233801188a2305c8638c10801f00cc5fe803101de036400f8af900d630340f38c15001e301419f920704ee457460d80151805003e0198bfd003e2be401880111812043c600800f181a3bec601921d0107007c57c8efb1806010c018836700662ff460a81e701de01ac13e8f611f7e306c1198c070c2641347a48fcc8023003c00f8af9002209e41398083180608a46024011806203bc00f8af900662ff460681e70022481c6024011801e007c57c80110086300c034c2290062014606b8262802300cc5fe8c0d03ce007c57c806b006203bc792800f181a00cc5fe803101ae02540018011180e0144601822b010601a438b8f21011e2bfc602408f867e095a041c03101ae007c57c827304c63012034c03101de007c03f8af880a3003c0198bfd181a007c57c827900a2301419f88a280a3486c007cc0d00a2301404780bd181e30540348095180e08c404b8c130062034c7c18c03001e0ce40198bfd03ce03bc00f8af90106030460441578b7610ca060c14b1e1e403a05ec08f001e000c19c803317fa079c01880ef003e2be460a845d229a0202047c03317fa079c01880ef01ae007c57c806b10361f4438b8f41182a020c0478c09181e031485c82791836300c8cf9145182217cc0ea408f80662ff40f3801f15f201ac01880ef10361c5c06c80d301a201a40418c090222302c1a1834f0112300c021827922e2))) (q (q (ReplayFast.packedGroup 6 0x14f4876479582e20ada285cc3f00ea01cc62f81890a161e445bf450b8a7a04c400d890109d2142a3c5c07500e61e2c0c4801b11ca080c03a8073030e1e4e098877f187e1aec244807700e6232c19190b517b233cc69d478b8f161e462a889068f171e2c3bf8c3f0036239435d853d0dae210c3f98b7f0abe24041098edb0b0e22223c5c77f187e006c47286bb0a7a1b5c421879f18be04c48b188ca8f13209410d47858f0a15142a189148f0b24042a088fe8eff01dc03a877f08523b3c3d147818f0a35a23bfc48901c603843bf878107661e2432183a1003601dc485880f11511e263c08ca28f0f01dc0398d708f0319343bfc77f01c603841d9848900f201dc00d88e507421e0437086c91bce242a3c2c5fd1add1e0603b807519c91dfe73c89068efb09e45c94489986e241c2ac8c3700e61924244477b870a1aaa124c6a70d461aa43158c4b04911d36039874c8ef318c4760450d882a165c3ec4333999a0ccc34d850c8eef19bc64447758b321492380c5d5045217aa372c0550119188e3c684b286ab0d5444f46199332167c4ca460f8ca6372a267c09b17410d5643f81a90346308a103c70114ad019e1f384730c45014602b8207011a035c06c914500a2019c81c892680a3081c02b808d01ae45141148051193a01cc02b8229040e014404680d101ae451426786190c1e249c3ba86cd06aa091c30f84071a7a00ec3728d6b0e6604b43bb875723551dde0c28fdd1cda157a3bac4091ab90d561aa873323f5133e02b8207011a035c8a2822900a2215402b8207011a035c31e914480272de400984ce8eb7024c507475987260e1a3a5c4bd09ba3da405347399caa148a103c649081a249c11482068e671aac27f84fd0075081e1038d370d21188632586208a2b1454742472f915e31842f741e383c607840ed81e71a05078e39781d903c6330a397ccbd19751c6e1c9829905a50896112838e8e130274581470781263e82382c52903811c062cf8a508dff0e441c346fb8a8a2832028c05101191b9603980551bdd1a7669e8e628d0b3a640e04677812a0b6c3e846078b261a4c25a81090ce5100e32486071c6a100a33ac2991e3519ce25a81bf0961197e64b863d058e1a4a32ec2b70d4a4382317c32b1fbd07ee2a981fa8c4f1fe464942c5858a0b342f784ab0cd118964c4858515811886206907a8c3f042c39a46138c26291431c89b08c371adc31a86d48c2b262c31a893e8c2718d468f46078c0e17a2305c037004a050a2fdc01d005201cc2fd46098d6a42d2303d0a7048a17c2302c6d106e5122603c8489186d16de09b85b68bf7050c0c342e99532161c4bd42e585d20b946c345ed8ff20cd2119c1271171037e196855300f210e406f85d90872037c354807904660cba29ac4ed0b3e14d22ecc13d028200ea21bc1d9086d17260ec8e488b83040469345b78b06202a2d7c09520d503ee07d90368b4708642e045a184e644da2c7c4c523cd095e1b782568aeb12fc79c45718b2e336a2b7c0f12015073618c81cc8aaf00fc823454f8a4e3daa29dc58b21e509ee0db827a856301cc15845378d5e1a7227ac3951c610f0635c83c089e3076c31744cd8aa22252264c4bb192112562c68d7689270e5c6e2446d8b263f5a229c58d15ad10962128dc688833a3425a443b80c23b6221bc0f321f907060f09028817f07e408f81c1017d10d62bb8e8a85f70bec33090d888531a8448b43f387e6309c22a844d088e2f421f9cdb107e6118422c8bdc87e7387c2338bce87d3473c6fb42778d3e1a9c13b42fd85fa09a2016c02d14b90f5e20685e90d3e34521e7c64706d90a16132914b0baa17aa141c63d0d1508ee3648851236a2e5417f8afe8447098411d42059d1a12c208dc6ad173900b608d8e6d0426046c2c98e6d040a00b425a84b100be041c87880b6840b172408dc3e914ca046c1028b631499081608d853d0b22171c1f98a52823710d41f48a65079e1a2c31883d710821fec73088490f02210c34783030d5a16744d98223040a16a408d4223936610d41f48a65079e1a2c31883d710821fec73088490f02210c34783030d5a16742d3811b94a6296435c84ed1dd214d429b81e70c62236446e863d14c217ec2fe842910720a14141811b0676010c11186fd0e8e052a102c9b3086a0fa453283cf0d1618c41eb884d0f7e21043fd868f0606167446d88df1d7a3f1451c89f507723db417681dd17da18f453286b50b3a236446e8a610cee19247698a4712c608143e88f3314a63b7421384f1029614ea21ac3e914ca0f3c34586310b3a21da1e7c3e914ca16743378593079e10c629e8134879f294c46f88db0b8e0e9c318866f07d229942ce83cf149a150443b43cf89b60f3a1f9c8df11b60e9c1f48a650a86192452343cf879e38543fb43cf8c6215442c885c7079e12c4733851c879f080c1f48a6514a61ae42ce840b148e150c7f88e0710ee19bc3478303079e308451c43e98b3a294c1f4854f0aae293452383f30c861a2c3378431086a1fc45e18eac886b1afc486443187d2153c52685871da6258a217c63704a236ca1f9c6471966136c3fb43e98b3a164c2e382030432380c51c88cd14550f5e57e8a5284030e5c100426b84d6394c1c343d1826e3b5a1e6c5b10fed0f1e2069112874f41e434943679bae22ba1aec5950b8d0d5e1b1836505fa) (ReplayFast.packedGroup 6 0x157c1b3836302aa18c412387011bae1fe43028ef51516062c01586a10fc60aa434583a71c1a19f4411879a805708bc1b0802b0a010d8e0c3861f030908c61b2880706c501a63fc86310bd209dc2e9869f0d4e1a942f8823d20f61b4440f8a8b0abe1ad4769802700d21a1c0a9835704620eec046810501b20b521ddc35706d611241dd4231826205cc2248c51148501a63fc86310bd209dc34f86a70d4a41ec2f886d1103e2a2c2af8ed300c2015c122844900d208c487b88430fe60eec0aa87390b56114c2d947398da22a2c39c88238b1a02b42bc43bba1ee21343df818304061e1c8168369073a0eec5498c468463015c03086310462062c0aa878704363b146fa40698c6217c402b80610bd217541b5818b104601a41e58692904734dc8a5868c903f009c318850d952a105428685e90baa176239cc7391565203e31c863313c1201e3808dae8ff31b34368886d082a157c64b86310b9e101c4b2805100ca009c130803b1a2e1fe47698d2f100e202e06c80e90435201e4368c9700ca101c01386cd0c62173c4b282610c0a1b4420a8a8b0abe0144399843910aa19bc154879b02691fe64368c9700ca173c3668631080e25941308ec1048d1fd634588810c0d1fc629e87b28fc7009c318846d0d251f7e06a8bcc8693060c1a4818a8fb7102c24147d988521ae23ebc67b0d151f567ec83608a3f0ebc1d880ec882f0f9c4a844058b2e105c28f851d080a176220bc59709f210a42ec84170a491ece01386310b7e0e9c43845238876148a3d8c1650b851ebe2c3895e8f5b0c9c1d48be9194d16262c485c68bdb161c5dd432b8656397a284c4e9026e17b428447ab983e27dc67447a98756195a1e2c3c515651e6e560859f15711e5e2ce8e6c8f2b3efc4114793864e07f40fc80c706d11e465f383688f170c743474789873239aa0d8c1b10ad51e1e06b8e768f0b18141b245998b3215447ad473994862b048578c928037006c39c470980361c22267c01b099d1cce00d87328877006c21d45d980361762201c01b08051a7600d869c874f006c1d3430b80360c2a10fc01b043d1dfe00d888c846b006c11a4011803600423a6c01b21cd1c3e00d90dc8d73006c6b546878036429a32bc01b154d195600d8d7a89eb006c27a43ab80360eaa302c01b1a790cbe00d832e8c03006c44945ff8036231a2fec01b1f8d17ee00d912c8b47006c88e459b80362cb22b6c01b1f8912de00d90ce8913006c833446d80363af2076c01b01d900ee00d803a8853006c72a43f5803639621e2c58713110e662c985bf0b8e3384083892f0ce60094745405f80be24ba12cc3790d4209621bcc01b09421744334829f1f4e0c3c758837d0832101c527430f80363e9c0ce910109420e0c187866720ce02ac61e436f85321954047425980360dbc86a85d11d96096403f436f872a3b421a1c635186909660418419053e0de439941d3816a1aaa072c58b21e902d600d8ffc80ef0a542cd80b500ee0fac1fa84b680ef006c1ca84f500760e0c0e9407580360264662803b1caa00a620287aa803700a400d8371003601d4483407387ba0fea00ec21907a9006e00d801c805716341e2401d8052241c10c846d1a75006e75c8c3f120e006c75c878516fe00a4465871111120e64447401b9d723bdc75c86b9120e1644014807700e603942d1836b0262006c465801d11ca0c8c85a86310055093e6c18bf304de36f2015d0850cad007600e802b048e3a7c01441998896350a03ac55b00e903962a88075805201d403982190311038e10c846c81c3162c88a4079823201e2069c4bf085501e62b0819080533ae400d88a9119600a411f88bd11d2241a014c0290332232c1b78c3f003622a400e802b01a6093c48586350c361adc42188490f3e20741988699064201e412380e30bfe038430040e38cde19c433a890e81c3006c4858c3f01ca01d42fe80e106860e743ac890105323f6c2978cfa80f30394071807900ee01cc6bc8d5921c617f43438258849f1b348db40d3805206641b780d30c7a232c00d88a9187e242c30d88430f3e0cdc1c98ed323b2409c48340d38052006c0cc836f187e122431888cb19de034c071831f00560074123807711520c246a78075199201cc5bd80791ac221d419c863d1216186c35b824f10861c3c3cf81e7066e358c89981151e0d0666214801b03322444323856d11d6156c483456d8036239446583231152122411e8cbf1a261e74485850b8f4a3412214c02900f201cc1b9855d1b1506663028029920e01cc03a80290ab2062410985fb1df200a2070c5fd0bf2219a014c0e118be04c43bf8c3f0036038c03b807500e600a400e802b1196142c5bf8143031214f45f185810b06241448086b922ca0c84191839503322394687838d085202d47d382a08a170384483807500e615440c440e180ea01dc285835f073a038410184890efe30fc00d89010f0a43b2285c0e104061dfc61f801b091223943c288cb1cae21343df8959077e08f4181878681c3080c00d80e111ca1e4c3c8874c81c3142c1fc807700ea10a407085510ad9038607080d30f11142e3bf878b0a1601d403b835f073a1e543cb85fb042631723cbcb7f0406122400d853d0f2e22242c383bb107e24023cbc2130abd1e56244877f0f16142c101807500ee0d7c1ce8429187e006c48087950e9a)) (q (ReplayFast.packedGroup 6 0x1b4432480b107761b4c4218bf1078e43ac17786a70baa08f46318a3704d60dcc5a689a882e73b9c4bb40b18c9210440fd8e8701623b940a08173027a24843438da1154a0944453432d865a0a541c68a9f04f91eee1fc813910da28da3d8c2430bdd125620384948f5f26e4634893a8f53076478a47a59d1602b23bcc5cb0ef11e5e65f8793847a43923bcc251084e180a29cc79f197e1ddc8b1433d8c920bba09cc4e90d76172c09c84270c060cf429c4777847a04c487246bf87621e4a29ac1031ecd145635f8534862703e418940b18c9202c21b7c39306dd11261f5851486a7174c224423386a608ca2b8c4f90ae10abe35882ae8ecb01ac7924739897a31ba387c06d1ba508ee31f823a81ff03fc8cc401f83be007a381c2eb1611083e358820e8dff292c5b6465f8cbe288a37dcf7f0e1d195e52586568cbf1bec509445793f631a44a5440f95a2161c4ce4401826e23b21cdc3230bfd02c620885f0805700ac22b80b11626103c2008d1b0c623b0400a802707360cbc05684350cbd15b62b682bb153d19f6056857c8cbf2e144614633986241a43dd8cfe835f1aec0d7461f97ca2b9a058c457005618c417780b1173e0f1a26aca7518d225b222bc457005618c434987f70d16135430f430b80ba0c2a30fc2ef081a3d0c259461592ce161c53345018a0229ca309c06100750fd65ed83f48b870e443d445238aa621aa22bcbf10055114e2e189d085ab102c47388fb05a900ae40f8ed30056115c22989d288af00ac30944538c2a1fc4291861f0c6a114c01584568c3f148c30a802b13161fc438846158a4600ac6ee45ff8b0e04dc3b245239da600ac309802b13a600ac00a86390c6615144de86bb0dae210c3cf8ee71285143e11f89c688af2ebc30a402b8c62146c01543c58b2243c2164c2c90d210eb66a28bb908ae37da1b3c701048d00ae00a8c97047a0eb401583c50a1e2a345348a3d138a148c19183671321143e31c850e878b00542ff90f70c72210c3cf8522805718c41d68c97047a005401585450a821a2c6788a6b0eee28fa1b3c2750f3a1e94757402b8c620d9c64b823d10da0fe476981550c3e18e41e286b521ee00ac421869b0f3e0cc4521461f8b861ad487b802b10861a6c3cf8331135d17fe4d689591371170e2c3894086cf0eb436880271da6325c00a863106ce375c1b9868b0d021a0c3498ddb1d8a46cc0ac81808a4729a465f8a3c8a2316048ad43ad8ef20eb2287c543139d0eb664b886d00ca3b4c318915b0722375c7bd8c491d561bfc1d687028a03161c4b54453802a26da1abc5e506ad112620385e884cb453c13244318b9e46d41f3896488371ebc5244231881208c2178c4150bd10b567548482858f039c86c426584ca0bc416742318b9e106c3ec41358abe061a00ac631002a055431881350d16220c3498231063e2fc48cd82858ba20f1a118c631046204d600a80270c6204d42c88a95050a0b1c71a84290bb222b2163c0150c621a2c33788830d2604d42c884cd1d8a170c2e3859d08610a16010841b05aa18c454a80270bd21a9434f8522826b0054318813502ab1a2c349859302aa098426a87f721c60b1c3774261a0e63a0a0aac65f1cd504d600a8ed304c218c434587b30d26164c3fa86070cde14f417a90e30cfa12841428e75026a05541b3844882ab05542da87b0826b45043cb813488930d7c848818084c3325c779886d192e01942e786cd004e18c44b2860504c21a2c34986070e6619ec3408f43218908568a7821482e705dc0b9848a805743ec2834015802a00aa1ddcaa10a822a621b0cc8b131d0c2e05b8f431be908c61e3869f0d4a103483d82ef17e23b0434587f7129213645d34015878e1a7c3528631081a41ec1778bf1004e0c2c118848b090601443ea8949002a0b2434884d91b4908c61e385d30c620bbc5f8802706c208c40bf8ba706cb2e1c3454361878e17542e98bf1081a054c0b4803b174e01747dd84b286af144435542318d4e08c216ac0270c6217c42f5841b0d0d01a635380688473105449182b684631a7c118422f85aa222c259412f8be2101c2ff4069989217aa015c63108920d843688ed30ff2207c0348419005611242f28a8b21ee210c3f9840707f2009c318812f02a60d4401d822f0472090c27385010106203c1e2850706ae2ada097c6d11da61fe440f8069083200ac224836506d6009c20386051516157c31881830f0e451409786a106d20e740f88c47124a3d42097c02b06d61b4476987f9103e01a420c83650abe060c3c38027080e181431884531c6a00ec09783bb03da2d7c49281070e35114e8a08692889300ac1b5802700d2101c20c86050da2207c2af87f91da618c42f585ff21c61a940a98365025e0eec0c1808d021a37d21ddc63103da2d7c4928df486cb1b4454590f710861fcc77a83f90abe18c4098817305520f1428789c50c6a2ad21abc8870cda2822015c02700d2101c20c86050ff23bd4368881f0abe3b4c31883570bca00ac1b2815300761cbc121870106c21b442af863103161e1c76289310552271c4e2893f0bda26aa1b2c0270c0a0d5c1b1881f0c620d9c5b28e3506ca0d840c443658c621e1c132835f03e2086c886831b1be90d5e01386310bd617fc352869f02a60d5a015c63100560d8673a869280571b4476980690832009c2038779103e) (q (ReplayFast.packedGroup 6 0x2b62200c58708011f562508d408f573f743d543f1a0a23eec21e83f10af11bce338866d0de51e16366886d0c7a325c21880651f4909de2e891f2845309dc77a85e8842b08a410a405780ae05a43c24605880e106430247ad95b204dc4d146c38e1a083a194c3290d9a1eb2308ca130b0e2552225c44b0c2113a629f84e88a6f0c9c75a44e989d21b0c29b47bba3621472055c0ab0971020e88091f301063e9c3ef81f90e111ebe24d851e8f573c7c33945dd8f1a12e20e9c42903a510862108665053e00ea27ac5dd09e91e5e21385430a291d6e14c86528bbb0a7c32b436f8f823b82187c4a1011e0dbc352830e8bb728742c2895484b3435412c42238bb6088a231c5dd08c500a627c8028836316140d8407580b601d21bcd0d506f10b162e882c48e73040481f450987be1ce204ec5870a1101de04e80768e9707843ad46338a8a1a52251c36b07520802018c211006111b666c886287a7128c05643ab872211b41d583d28afb026c04f857c86571a7c195868686bf03dc3a543299252329c8a7832886ab0d546148b17145218ca194cbe706bd088e19482228d2b04dc34a8b590da5097e1c9829904bd1e56528854314851e4e106821704691dfe4a789f91dce27b22e1c79123550a6e14d85c28efb42ac6a388e28e031514125442583d21092320c6490be114c6322869081cb1904298401b81ca006a2fac2670bea1c02217c427085d1de63188771a0f600aa381c023016d01be021806e8b0735f405b420f841e12c21c6c38d0b0609f20cccb6b1be211740cc466b88163e42329c3870766160e1c381f70719150613b858289df34fc47b446b81d63132232cbcb1c2e114470d424184822b3c2c2899288c7127c33442a9a0320aa2177c2ef22ed115e2a0845688bf13bc231846b08be11945e84615901a4684887444ba3aa32842258ca48c232c9459544ef88c613bc230845917dd13be5eb84671c55118e277846308b611745fa446397d6118c721460f8cf641b43ca8d008c0709bc38145839d1a160a2fbce8d2252443a2facfbf05ee3c6a29cc539171517669058f8101e2313a2ccc5990bee17e46ff45999b2e17d46d14583a25219aa2a0c541172211846d5454188ce11645c645399b2e11446cd45319d1a1834887424d97aa09345f040b58cca199c04f80b489df38bc713846917a5135626a8cd7170609cc6b244d59b1e1df46ab4457972636b422e8db685c70b8c1758ba285df115c13982ee88af37043078dd0867f1e6c6f48ce3067e367a1fac61105b9003e020803f001d0fa607c820a87771a9435083f4875b0eb41dd423987d208e48ff8bb8882310445dc844d1769104622a8e3887772efc70484511bf909062c38583133508e671d8445176503066ff8da30bf2384a00dd0e5118a10542cb8e1d0972017400d90d1016e03642538eb28163435c3bf86b8809b01340588ed312de030401686d1048229dc2f68a7c8183013454280b19da602c4060804d077608e430a86e900561ad436a88431082213422b87af1cc21efc7b682031cda167443389570cde0a0c26a43bb805601340608ed3023619b411c894b13f627a42f689fc847323a405840c18da20904058c0b1009a08e41dd853d082a0304435896b0b0a29fa11cc0b1009a08e41ddced30a0108e6015804d082a3b4c0b9823d144e25ac35985850262038453f4173918a4394870813d02821a1a060cc711c9902c6058804d14e6289c53d85ed1da625aa058c04d016214f47268649047102c602688c5082a165c0158a550cda289c4ff90d1016204c409e81410d661a1c06040b1877614c2026c0b11d7600ac35d8173009a00b419180b10d7600ac368897f216a00b409b8a9d0483154412040b1809a02c401686bb00561b54421879f1da62884479841109de0134058802d0d7600ac36a88430f3e2884479894489df3b9c4ea4411809a00b4191802b0d7642d409886d510861e7c3cb40b191d21aec026802b005a0c8c85a80b1082204dc5694411809a2572058c3230d7600ac058853d216a1ddc4ac43c5a1ca105486883bb848a006a1ccc78d17150cb62e5867118f909062c980b10b3210541b9824118e90bbe5db8bc10ca62e6a16bc0fd010109ae3c690ab05ad090613584b8844f1aec36a88430f3e458c098879318cd013635d804d005605ce36a884d0f7e210473087aa826704fc1c98e01065a1762058c8c521a21012026c0b11da61aec01586d510861e7c0268173044e19b40998c6912b623cc49e422793d625347738a0282e73b4c01580b1009a154411384f70732409a026c6bb0daa210c3cf86d106e60f14099804d02e628ca026c6bb0daa0f1409985410482327c02642418ab21924707413390922074421879f0d7628c454b8cbf047a325c19e8132844f154415b420f9f76121209cc393065904ce5468a9b0ef22702058c0b11da600ac727824105d2013635d86d310821fec424881d10861fcc0268a33145e28c43dd8eac809b1aec36988410ff6212440e88430f3e1ab48b18cbf105a08f4026866d192e04e47738133151a2a5c47a8a9b0b96109c113820e827325cc4bb8975027225f2120c02b0d76393c3698849103a09045198a2f082a21b451b87791351090601586bb1c9e1b4c29c8842844f180c27782512286089c3b8824084d73bfc795870d11ed02c676986bb0056) (ReplayFast.packedGroup 6 0x4246c482db1b0e0b846d18105171603146cd400d9b36367c260800d08b636642888c43020a04245c58d8905c20b6c01e8da31b0e1fa47a480c5815e12ac17d8d95174a0312288cd9f1b3613041dd85110e4e1cb47a487ef007a362408682e88a23367c006845b1b320fbc068850f171604340858d891a520b8416d8da31b0e198475480f5163216346a88c850af608ac309450f9b361304266c3bb01de41f42664501834a3432266c3bb0add116e6cd84c10776114c3f487e71e921f1c3ee845b1b12042408682e91885116e1dd8d9b05be0b8416d8d931b46361c22d8c43099a36540a4845f00ce2e2a266c8190ac6126e1c18d0c88bf16842ab445b877604145c5845b01f6368222dcda3077605246ca804507be0ff2229c3bb1b36103e07784dc801b366c6cf84c1001a310c0828109020e362401e8b8b1a52366c1dd80ef057301ac3f487e51e92007c0018080807b0eec65b8d9a801b366c6cf84c1077603bc048800d19a201b40f48f1c801b02446cd8d9f098203bc06c80d701a20034694810b1fc22e2c035840f0e0e00f46868d93171600fc6c483bb01de15bc38c87250571106e5c5803f00d636240488d9b09820eec077835f09ba0a9c3f28d870e0e00f468683831b2500360488d9b1b3e13041dd80d7081e1f0400f806b000200345c5810d1b12106c6cc835f09220a8c15582a70c9e354486c8d86883701ac5c5808b1d19103e1dd8d9b01de3b821ddcd9b01b2110c1dd8d9d08b211346ca90391b2d0fde64283d586f236621ddcd9b01b20eec1ea8da108b60fda1eac3bb0886201c1dd80d91b460f541fbd0c71b290f566cd84c301de11745c581050216310c6948ce707510eee29c83bb1b2d0f4e0b48cd08777041462183ab9b36042c69483a90e5a1fbc25f80ef09c10ea658c817519090de60d081a51a1a047c43d436b963e3432199c26d01ea0a8c1538d5106530bec6c342e98ade2e2a15cc0a7054e0e0c6c342af8fca2272156c04d13c501f6769851100fa140417483a108360c8c15684530f720aba156c5810ddd01f62c086ef08360abc156840f08a60ae4421807c85730ab42078453065208fc18486e90f1e1e7c15c83370666213403ec61b056a01f2199c7bf16c23db40ee86dc86530e4417442ad855a0abe1c98610855b0a8c108cbf10f0906d66408b3104de323a070c49b0969007657788e90422268c00e858715b2161457684f715de10541bc8e7d01c2016e02d8582803b298c512801d155608444d183330f5a0ca415781b50ec21d8c1fb8ebf0f7a0cdc15683be8653289410889a306662b64531836b15e619b41948cd286d708444d18aef04060ccc56c8a631cda096443885930b3a2bb429e85b7091a3f74339433393ca00745558a2506663db48028aee86672894531823f042224e43db87b50f3e2804479833706422a2409885970a1a05cc57284150036178c10a807f0a4a094c576853d0d421bda108cebb15dd038e3578332803b038c86d83a914c608444d1801d15121b041ce866f0dea21943cf882906d5084610880e3123a00745448a63075619bc07183a90d820e7418c83230dea21943cf8335047a47121d5d0db01c50ea60718f8504322bba1b5cee715b1038e57784cd01c50d1e16d873881c72894572801d1512298c1918ed313462b64071853f013a0ca611f89e4803b0dac1c883a9003a2bba154c2a908bd0c765588a41026e261a168c52705a10bfe0208b8885a3111c2a787d310061522159ce0b178211446ff42898ed21d4c08c8191046b15842d541ed87520dac19441bb86d60e4437785d112520a7414f83270ace42dc65383a91fd60f5418e81ed037608d41d59127043e0f4c19442838dd61a5c1a6425f8ba2097c0b142639de609162e7863f0d92259457f80eb05fe10e44284077947e01dc547915b0b262ae203bc077157609143378671157a3c6c33a82891416098c55f8ed3130a271c11f861b0612210c426878f0f3e1efc159833703523db2131c67505a23c6a122c245191229ac03b874904c62afc769801510ce261436a88430f3e0cdc0988137155e006c2cb841504b236ec3cd4263848a322415a8a6a848b143c50583931cd62ae203bc63d147e098c36685cf0506240c1dd8a0b0bd638d42f4824508620d4c28d8605025e2abc39986b91a2e04b48d6910d1d4a0d1c62b82c300ee3a0c4c2879b0b56196a1ddc26305461e12131ca6b050619ec341863d10da325c11e83bb1c6a28fc13184310d922afc0158c6687770a0c33d8abd141619b464b886d00ca18f434085cf12063b4c4c284070a360cbc21c8aaf0b0e0eec35586c9104a2afa42ec45110a9216e0858e7290af0914121803a90ab003c040436186c22682425c32f071d211e624838e907f03e404343cd8c8e0f32418c10109c520be3f787f4904f2bb4540825113bd2096015811a904718f430744638726174433a82991756118c32b832f06021d6a40fc6b11635203e3fc8cdf1031201e30691288ff312f474e47f5888a430a265cf290f9a14bc2658b3b0e551fc60228081211a03e4696455d8aba2b6a3f1cafb05ee1a3a3ecce2523551ec636586e28893144c2248484852b00547e44223852a088a3aed14f1b5e0e1a126c24d0eb904be71a803b048a04ba126c24d08a2117471145d58baa1ec2214c6a5175210a229fcac90a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x46ca8d9b020a310c00180a91a52012459787230ea2003411983811fba334403c8d0c801b043400380a90776022c0084007907a000600180a91a5201241dd8d9b01de00345c5810d020a01646c48c43012200046ce8b0108fa365c03884bf000e01bc0ba8c850396011c01e80a30e4605ac40d8d9305c207446d1406f815234a40068b8b00b2041462180011b3a001c23e810d00060eec0088233070233446869007075100466c48d291b260f647dc4007834206940d48d0d190a14645b24001801a2e2c0828c43021a362400180a91a5201241dd8d9b01de035400881a501fe34346cc803d097a0d7c1c28001000e1be46c34011801a2e2c00180a91a5201246cd8fd50ede1fbc037801107ce03d62e08d9680df366c0548d29000601247ea87690e4a00345c58105188603bc052404983ba076c6c9823319a100460828c4300061a8c35480d10092011c6a88c8502420ac2006c0a91a52366c06c80d500f603d466881db002236740378d9707ce10e4238800d0e3a1c843b687ef168e03ec6cc80ff0956310a07fc1a905b903ee6cd84bd08a501be2958312802302a469480f519a2076c03d806b0006366c0778b011b2e12fc1fa81091b1201bc7a486771b0e08dc07d809701263664686812b002103ee001807b015234a45808d9707ea04246c4806b01ea33440ed8d9b097e03bc0378f490cee361c07d837f1b2501be03d8d9b00de179c00640fb80f602a46948b011b2e0fd40848d891b3612fc07a8cd103b601ac1db80ff0ece0fa207ac00301aa049c1938158815302a46ca80d101b2035c2fd8d8901aa12dc621810b17160eec2b787190e4a00fc00180ef01a209b407a80a5007a35440d08d0d00ca069c19784090c163212054c0d101b2035c2fd8d8901aa12dc621810b1716000c35186a90776366c07780a91a1a2ca413681a7055632146a8812108760f6c8ed40a981aa035c06c84b7188603442fd8d8902162e2c1dd803d04d9019e2b08066807b000c35386a30d520a9c01e40679032366201ec77b1b0d00365c583bb0ade20fc62181091261000e6cd80fb1b2e12fc01e8c43015236740338b8b020e34a40848d89001a0eec06c83ab11c2000c1578d931fba162405e42af80d603fc15743ab9b3603ec6cb84bf015236740338b8b0e421fbc44e40fb875636540338b8b007a310c0848d89001a0eec06c83e720a610e42f984711b4224c407d871f104218ea1d5c0a900ce2e2c01e8c43020e366c0848d89001a0eec1fc81110fe21c843f785350ff2368c6cc83ef1d1a414c306848a807b00f46ca80d101b2003406b83ab1a5217ec6c48067171602a46ce83bb1b3615bc13687170e420a8c15582a70f821fbc6a88d87202e43646d1864f0cc246a46cc403d81a2036400680d7075634a42fd8d8900ce2e2c0548d9d0776366c2b7826d0e420a8c15582a70fde35446c3901721b2368c2f38661007a12f46cc43ab80ce2e2c01f800d0776238438c87210e4a1fbc1dd8d9b01de035458c80a509ba321425e83d485bb0de46424067801a0eec6cd80ef01aa04140858c431a52019c6ca82dd034206a40d28c851a1a0de413e836f9b32158425e836f10310b760828c431b36019c6ca83bb01de2cbc822872c80cf0b740338d9685bb366c25f810b1a52041462180a91b3a00341dd85c10fd21f9c7a087dd0e4a2c6464282dd001210ac194c52b060b057466842dd820a310c08582dd1a510be613e8d0c85bb0be418240a986520b7462180a90756365a194c2dd188602a41948d9687eb310c194cb8b1b3612fc266430581de035458c80a50b1e0fda16ec0a91b2e0eec6cd810502122e2c6c481111b2a0b7403780fb0bce368216ecd9b0152365c25f83bb01de41f20b5c39d076e03fc1ec88f0822304145c58d97077603bc02280810e421fbc6cd84bf0776103a062c82f0e4102a600683bb1b3603645808d95015236840628c43020a04245c589311b1242e438f816b104236647dd85f30c7503160068b010776366c07780c51b1204345c582dd1ece368c0888fbb05f73fa46cc41118142003430b811109650b7617487e8822315cc73e8ea2818b00345808d951b36028406c80a90606031423b8b8b022224c401e85bb1d0205ac2618d991b463eec2b98616818b414416e861d0d2102a623a83f520a100f61dd8d9b01de41f422f400d9b36367c26083bb001a365c01e8c43015234a4085810f1716362401f80c51b32106c1af830516ad03160858b8b007e043c6c480c51b3613041dd80ef09ba2d5c3f38ba50e4a20cc15182a706510a2e0ad8cd0815302440388d9b07761ce40628d9b0982143c5c5810d1b120b7c16d8d931b0e114c3f387dd0e4a02a46cc83e50516126a054c0ef01ae198407a8d5121b20a8c1c1850101510ba61dd82e8818b368c0628d89021a2e2c0878d290776366c43187e905d33d242b740c5812201c46cd83bb05c214d439c87e91a523d2408582e8807b00346cb8d9f007a36641f281051716366c6cf83bb05f603146ca42fb808a1fe43f487c707f903166cc8097020e34a40848d8900e2366c1dd80c5068e361a062c109020a366c06b80c500de0b0c86c85e71a8101be5c58ba500de354201ec03d018b1c843f780c4807b366c26083bb01de00f427140c58776366c260840e807b041c69481051716366c1dd80ef0572) (ReplayFast.packedGroup 6 0x1845c58f411ec6365c26b80bd1b260edc6c490cd21260e2a085cd9b011604042218e3c817f076c6cd81a11faa1da43928b2f188606f41448d0c80c3366c080808b088640d4846401f9b36022c221853d02e205d40af8d291716334405f8d9708de11d46ca8da1211a1c5c3e080cd1b3e018400f8d0c819b423439087ef09823a72030c4d7084607e484e8d98803f423438c87c50e2e3ca401380451b2e076c035810100022bdc049811903823c8c36380cd003e206c6cf84c3097a368c6cc8489167a0fbc6c9833b02161bf410e803b00c2145c6a8410b87c20f8c80440cda11a1c843f780cd106102fe045840d017d04166d0841d17163d047a4856f0102021c6218009126209c441a859905ea00ca05fc15f19a205c46948d9b02ea2e2c189852f1b3e12fc20e810101162bdc6ca8487008a42341ee8e190c621c5c38c8f491e52041468680bf084612c2082c3130a5a14cc0ed806b0202024c08c8f230dfa0c942e68839106e1e9c775834081f71a142ba40df8202132c3b38310815300cc1384095807e41da045c0a9011605c4694408b815205d45c5808b1b2a366c04a8d951b36423439087ef01f2430c6cb8e8d05f502a66ce80731516022c6ca80010152366c37280d18b5615845c5908d0e2e1f0440c8d9909a63fb469f85b2815302a46cf40b18dca2e2a054c6d11b3a022c6ca800101520b447638d97087a10fc371802501d21b2c04688f6815305b40ad8b8b19a2118429480768117000403180a91b2e02c46ce80d11b3e149c04540d1816201cc6ce8a8b0152365c6cd844d00ee0ca42958cd102b61ec427740b180e605c4694815f19a205d45c580a91b2e366c189852f1b3e157c3238cb30b62136c65a87f6811701dc22a808a815301cc7698c611dea173c68b86c91516326202cc12302420f9c02c40738262140c6cd80731b3a02a40588d9701a2334406b80df171603f407d83e7027e06245218989040603fc2a387ff10063ca438e81c10ade40bc5c781ac81ff14a48248d9e81f7037c5c58d9b015202c46cb8d950147423439087ef0ff2028a06fc0a900021b9206bc00108b2119c6ca8b8b00c60232068c0731b3a366c068846701ab05745c540d180e602a40588d9701aa04fc74680d081ab412c4358ea081a336646cf853b15822f9c59340b180e636746cd844d0152000403b85270a56367c6688141027a04fc0fe9061121216ac2c584f7064e02c456185b309a6136c6d18671158a0c3c33940a980e636746cd80a90816365406a8d97090a0ca406840d588f22e2c84687210fde1fe46cc8fbb0c1a368c2618e9c81a301cc2058d950152110c6ce8d9b0a0603546cb847917164234068871c81ab102c6ca844300e636746cd8503217903464018546815301cc3ed8073081621ac05485971de21a8412e84b081533eec47340a789822e22039c5531b3614646ca80950a0605d45c58045211a1c643e2807307f6365c1ef80a39d1a366204ac45d02ea2e2a045c08d1715000e001871880f305b4694406f8b361a42033c4bf009303dc02440599d2610f201ec16519a1001e26184c11b4619546cf40038f8a01ca000c007188604145c581091b1200046cf803d1a52366c1dd80590006361a02cc06b012a0d1a001c007188604145c5806b021236240008d9f007a34a40ef8d9b0982000c35386a30d5203bc3bd837f1a1a364c04983b71e31001e0008d9f007a34a40ef8d9b09820eec07784dd0fd61db41048059190a00f4694800701aa06840d282f880b3366c0008d9f007a34a426083bb01de011c0d480499982029201ec0011b3e036406a80d7096e043c6218d890092321402c875500ce00f468681e5034e045c0c7406780b21c9c06a80d701b212dc621810b171600fc07780a680b3035406b80d9096e310c08582e91715012606a80d701b212dc621810b171600fc08780070002367c00186a30d520eec6cd80d1024209ec68681e500920164116843b07b6019c49882470bce0a8c6ca90a31fe60ff2033c00301aa035c06c84b7188602440858b8b007e043c6c48d9b0002367c26083bb0bb20b7c16d8d9306fe361a02cc0d501ae036425b8c4302162e2c01f810f1b120eec0778ba51aa2155c1558fb30e3101260878d8901aa035c06c84b71886042c5c583bb1b3601840318ba51aa236542ab82ab1ee6428a003c00100061aa47768d9b0002367c26080030702364c1c281eb1b0e001c62181050212041c5c58d891a5216bc1db876d07d1001e00183811b260e146c380011b3e07ac6cd84c101de001c6c4810d171601ac174904c800f000c1c28d870702364c17280011b3e07ac07782a700922e2c0858d29000e3f9a024cd9b0002367c26080ef00d645ca008c8150fd6138a006ccc1165d001e0008d9f1b360eec236400180060eec07780a91a5201240008d95001a2e2c3f8871d0eda08247ee8011188602a469480591a1a068c6428003024200046ca800d02220eec5c587f10e2e1f040038d9b0ac220646cc83ef198a037c4354059800236541dd80a9001a2e2c3f887170f82001c0018d9b01aa04ac0cf8b1f00cd00460008d95077602a40068b8b0fe21c5c3e080071a52000c6cd80d5034a03fc6868d990256067c2b08818801b001c00080a91a52000c06a8105188600340d281a91a1a3214095819f00aa050c0ba886a801b)) (q (ReplayFast.packedGroup 6 0x48c0018cd10a5640343ff87cd1e52132c7ab81c11b3e0dac6cc4003801a002402c85031b2a3674223815b1a5205745c5804501f2000c040400d809600bc6218087001a3342043c04b000a164c02c8d9d00123654223841d0a5601dc6cd84b1090a03ec686816d023e2c7c856402f800a20ac004cd9b0012365c02c8d9d097e113404387e90fca3d240178d990956310c2b78b8b02ba05b46688d290a56076c07a40878012365c02c8d9d089a12fc043920f1715021e0048d9700b236740b685c11a5100be02c8d9d089a012c7a08f491eae149c29583291b3e33445c5815b0ade34a406f8c42801301646ce83e700122e2c239815d19a203fc6cd80d700ed00266cd8009188600bc031c0591b3a119c2b787210fde1c743b687190e4a03c402584dd0982130c25e8d9f1b46366458f809f066634346c48437000e34a2004c0591b3a012c00088c90956366c6cc84bd00c62e2c07e8467012a1fa43f38f490fba40bc04080871aa200247a182c3092224c40a482ee80c7018c0008473011900be1f380591b3a0004089811d023e3344686806d012607840178c431b3600fc07f814d0e9e1fbc04a88e3171502566cd80591b3a03f42338072807f12ac6cc84bd088611cc2388b8b1b4203f403987e90fca3d2440d808705b202a4688402f823a334408f8d0d03c2024c036802f07ce01646ce8001012a110c2398471171636846cd80f10ade00fc38b81a51e5234a43828d9f03e6135c59e80ed1b460b648384095823a334408f8d0d03c2044c02c8d9d01fe05347998e970ed61c7421b8d2902da2e2c2b784671b35016600280d500b202542c9844080b300142c980d500b2153428c820480b300142c980d500b212c4085c5591d190166085804b01aa11bc6308ef500b22e52085c0050002012c2c9903b119103560ba80d19716365c6cd8539097e03f40088d9509ba1fa47a48105205e179c6a840958ab20012025c04b188600140e48e6a80f344f45c5407389560bea025c0050342012c6ca8073171601e46948d9b012a16542e39181160214e203cc073034206dc686828b00f22e2c078907480f31d4488f403f807e11a400f407380f2366c002804b1b2a01cc0ba8d9d0342080c2e2808b1b2e113425f830503b60c4429580f50ecd022e239904a80e703cc1098d288097012c07880f300f22e2a025c04b1b3a05d40d08b8b1652366a025c07319a2012c06a8d0d08c215bc38e876d086e056c694404b80e633440d0808b1b2e111c025801f01a9022e0db8d29013601cc668804b0342000405287290eda08240ef81dd1b3e364c26b851f126501ce02581a1011614ac2948d971b3e03440db807281a3135c02581a11a1a078408c80a50e461ca43a8876d03220c442b08ff11a51022e02581a1211e068474b876d03820c4468681b71a5101ce69490590621007e2b780f11f0d003608e8cc4800b03446cf800d1b2a007c6cd808b000200140ad8cd100e6130c25f84bd1b46365c6cc847108e6027c10f8da1000e24c4373867f0056278a039c0d11b3e001400f8d9d00e614ac6cb84d71fd901ce002800d1b2a018c039810d1b2e042c0f08d0d036e2d92086c0d11b3e07cc0068d9500c6366c045800107ce11c423984d71b422e2c01380fd01da0b6441d8d0d023e06dc5af829b0075042e00f8d9d1b36022c2218e9b01ea1c5c08582d71715042e0b68005801a365400f8d9d1b36022c2218d29000a11cc0ae8d9719a214ac25f81db01ea1f942e040f58f9a3ca42158017029900166cd8d29020203446cf800d1b2a007c6ce808b08862e2c00280df188615bc04a81890e4207f43f7837905f5037e0808001013223242558d99012e12f426e87e90fce3d243ee88e1205e00246a884911e860b0c8bb8d8909120abc6c940059716366c694801f0116110c0d08095188600140c4409582020252002c1a1171603446cf801f1b3a366c0458443037a34340ec8fd50ed61da43b78f490ea61fbc47080050322158475080f481a3366c04580d10342037c668815d171604340858d28821b037c145410b888611b47aa40df81a206846cd84c1003e3674045844303d214a406f8b8b02163ca4086814d1a52001416040df81a206846cd800d1b2a022c22184731b2e037c03c40d19b36130400f8d9d01160344694815b19a2043405f810b8886042a086c52903d23ca440887050b4a34342b0827a821703f42608ee081a3366c00f800d1b2a022c0688cd10406110c0c484731b2e132c8c540d19b36022c221815d1716218c030c1df02021fa43f582b91e921db42b78087205e0fa462183071aa23d0c6c4400d803e36746cd808b088601846cf84c101a234a40068cd102ba2e2c008d08d0e421fbc74e400d83be04042608529002216942b0800d1a1a1d14382400d823e00340cf84dd03ee1fa43878d931e660e940a7400d834206f40068c428023040400840d19b3601846cf84c1003e36740ad8cd10a5203440f48d0d04f615842d2816d10262e2c7a4908c81a301846cf801f1b3a366c0ad8cd10e0a3a5c38e908d017f05b45c5406180c234a40b6801f01a2366a030c3f9003e022c0308cd103fa057424284d70b6501866cd81010116110c05f80611a1a047c0fc8b1f06de067a030cd9b0202022c22180610fd21392030c0bf0216366c00f8d9d086e310c0c681011762) (q (ReplayFast.packedGroup 6 0x34346ce8003190a12ac63a8d9b1b2a116428280870a8e152c29486d1001233441b08161034634a2043c003190a045c40087ff0e7a3ca48158f710346021a04ac013188600dc6cf8d9d000632146cb85270956366c6ca8575213e3cd2024c0370092367a043ccd1008f058469440378026310c6ce8003190a011c01b85050121011e0098c43000632140278090806f000c64280191a1a004c62180471a52021c3aa8f490e7e00dc048c4ab1b2900de000821f006e000c64280191a1a045c0098c431b3a40ac0d08091171642346cd4091813e014c3868291093a0cbc7524087806e15840018c850032343408b8d9d032a032c0f08cd102c2366c5c48b8a806f00646868013188636740018c85000212ac6ca804f0a0a011c694821f006e3aa46cb8d9b1e6a1f0c3e587cd0e423d8c8468cd102c22e2a023c117034631dc7ff40378c9e000c6428d9d0026310c2558d950a0a013c00c8d0d022e027c000829d1b0e00dc09d873b20de364c2448f1a806f000c64280190026310c0d0829d1b0e36742558d950a0a027c2568c75093e00dc353832f1bc2014c059805d1b1235445d282a5134d00de073910d0f5500660098c43013e00040238d9f09a607e4076801903422c7c0108037025602dc21a8eb509120a4a00ccd9b1b3a004c62180471b3e134c2558d9508b2000c6428505009e07e4000809f01da021c668811520561cec3a187830f9a1f2c7b18d97220e0fec00c864f05b20a741478d86810f011c6cf801318863d146d480131886011c6cf8f45037234a40e1812509a612ac6ca81f90002027c0768d9b1b3a014c0438435053a13d424480b4810f11640018c850a0a013c1ed83ef07f6365c033c7c700ab1fa42e040479b36004c6218d9d00aa019c0dc8d2903be0404104876f0fde011c431406780aa004c6218d9d0b3a000c64284ab1b2a31d428285bf131d01560098c431b3636742608003190a12ac6ca804f0a0a116402a84dd0fd21f1c1ff40559b3636740098c430342123402484ab1b2a11640018c85009e1c34260818d017602e408081031a5236240b082bf1e8633446c38d510a52088421284f30361004e0018c85002601d46944013800632140098d0d034e005a009c0550092367c2bb8b8b1b3a019c6cb845509a603c46cd801703423d14740801319a1019e02a80491b3e2e2c00180671a1a005c0d08f45030d019e0018c85034e05440334055810e023426880a11b3a000c6428d9b002e069c686816119a201546cf85771cfa3a0202ac0f7098214a402a408d800244f2043cd9d1b2e366c2268d971b3a000c6428d9b002e03dc0d38d0d02c233440098433010e367a009c52b097e00040438d9f043e16e416c801303ce1bbc1bb8d92810f12fc2658ee080f3000c64280758352005a02cc4d7000632142da804503f207cc3b48d0d1a521d4c7ff40499b3a000c6428b8b0082029c6cd4047889a05446cb40179b3603dc0018c85008e01246ce80591b2a11642828b2f068a1c9c00b816680b3366c07b8003190a011c03a805902a2000403c806780063214023801e80b301246ce8d9b000632140238d97089a019a024c0591b3603dc0018c85008e01246cb84771d1a01d66cc84bd19ce0292024cd9b0006321402384bf00ea3654222804880eb0164000847d11c501660018c85008e2e2c02c801e80c711bc74640599b362e2c5948d9501ee14e4234815107ce36842648ce7224501560488003190a000408a81e91e62371c16c8747099e1c9458c8d288097149c29783d31b3900260008009227a00241f38d9b000632145c5804101fa012c21c84bb00aa3684234907e80ab0024025863d1de9012e6cd8b8b01fa000c64280410002110c238846f0102368438b871d0e42009c794876d0fde012c27184bb0986409407686831b45012e6ce8003190a01146cf85c51ee207bc6684045800632140fe81f303f233446948d0d03460c42004c0091b2a366c0228b8b005e042c6cc404588ee3a3484c402fa11a3e6c3fc401189ae0c32004c8711b2a366c008802f001233446ca8d9b1b3a11640018c850a0a3a3455785291b3e16e4258402f88f21ecc6d04009801205846ca8d9b00232e2c84680a30e42122c3f787f91b3219147dd400986ba17146948d951b36367422c8003190a14140c58009130611e46d086e70ee2264a004c003190a068c68685931e8a12c2001c005009601640018cd1023a366c004815d1716018c02240098b22056c2e340039b3601545c5802f0006365c0048d950022130c59e8da280ab00bc0028059001200dc0018d9702da171402a8479124e414a02ac0031b2e001402c816d0b8a135c82e402f8012365402c8d9d000200bc2218461016100be0a2804b000a00bc03a8b8b00aa3fec0a1407580b201ec0c4402f8012365402c804b000a00040178d9f03e616e46cd816d1716018c0088c43098623246d1903b0e1207143dd8074805f00bc68680591b3a14a4382874f1d2e201438e85470a0602fc025856f008b3314621402f801236540178d9f008a05b45c580cd1b35011601780590b8a0012017c09b00da000c6cb80091b2a012c00084d703f22c7c13e80ed1b32158416c8097005e34a40ed8d9b097a040464a402f801236540b68d9b101e2e2a006c04511c1000e0048d9500b236740258005088e003428185910a3a) (ReplayFast.packedGroup 6 0x310c0098d95002200246cd8101000e366426381df002e334400c800b082e368c17082e71b12361c0e381a110e5002e6cd8d97001a14e4226800a801b001c6cc83e51e923d046cd810100063214069800d1aa62e2a00ccd9b0202001c6cc87e91cfd005e0018c85022a004c6ca80091b3604040038d99098e077c27087e90fd63ccc3b6814b1ee21cac10583391b3a365c1da839f218e11ac6c94013802201e46218d9b000e36640178398802300246cd8101000e36642638003190a110c0088d970026365402783df005e13745c587e908ee1f1c7978d9c802700446cb8079188600246cd81df000e366404b8473171601ac01f4011888601e462180091b3604040038d9907ca005c6ca80131b3a149c0698f410021005e0038d9907ca00246cd8101098e00bc26e8b8b0fd200347a080d28027110c03c8c431b36040423e847b020a00463f48072801b012c004400b82d23672004c0071b32002425e8d9a801300246cf8011001a368c0098d9303ba367c0038d99012e000c642800100162e2c02080f911c2005c38e82e50eda0114384400b801a368c0098d930012367c101800300020064005802705ca1c240fe8184801700246ce8d9f00063214036800b00e233446cb808b1b2a141401b40279b3e00346d184db0026364c0ee80071b32025c0018c8500021cdc3cc80791886026402980270342068c05b8d0d054607e407682f51fee3622013c1dd000e366404b881b0ece3f546cd400d801a01e4621401780d6005a006c0091b3e0034008c0111b3500360098d9305da07740038d99012e000c642800d171601ac02080f9002f3c04470400d801a36540098d9305da367c0458d9700e2366c0038d99012e04046e787ef00e500360098d9305da07740048d9d000e366404b8003190a14140068b8b002e01b40058cd115ea310c0138037800e36641ef8003190a013c1fd87c30f921f043a0848f027615840d081a317ce343200bc0071b32025c0048d9d0026364c0ee82ed001a2e2c0018c85002e009c62180f321661cc2013c4430f19005e0048d9d0026364c00b80198202366a00bc0071b32025c0ee82ed07be000c6428505009e1f443e383fa801b01ac23080f91e020032009c0091b3a000c6428d9b00260bfc5c5401380f2310c0048d9d1b3604046cf8003190a00440098d97002e36540338f34802f00246ce8d9b0002367c03c8c43013212246d180110202004c6cb80071b320f9400c8da108fe005a00cc0191d91005e03c801680333d0402a4013800202642448da303fe001c6cc84d7003203b42d182d905e6361c6c485350fda142440b8d950cf20f9c239905e802336742218459089a36548258d968013367c0048011002601e400b85388033001c00088a103fe168c8bb40178f1a310a009cd9f1b3600246cb8003190a004c5c5804101f2020439087ef000e366426284de8027004c008800111c5004e0038d990012365c26283e5002e004c3f38d9b02023fa2009c7dd000e366411a848e8023004c0088013002f001c84c40138886001c6cc80091b2e0f94262807100063214000847d08f6366c5c58da1020201040408027020a1c5c3aa87cd085a16642448d9303ba41346c3870903f23ffc68640119b2a00246cb8d9b020200442408b8b018a4232008cd95000e36646cd81011b2e36840088d0d03f21fd43f487e71e821f740ea88190b3215847a740119b3604040018c850fea068c0ec81011f121faa004c203000e36645808d951b360404004844308ee2e2c615908c8013135c21c80031602001c25985710012157c258858d1d421572003c003190a001c694801100ea310a008c0071a5200446cf81df1b36004401b81a11b36001c69480111b3e130400b8d970202004c00c8e8d09ba11dc0308b8a8023005c6cb80071a52366c0808013000632147468011088611dc6868b8b0b92158402c4037800e34a4080803d041100460fc8010802f001c6948d9b002e36540248d0d01260764031806f006e011c04f800105b203b40ff8d9305da0b9416f8da31b12198415f8703054101be0018007009212b40e74063888a12fc0388fe28093011c01b81f9061900de6cd80171b2a111425f80071a5204046cf803d03be082426e81a10fd201847a080371715011e6cd80171b2a111425f80071a5204040018c8509a612646cf803d03be082426e81a103461f9468684cb17ce334201ec0171b2a004c3b58f49211a2e2c01e80851b2d00f600b8d950ed63d248468b8b1e82367c01bc04b0ae9006600b8d95088611147468d96800f005c6ca8013013e00046cd8019171601ac07e908d0e2e1d4401b803d1b2e13441f7800701da087c26781d703e2367c6868d9309821c1c17682e51b4619840ca8561094d001e04f80131b36006401e8d9709a23eec746847502ca334400b8d95171642347a480e71b362e2c07e806b0002011c6c981e71cb6001c2fe904d1b0d011e180806e807b005c6ca80191716423439087ef01fa005c3fa8d94806f000c6428115007900660bd8012802f004c0018c850956310c0318d971b36005c07b81a9034e34a4686817b171614e442a871702ca334426581571b3d004e0098c430122021c0d080490032343401b8d9f03ca000c64281171b3a40ac39d8f291ee233446cd828d008d021e04a80131886012401b8d9f0032)))) (q (q (ReplayFast.packedGroup 6 0x17bc1fc84070832363400c803d00860004729826905fa0374425404384de1e0201ec3f9137e279c4e68947136a275c2e583230b0e13a44ed401980f60bdc3448003237a26fc4e68947136a275c208839a8023325c007858d22b6013433e8037003a0dcc377833d173200447e58495074e36343f1803d0bde106442d805f00322c3c4258c3d09323f6a01ed15b003e17842ee8018806f16348ad8bc5003e32ca008c58d0cfa456c007804d067a3b4c64b8373003a00441f8803d0b1a456c0078373067a325c01b85eb0efa17ba01ecb6716aa2c1c5da81a5007900de19e8c970b1a43a48ad804d003a1a9434f801f1ef2000c00485e10971004664b858d22b6013400e8ed317321c340088b54803f2c3c49a401197323b4c3868b670b1a0cf464b83f1176a00f40d1805b1641003e2c68ed3192e2e6402780630832105424a858d1f96011c19383390dde456c19e8ed3192e2e642b08499015a203421a84ab0b3a45543fb83cd0c6217843be86ab001e0e741ba801106960d6c28f868f000603bc848801f006e35d46838d23187613c4665403784de457402282eb0565007e5da8b4116aa2ee417184bf0e95003e3fb86310672212c7ed868f143200dc087803501de1f7c63088710a7a0d54029835103c6003c104876b0ed21dbc7a487530fde064c00f804316ba213c25f84e08087010c5a7905b1849007e6848b5310ba342a007cb4506720d54032801f001e33f46ba809300b1007e02180551a5634b46178451003d01965b88b7716d22cdc5a882ed09861d2a02ac33904de45744a3893d07464612029c00300aa014c5ef8d3916ce180c69a4053867201945908b5500a62c1a032d15d01922d3a031c4950b1a3f2c3778c97219617bc25c8499015a10d434f86bf1afa147c07689351f5e27ba023cc971732011c7698c97173201862c6804e808f453c14380ad086a45544f783af008d016602c80a5188230e461682eb0f510166393872d1e661fbc79184e1199d01566918d07187631ec029c1d90db9013e25a8d7d0ce5012e2c3869480930a8450c8b72808f0d64067404590c22732020c251000500f64cb8427131900de6ec8ddb0bf900667668bc0801b006415a800c805f12a4047400d94e600f46ea800d142600dc1cb8019005e0dc40018e5315f60b3a01fc353048900f60068a13003200dc3218ec0806f00fc11e8037001a284c01f823d0032191c71a8ae10d9200f468a8f61086100fe00c864714e627447e08bc50be22b446f5869f1a2a2acc77a842f159500f65398a990032190c346866f1912292201bca9915a227445398a49064632fc285879c805f29cc6ea8921004e006656a802f14e600345098a49006e319c11e825f15aa00dc0178a730d761b54424881d15a6013400c8ad1065a274201bc631005641ec2068858805f0034509802f15a62b5400a86b51eb22124420881d1cc200dc568867112ae0a541ce91ad001a284c48c8acb1a3222ec0ce8403156500de00a8f59064e00345098393123201f43668c9710da2ef4121874d09fe2b2c0fa8acc805f2b540178a99001a284c00a8919053214dc1ce8f59052a213433787bf0cce0ee4181871b015e1eba017c00d0946284a00cc00d1426004e31e8ec0801b00640068a990546004c0068a9900320f3c53986471baa37ac013c3710005004e1e786c9192e004c1314019801a2a6403e8ad50032005408d866d03762b4a00ccad5054629cc00c886d192e019411e8a491ef6319c680802a8033274456a8a7315a2009c30d400d803229cc1da800d15aa013435d89d10ba20f1c55986390daa009e421879f028d003601780270c8e2744184801914e60ed4151866d001a2b4c30785f50ba237546c88de11bb60e841d98da6805f191c4e88019004e19b40068ad31566183c31b8ad0804f274400c8a7300fa292435880c280330ad400c8ad3004e2b5400a886704b23462013c01915a62b5400a807d0cde443c13b848d159a3b4c35a8f59131e210c42688090f7e32b452483b9077e1bc42b4856503461a6c85a40198c9e19b415a807d104a2b5200bc30907422812009cec30c96325c43685cf082611bc1b3862a801b19b43108ad280171364241400996160302001c00b171600042218003190a01046cd80fd01021c843f7800705f500066cd80071b3200046ca800b005e2e2a000c003190a002c5c5804100020f9c21c8d9b097600245c48d9c801300041f3843912a23bd40048d2902ca000426b8d9f00162e2c6cd80fd1b4612ec0018c850082001c6cc809719a207a40068d8905c21d9449885e7174900366d1800109ae367c0048d29001a1bc46c9400d879632bc235400b800202340058d9d1b3600040038d99000632146ca804f07be116428283fb0f861f243e088032352193c00684791b4200ac2a5400d800e188a005c00902f634a2000c0091a5200040b280031b2e36740068b8b08aa3214020800700163662006c0091a520584000cd97001234a466880d1000214ac0bd8d9c8003034466880071b32365c0008f57001234a40bd800c8023136c6d2400d9b3611346ce40018006321408a80071b320f9426280010f9e1f4c3ee8e9709221cac0e0909b1b3e34346c9809b09120e0c8bb400b898a42fc6cd400980f2310c008800900d60e62004c0091b3604040038d99098e077c04b8d5500f2) (ReplayFast.packedGroup 6 0xc9c355807b0f0902960048a8a8147013c32c8842813f04dc31383348137155403540999dce04dc38540979422254c09b8608812b04dc31640938cc212ca048ce110bf237ea024c25f047a0cdc0988048811f0a1c022408d800207b2009c0090025022e00480588113107c3f0408780760cbc6c04081801202043688a8b0a7a10345f883c70c92120c2e98364810b08f419e4081810e020429e8084810f0204098853d00561e5432e823d0c59021647d840b0052165c473901d05aa19ac2538645041e424c5e44081803614f420a877480f713ec27c88570cb901e616a866b0c8a1b0a03accdd143901ce36486db04520eb2038c5d105e10126462804880df2314286406d88fe09aa035c3710c8e1b9a033c6ad0505019600489c880c30024536405f95060e84552405d8eb200fe15d8692804b11ac1c9827f1c02009201cd0d508c500c667a8a8680273b04009803100b218f4323801d150e1b144f1825106460e741a087a70f3e00e473889a080730e5c773901d001900c676086490c8e18f40098a87003a278c1288039007e2b1c18c8c33072e01647c2803102fa05bc0bc89a10dde017409b800d00be1754214852080bf179c257849280bb323458e8c8308c209e464385e718f1004e0098ec10c62017c02e86b700b201841ce8ed312d63f3c3898b6e80c3192402f803f063208047c2803102fa05e44a08fcf131201840b984d500c7151400640618c9226242f3845680bf3b0402c805d0c9218c435b8397203a003402d8137078629b202ecec100ba3b4c4ce405d8c922b0c31880591506089c02dc07d0c66003202cc017004e004c00b802706320164324869280b3290c52d805514be005c0138397203a00345ad86ef0b1a295c2758a51084e081c3fe4055804e005c3238ec0807f248472981cc8073080417e8002804f009c52d803904aa005a01cc03f14be01340158039004e296c70a86cd14be005c4698b5b0db2210c2e7886d192e1fcc5d583f90c0a090c3998e28807f009c52d8039193a190c01f8c968073009c5f88a5a804f009c01c8a5f0c6226bc31b83d7148500e631a89ae804f28d40138a5f1eb221047308039144e307c33780170cea013201cc02714be3d644208e61007200b44ab8001040d00e60138a5f1eb221343df8a3500720a544fb83b8804f191c0134039802e0e7429b402798b2009c52180170be628d45138647135e37ac01c802d053229442a0842e804f193400b8a351daa095c4d786a30d3e289c01c802d11360e4c3ad401780aa297c323805900b6296c02a8a5f13e21af42e890e304b6009c51a89af042a31247bd83091e3619bc00b8a05144e0e74365838f070e0e5412c8790804f0164871805514be174444d805b06da0ef45138a5b135e0944013405b80b2015452f86430fad016602c8a5b10da0fe402a8a5f0c86173c00f88d3192e3b1c29e86c913e200b43368dd718923bcc300835709ce01f466a800c80b33b4c02a8a5f0c8e00b44f888d30002211435e850d001a1abc10386f280ab3b4c02d8a5b0d6e27c402a877900ba00b43368059069901763bc8a5b0d6e17448898a430daa21043fd807f14ae29443ca8d2080b7015443640599da60004422405593e21b4402a802d005619b4206841500fa2d6c52a405587f21ad4368840d082a2d6c12c90fb1c51014e1a9812e809f00547ac40498b2e0f12023c63f1d8e21b411d846f07ce09145ca404580021e92021c5d11dc900f609b80e2807319c41968869183d00962b6868c803f377c2f54011864e170a004ced300120044736801f192e164c474804f007235f426980b7004a00042534039802239b40048038803f00447368009003e00e60008ce0803f39ac2c98009059a3d0c00f8692806f0fcc0be8238803319c435e8a048023004410b82130012001c87880ad0ce50046106801100023ed2008c2190d1e083400085b51bb2134c130400f8ba617ba004d0d50012003c3c9868e801f00440048593212a17447108ec4801300242e88e210b261bbc00782cb0066042401c81bf0bdd003e00485d11c42164c377800f00220e4418f40118b261bbc2e88155057a1a24332400f8b2612d42508fdd1cd900263478009001e164c25a84a10cc217442f78407083239b433190d51fba16d424481f91095003e2c986ef0ba200241628ed30bde12ac3398e6d00023f72004c6931da639b42c986ef0bce3ac473e82cd00ba3f7405b40078b7a16e42df4001973216340008ed31bae1bbc12c90eb000e15f4056867d0af2432c1bd86a10bce0224218804e800f16340008ed30dde001c86585e71f861a4a003c0190b1a00045cc915b04b23bcc04f8499086a003c31e8647000e1f7c2d982c70021001e0268921055a0dcc00e800904a2001a007c00f017a211a00ccb9900023b4c12c8ef3003200dc21a80ac806f2e640008ed30b1a006437790eb22b60964779867d0b4e16a421c9155003e312400787f7108e2ef4663401f8bce18f425c805d0b05006630385e72131004628f89ee801f08ac024400184b216347698c971732000400780ad009d003e64b857700c100260268a86800316348ad800f009a0cf47698c970cfa00dc1b9801d002201ec00086a50d3e174c00f8f791b1a000c00480430bc2279c4e686711be5000664b858d22b6013433e8037003a0dcc19e85eb21c2)) (q (ReplayFast.packedGroup 6 0x6ec560862515223db403b879b03460a0201fc00900b20024506800500321744012804f10861e7c2f5823d06620c8419b81311da60024024839300022a2c0524019803200240178a0c8033006401280610d76002431880650daa210c3cf88f300b10066012801900c2002402c803d8ba217ac11e80091516256200cc0610ba2438411e801905e218c46338829145d0066870823d00c23854178863118ce019400c8a44806708fc03240318b0e00f2017c0bb0072002a012c009158d008635d86b7175a06bc4b68a6f0a8a012a00cc3431ede186a001c019006201ac0178165079e191c4998a17004228541b886e10d3e2f146eb85e906a639bc6308025062e00cc11e8001008e10f46f5853d0012000c5888619012202dc4b0809d12d900be0188647142e008450a83710dc21a7c5e28dd70bd239bc6308001079e011c6f58025014e01ac0048181212200ba018c64718b200940108dd90c8e011c3fb8647004a008412d8ddb19d6438c0348dd71ef61f54112402f80e60cfc03040258c8e1a4a010d0f1004217440054021800a17a4017800b8016006600480010b55002e1c980050176002400585eb0bd20084018801908621a8c36486cd004a0f9c21c895101d61a4415d8652804b0dcc001804d0726380411e86290cde1a042b68025007e09d46e68dc9089e2b1a01fc9bf136a32244e140259c2200046dc40198016001400c83530726001400f85eb007e195a00cc0bb00320014005801f0bd611ac6d28353004a33ac348402581b60cbc01240198042001400585e90bd60024193804100322a541f583ed0f4641541a58ed30abe182c1b1401987620c9c47e8005003e17ac1c980bb0012215c0228ea5032e04b4092811f0d3a006418d919b05920b4a022c005007e17aa020c327000a002c02e85ea806300141c98e350062099c193875c8063001400f85e9072638d401891191f7e0e1c32b83e7049100c600285eb00a217a471a800911fa0c9c3668bbd04621d3468b812d0252031c3ab8cb5026900861e3800b800a1a9c0058759007e0cf42e985cf087a39c4353800b0eb20a448d583931c021a7c35280051c6a02ec00480cf00421a1c37f86fb023e0da402680410dc21b7c01f855502fe17c400683f90062187c02f84651585010600e8ac713c62b8c2178a86804300140108052806314f40048059006204dc2ff832300c202a431b81b4806326244a08995085e25aa005d0f11da6163405d803108d60e4c3538e01000a0104345800b067901060188005017611ac62c90f1001221f4002868b0d3e173c35280eb019e03a405d80d90012086c002846b18b2174c35383930d26029c1a482a902660e34032879b151600fc127400b89b203ac2e785d30d3e45142f28487001605fc02b40318b9e00143fb40119972353462d90c119ed00160188011000a179c02082bb0586024c3474041802200142f18665209e1a246354031800a179c37682cd097100460188041009e210c3cf8ed3000a179c11e86490c8e18f405d8009072600041938011008a020439a80c500da40742af406d8b5601b4103833702620c9c68e83491a5e2dd2036cbf31c7e38b46a680f907be476c22e8e40808300c400285e704861924323863d017600241c98001064e40743ae80111516157c02285ab1b721cd45f98dbd13c609cc6f283151eca12ca018c0bb007200c419080010726001431e89210c8e02ec1b980031da608f43248009009a0074413806d203a278c0208971160a027c53c406d945a09444da40318726001431e89210c8e02ec1b9800300123804231804d0061011618d8d4680331cd410d81808023000402280ad092e2e142d64005801202ec31e86470022097c0268393000a175413283730062000a008c00901763b4c1c980c3000a17bc35380c504be174c022869f0d4a18f42ea82650c8e42c400086490c62004475984b301421e34059868700da01f41ce83931a5e18bc29e818d07060b3c18180190db2210c3af87f310f202c404381b3192625e2043c0b1052a326c09b80c0803301f400e80190d7a021c51d8d311409021e0d987631dbe2aa2036c0050bde0e4c858825f0ba60114000863d0baa099476984b3016619243c68eb30d4e191c004838d06560afc0bb868f0ee602fa002c393018642c412f80011da61924323863d017600242f08407082a1064036832f018a021c09c872f02462d9408e875d0712001434e80bd03110016026837300620012043c00901763b4c1c980c321621064203832f018a01b400086490c8e021c5f380bd0305021e00480bb1da60e4c06190b10832101c19780c500da19243238ea50712021c14880c906e60f240c040c9817a34ba062c3930f0e202c267821b0fb20ec41c440c3863642a2060cae912fd006600e89810032269205fc3f300ca2a2c26a8d370d1d02f60b9855e8177128c00940b98012005a033c01500cd02de0048ade813b0c8c006809d133902c6004800c815f287c34d834e815300244dd40a79cea23bc2f8407b8b9e1b3419386ab00f6084447e80a7085101ee5f8878500f6173c36683270d56139c5f8804f10861fcc00a86d1175623f40538733001218f4436807d0abe0fe42d585071a32391a053c243044502962d586d10abe01f403b879b197207d418e407b97e21b440528bf10102435429e85cf0d9a) (q (ReplayFast.packedGroup 6 0x742ee8011000e105401080710036388c5f080191c6500067698001000e105401080091c2a00fc01a801d02c61af411e808b103e00a409887fb18ea14f4013802d1149001e00480591da600240078007001a00c400f400f9da60fe4058800900b2007c00080070026334c057823d0c822a2a005c009002d001e0048007002a19b40028016800f0024142855f151600140078041000e002c01287851045009600e8011805a009a003c5d1004a19a414f803d21aa1bbc1be80230832001a005c035046a38da003c0110056001c01d4005805e001429b800a804700f401284b0801f3bcc00740118022008c015401988ba0062016c427003100ae2bf8032804b12840194023894a00ca008c4fd0065001e27f80328003000401985850056004401180068023000401b4007800200b2002cc451ce2002c1428001004a23a41c9800701760a8c002800b06a6413c87190d5007219d483d8857067222440a988cf09562a2c2af80430021009614c800a800f07c400380bb11d239c40124007800e07c405d8e710436041c38d800a800f001c878401580120052009c013210d0076009801c8087004c6dc40378026090201ac013116100b600988968057004c44c402780262b8a00fc0131341005e0098a22802b004c578400f880e003a009ced3004e17441e38015000a002400980190c72009c0388f5910861fcc031807d20f60fe42e880170019005600a80b8802f1c04283803309ce020a00ac009004e00b4009823f002e013c421879f066e04c4198869b10120c9c2e890d5003e000401a8033003200548708597082a31d486f82150bba399435080371b6a3dec7be80ab01c2147a00ac01500b6004c11f807d00ce018c027802b132900b60048043004e174432783c700323d644218841101239843fd8045082a01fc01640458da2197c006871112a9007e01385d7192e18f4680801f04aa3dea013c045004e02ec7378016808b3b4c04680279da6011400480470016013402788430fe600d400080190066151464987a1026e009a023c009007e0032022c04d0146002401f807c805721047308843101200ac2cf8e510ca227ca021c015002d004e7698013009e210c3f9800900b22504021800d08022762021c0090026013c42087fb00423854000801913c200cc3cb89d8802701140098042808b3b4c00bc035002d010e02685d1078e005a020c43d1d1a41b2015c8410ff63984421880913e6167c01582ed1dd100b62ed803300ea3ba443382ed0e2a286c015c4ed0a2a3b740448e508047164401140298d62214a011c5510045008620585970aa6281c0fd813d0a3a050435086a50d5200ac87f81d30cd612c40108661052e1c3445f8531041d0086015866b03f605042a980290b2e102c28e813d0a46281c05a80210e1a1124016848a805700842058a070aa6165c03c40218aa6102c2cb851d0d5200a40fd85230265006e07285f6802f0064004801b1da6008400b85cf0082018c01586d91092207402d899f12822674196896a807b163401940178042002c00d8ed30032002401e85ef047a018c01586b5002d00f600c80090036018c010802b0d6a1b4c1fc80010079010600580b8807b210c3f980630079008601780430c7a01040b1801b1da608f400c800900c618c401080178da6210c3cf8017197e016c4b540418036006400480631da6010c318863d00421b4c1fc8001008100f601e80328087006c00c800900c61ad483d83f90012000436b80418066210c3f9803d8496003200dc01b00de18f462285d121c23bcc30a85e70d6a18c43688ed30032165c03f85dd0d9e00f463a82530a7a139c3698843101200dc7be8e04806f00242d58033209e123401b824d0896066430c81a3035615aa01ecdd71de6435421d851307e5006e6228ed3007a165c00d88c91c0900f6026806f0c7a466c3c540339da600240194023880a43c43c488710f26008a019c00300662a8c02c899915d600f4015803f001a016c04a8085003100f657580591332010402180190d6a00f436b854315b900f602c899915d601042e890e1047a010c00c8843108221343cf87fb0f7e32fc198804914fe1a6434d8a1d15ba00f42a183c11dba27743788b60808300342f68adc807f002c0478eb2807b01ec573403383da00cc01f800915d500ce04580bb001200f40158a7f0646319c1138097047e00ca01ec0bb006a00fc41480190012018c87b88430fe600f431880410646319c04b823f13b901064b4871114e100f6004801900c641ec01e83f912d20f44538403f80d6156c04d807d1956006402a899914fe003404c8adc806b192419e83c717e210341a985d1061608ba019c00913b9008e2ef803500461082016c4d920790096087821a8033000c0048a431da6009400c802b005a01f4019801b118a4344098808108521acc02082b680670064016807d004a00fc02788430f3e01647698a0d003604c40198336807f006401680250056018435d86d510861e7c769807d1486066c00d402d804a006401f86ad005a013c421882d158a19b4506402d804a00640158ed300c21aec1a686d510861e7c022866d005a23cc032404593da1dfc65f91630eee2822020c23d017900fe0058019804a006402788430f3e00fc0458065047e0cdc769800900022624012804f1086019442687bf1012) (ReplayFast.packedGroup 1 0xc0028001000e1054011803e8003001c00084150042165c005866d002a002470a8235006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36018 : (runProg 6 (evenMask 217) (s36018,get4 s36018 0) p36018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z754,Z5220,Z754,Z754⟩,⟨(R u102 Z1739 102),Z6886,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2635,(R (R Z7754 u28 28) u104 104),Z2635,Z2635⟩⟩,⟨⟨(R Z163 u12 12),Z4054,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z991 u28 28),Z5486,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1864,Z7093,Z1864,Z1864⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 Z343 7),(R Z4478 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z6717,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z7297 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3322⟩,⟨⟨(R u76 Z593 76),Z4989,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),(R Z6801 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2348,(R Z7560 u104 104),Z2348,Z2348⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5294 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z6912 u104 104),Z1768,Z1768⟩,⟨Z2658,Z7799,Z2658,Z2658⟩⟩,⟨⟨Z247,(R Z4130 u84 84),Z247,Z247⟩,⟨Z1072,(R (R Z5618 u48 48) u107 107),Z1072,Z1072⟩,⟨(R u102 Z1905 102),(R Z7147 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z421 65),(R Z4602 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z6738 u28 28),Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z7390 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359⟩,⟨⟨Z652,(R Z5040 u48 48),Z652,Z652⟩,⟨(R u63 Z1560 63),(R Z6824 u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2415 63),(R Z7595 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u50 50),(R Z5355 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1817 u107 107),Z6958,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u114 Z2695 114),(R Z7843 u104 104),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4226 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,(R Z5680 u48 48),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z7183 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z481 76),(R (R Z4914 u48 48) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),(R Z6754 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z7463 u104 104),Z2245,Z2245⟩,Z3417⟩,⟨⟨Z685,(R Z5117 u84 84),Z685,Z685⟩,⟨Z1633,(R Z6847 u28 28),Z1633,Z1633⟩,⟨(R Z2503 u128 128),(R Z7633 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5408 u90 90),Z958,Z958⟩,⟨Z1833,Z7054,Z1833,Z1833⟩,Z2761⟩,⟨⟨(R u71 Z327 71),(R Z4306 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5798 u48 48) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R Z7252 u28 28) u104 104),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u76 Z577 76),(R Z4947 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,Z6779,Z1389,Z1389⟩,⟨Z2295,Z7515,Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R (R Z5173 u48 48) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),Z6866,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u114 Z2589 114),(R Z7723 u104 104),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z5248,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u114 Z1746 114),Z6890,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2643,(R (R Z7761 u28 28) u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u76 Z182 76),Z4074,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1023,Z5501,Z1023,Z1023⟩,⟨(R Z1869 u104 104),Z7100,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z363 71),(R Z4488 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z6723,Z1193,Z1193⟩,⟨Z2159,Z7313,Z2159,Z2159⟩,Z3326⟩,⟨⟨(R u76 Z597 76),(R Z4995 u48 48),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6807,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2377 126),(R Z7578 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5322 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z6923,Z1779,Z1779⟩,⟨Z2662,(R Z7809 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z271 u38 38),(R Z4142 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1082,(R Z5636 u48 48),Z1082,Z1082⟩,⟨(R u102 Z1955 102),Z7155,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z6742,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z7413 u28 28),Z2196,Z2196⟩,Z3376⟩,⟨⟨Z663,(R (R Z5075 u84 84) u90 90),Z663,Z663⟩,⟨(R u93 Z1580 93),Z6832,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2431,Z7605,Z2431,Z2431⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5375 u48 48) u90 90),Z917,Z917⟩,⟨Z1821,Z6985,Z1821,Z1821⟩,⟨(R u120 (R u114 Z2704 114) 120),Z7850,(R u120 (R u114 Z2704 114) 120),(R u120 (R u114 Z2704 114) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4254 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5700,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z512,(R Z4921 u90 90),Z512,Z512⟩,⟨Z1373,(R Z6759 u104 104),Z1373,Z1373⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7474 u104 104),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3425⟩,⟨⟨Z695,(R (R Z5131 u48 48) u84 84),Z695,Z695⟩,⟨Z1638,Z6852,Z1638,Z1638⟩,⟨Z2507,(R Z7690 u28 28),Z2507,Z2507⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R Z968 u84 84),Z5444,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z7061,Z1837,Z1837⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z331 71),(R Z4342 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5819 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z7267 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z581 76),Z4958,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1393,Z6784,Z1393,Z1393⟩,⟨(R Z2319 u61 61),(R Z7524 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3470⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6870,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z7738 u28 28),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),Z5269,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u114 Z1752 114),Z6894,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2647,(R Z7766 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4094 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5591 u48 48),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1894 u38 38),Z7111,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨(R Z386 u104 104),Z4506,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1206 u56 56),Z6728,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R Z7327 u104 104),Z2164,Z2164⟩,Z3337⟩,⟨⟨Z621,Z5017,Z621,Z621⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6813 u104 104),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2386 126),Z7586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5342 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z6936 u28 28),Z1790,Z1790⟩,⟨Z2666,(R Z7823 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4162 u48 48) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1095,Z5664,Z1095,Z1095⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7163 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z440,(R Z4668 u48 48),Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),Z6746,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2208,Z7437,Z2208,Z2208⟩,Z3384⟩,⟨⟨(R Z676 u30 30),(R (R Z5083 u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1591 93),(R Z6839 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2451 u127 127),Z7614,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R (R Z5383 u48 48) u90 90) u107 107),Z926,Z926⟩,⟨Z1825,(R Z7011 u104 104),Z1825,Z1825⟩,Z2722⟩,⟨⟨(R u71 Z318 71),(R (R Z4286 u48 48) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5769 u48 48),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),(R Z7217 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨Z1377,Z6764,Z1377,Z1377⟩,⟨(R u76 Z2281 76),(R Z7491 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3441⟩,⟨⟨Z702,(R (R Z5150 u48 48) u84 84),Z702,Z702⟩,⟨Z1649,(R Z6858 u104 104),Z1649,Z1649⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7696 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z5465,Z974,Z974⟩,⟨Z1847,(R Z7072 u28 28),Z1847,Z1847⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z335 7),Z4423,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5848 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z7278 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z585 76),Z4964,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R Z6788 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2325,Z7532,Z2325,Z2325⟩,Z3488⟩,⟨⟨(R u71 Z739 71),(R (R Z5201 u48 48) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z6877 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7746 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z803 76),Z5275,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z6898,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨Z2652,(R Z7787 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5610 u48 48),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1899 102),(R Z7130 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z398 1),(R Z4564 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),Z6733,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2177,(R (R Z7357 u28 28) u104 104),Z2177,Z2177⟩,Z3352⟩,⟨⟨(R u93 Z635 93),(R Z5029 u48 48),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1542 126),Z6818,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),(R Z7591 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5348 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),Z6946,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2686,Z7828,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z302 7),(R Z4184 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u30 30),(R (R Z5673 u48 48) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z7167,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u12 12),Z4704,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z6750,Z1341,Z1341⟩,⟨Z2213,(R Z7452 u28 28),Z2213,Z2213⟩,Z3390⟩,⟨⟨Z680,(R Z5092 u84 84),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6843 u28 28) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z7624 u104 104),Z2484,Z2484⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z5393 u90 90),Z940,Z940⟩,⟨Z1829,(R Z7029 u104 104),Z1829,Z1829⟩,(R Z2744 u61 61)⟩,⟨⟨(R u71 Z322 71),(R Z4297 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5781,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z7233 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z545 u107 107),(R Z4937 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,Z6772,Z1385,Z1385⟩,⟨(R u76 Z2286 76),Z7499,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3447⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),Z6862,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2547 121),(R Z7713 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3947 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z5471,Z982,Z982⟩,⟨Z1854,Z7082,Z1854,Z1854⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z339 7),(R Z4442 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z6713,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7290,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u76 Z589 76),Z4983,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1478 93),Z6793,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2342 u125 125),Z7550,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z746 71),Z5210,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6881,Z1712,Z1712⟩,⟨Z2623,(R Z7750 u28 28),Z2623,Z2623⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z5237,Z758,Z758⟩,⟨(R u114 Z1741 114),Z6887,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2637,(R Z7758 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z164,(R Z4058 u90 90),Z164,Z164⟩,⟨(R Z992 u28 28),(R Z5489 u48 48),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1865 u104 104),Z7096,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u7 Z344 7),(R Z4480 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z6718,Z1182,Z1182⟩,⟨Z2136,Z7298,Z2136,Z2136⟩,Z3323⟩,⟨⟨(R u76 Z594 76),Z4992,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1487 93),Z6802,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2354 62),Z7561,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R Z5296 u48 48),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1770,Z6918,Z1770,Z1770⟩,⟨Z2659,Z7800,Z2659,Z2659⟩⟩,⟨⟨Z268,(R Z4131 u84 84),Z268,Z268⟩,⟨Z1076,(R Z5625 u48 48),Z1076,Z1076⟩,⟨Z1911,Z7152,Z1911,Z1911⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z422 65),(R Z4603 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z6739,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),(R Z7401 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3372⟩,⟨⟨Z653,Z5049,Z653,Z653⟩,⟨(R u63 Z1562 63),Z6828,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2418 63),(R Z7596 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R (R Z5356 u48 48) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1818,(R Z6961 u28 28),Z1818,Z1818⟩,⟨(R u120 Z2697 120),(R Z7844 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4235,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z5688 u48 48),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7193,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z491 u90 90),(R Z4916 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,Z6756,Z1369,Z1369⟩,⟨Z2250,(R Z7469 u104 104),Z2250,Z2250⟩,Z3420⟩,⟨⟨Z686,(R Z5125 u84 84),Z686,Z686⟩,⟨Z1634,Z6848,Z1634,Z1634⟩,⟨(R (R Z2504 u104 104) u128 128),Z7636,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5410 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z7055,Z1834,Z1834⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4308 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5800 u48 48) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7254 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u76 Z578 76),(R Z4948 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,Z6780,Z1390,Z1390⟩,⟨Z2310,(R Z7517 u104 104),Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u7 Z719 7),(R (R Z5176 u48 48) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),Z6867,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2590 114),(R Z7725 u104 104),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z5249 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u102 Z1749 102),(R Z6891 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2644,(R (R Z7762 u28 28) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u76 Z185 76),Z4082,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1044 u29 29),Z5504,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1870 u104 104),(R Z7102 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4494,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1194,Z6724,Z1194,Z1194⟩,⟨Z2160,(R Z7315 u104 104),Z2160,Z2160⟩,Z3327⟩,⟨⟨(R u76 Z598 76),Z4997,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6808 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2380 126),Z7581,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z5323 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6925,Z1787,Z1787⟩,⟨Z2663,(R Z7810 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z286 102),(R Z4144 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1088,Z5645,Z1088,Z1088⟩,⟨(R u102 Z1957 102),Z7156,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z430 65),(R Z4654 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z6743 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z7416,Z2198,Z2198⟩,Z3378⟩,⟨⟨Z665,(R (R Z5076 u84 84) u90 90),Z665,Z665⟩,⟨(R u93 Z1581 93),(R Z6834 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7607 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z919,(R Z5377 u90 90),Z919,Z919⟩,⟨Z1822,(R Z6987 u104 104),Z1822,Z1822⟩,(R u114 Z2706 114)⟩,⟨⟨(R u7 Z315 7),(R Z4266 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,(R (R Z5754 u48 48) u107 107),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z7205 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z514 u12 12),Z4922,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,Z6760,Z1374,Z1374⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7481 u104 104),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3427⟩,⟨⟨Z699,(R Z5133 u84 84),Z699,Z699⟩,⟨Z1640,Z6853,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z7691 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5445 u107 107),Z969,Z969⟩,⟨Z1838,(R Z7063 u104 104),Z1838,Z1838⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z332 71),Z4351,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5821 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z7273 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z582 76),(R Z4959 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),Z6785,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2320 u61 61),(R (R Z7526 u28 28) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3471⟩,⟨⟨(R u7 Z725 7),(R Z5195 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z6874 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z7739 u28 28),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z797 76),(R Z5270 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u114 Z1754 114),Z6895,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2648,(R Z7768 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4102,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5593,Z1053,Z1053⟩,⟨(R Z1895 u38 38),(R Z7113 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z387,Z4508,Z387,Z387⟩,⟨(R Z1207 u56 56),Z6729,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2166,Z7336,Z2166,Z2166⟩,Z3339⟩,⟨⟨(R Z623 u29 29),Z5019,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6814,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7588 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5343 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z6937,Z1791,Z1791⟩,⟨Z2674,(R Z7824 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u102 Z292 102),(R Z4170 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1097 u30 30),(R Z5665 u48 48),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7164 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3018⟩,⟨⟨Z446,Z4695,Z446,Z446⟩,⟨(R (R Z1311 u28 28) u30 30),Z6747,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2209,(R Z7439 u104 104),Z2209,Z2209⟩,Z3385⟩,⟨⟨(R Z677 u30 30),(R (R Z5084 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1604 u127 127),(R Z6840 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7616,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R (R Z5386 u90 90) u107 107),Z928,Z928⟩,⟨Z1826,(R Z7017 u104 104),Z1826,Z1826⟩,Z2735⟩,⟨⟨(R u71 Z319 71),(R (R Z4288 u48 48) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R Z5770 u48 48),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),Z7220,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u76 Z522 76),Z4929,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,Z6765,Z1379,Z1379⟩,⟨(R u76 Z2283 76),Z7494,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3443⟩,⟨⟨Z703,(R Z5152 u84 84),Z703,Z703⟩,⟨(R Z1654 u128 128),Z6859,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7698,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z5466 u48 48),Z976,Z976⟩,⟨Z1848,Z7073,Z1848,Z1848⟩,Z2838⟩,⟨⟨(R u7 Z336 7),Z4430,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z7283 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z586 76),Z4979,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6790,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,(R Z7534 u104 104),Z2332,Z2332⟩,Z3489⟩,⟨⟨(R u71 Z740 71),(R Z5203 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6878,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7747 u28 28),Z2613,Z2613⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R Z5278 u48 48) u107 107),Z808,Z808⟩,⟨(R u114 Z1758 114),Z6899,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2655,(R Z7788 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),Z5612,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1900 102),(R (R Z7132 u28 28) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z401 1),Z4570,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1224 120),Z6734,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,Z7370,Z2180,Z2180⟩,Z3353⟩,⟨⟨(R u93 Z641 93),Z5034,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1546 126),(R Z6819 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5350 u90 90),Z859,Z859⟩,⟨Z1814,(R Z6949 u28 28),Z1814,Z1814⟩,⟨(R (R Z2689 u50 50) u56 56),Z7830,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4190 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R Z5675 u107 107),Z1103,Z1103⟩,⟨Z1977,Z7173,Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),(R Z4906 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1353,Z6751,Z1353,Z1353⟩,⟨Z2214,Z7454,Z2214,Z2214⟩,Z3412⟩,⟨⟨Z682,(R (R Z5095 u48 48) u84 84),Z682,Z682⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6844 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z7625 u104 104),Z2487,Z2487⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5398 u48 48) u90 90),Z941,Z941⟩,⟨Z1830,Z7031,Z1830,Z1830⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z324 71),(R Z4298 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5784,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z7241,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3107⟩,⟨⟨(R u76 Z573 76),(R Z4939 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z6773,Z1386,Z1386⟩,⟨(R u76 Z2287 76),Z7500,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),(R (R Z5163 u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,⟨Z983,(R (R Z5474 u48 48) u107 107),Z983,Z983⟩,⟨Z1858,(R Z7085 u28 28),Z1858,Z1858⟩,(R u120 Z2852 120)⟩,⟨⟨(R u7 Z340 7),Z4451,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z6714,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7292,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨(R u76 Z590 76),(R Z4984 u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1479 93),Z6795,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2344 u125 125),Z7551,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z748 71),Z5212,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),Z6883,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2625,(R Z7751 u28 28),Z2625,Z2625⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,(R Z5240 u48 48),Z772,Z772⟩,⟨(R u102 Z1743 102),Z6888,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2640,(R (R Z7759 u28 28) u104 104),Z2640,Z2640⟩⟩,⟨⟨(R Z165 u12 12),Z4062,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z995 u28 28),(R Z5490 u48 48),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1866 u104 104),(R Z7097 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2863⟩,⟨⟨(R u71 Z361 71),Z4482,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,Z6720,Z1183,Z1183⟩,⟨Z2151,Z7300,Z2151,Z2151⟩,Z3324⟩,⟨⟨(R u76 Z595 76),(R Z4993 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1490 93),Z6804,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 Z2358 62),Z7566,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6919,Z1771,Z1771⟩,⟨Z2660,Z7801,Z2660,Z2660⟩⟩,⟨⟨(R Z269 u38 38),(R Z4132 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,(R Z5633 u48 48),Z1077,Z1077⟩,⟨Z1914,(R Z7153 u104 104),Z1914,Z1914⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z424 65),(R Z4614 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z6740,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2188 u122 122),Z7404,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3373⟩,⟨⟨Z654,Z5052,Z654,Z654⟩,⟨(R u63 Z1571 63),(R Z6829 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2423 u48 48),Z7602,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),(R Z5358 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1819,Z6964,Z1819,Z1819⟩,⟨(R u120 Z2698 120),(R Z7845 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4236,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1110,(R Z5689 u48 48),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z7195,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z493,(R Z4917 u84 84),Z493,Z493⟩,⟨Z1370,Z6757,Z1370,Z1370⟩,⟨Z2256,Z7470,Z2256,Z2256⟩,Z3422⟩,⟨⟨Z689,(R Z5128 u84 84),Z689,Z689⟩,⟨Z1635,Z6849,Z1635,Z1635⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7668 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5413 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z7058 u28 28),Z1835,Z1835⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z329 71),Z4322,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5809 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z7255 u28 28),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z579 76),(R Z4950 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,Z6782,Z1391,Z1391⟩,⟨(R Z2316 u61 61),Z7518,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3458⟩,⟨⟨(R u7 Z720 7),(R Z5185 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2596 114),Z7727,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z791 76),(R Z5251 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6892,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨Z2645,(R Z7763 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R Z190 u84 84),(R Z4086 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,Z5588,Z1046,Z1046⟩,⟨Z1871,Z7103,Z1871,Z1871⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4495,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R Z6726 u104 104),Z1203,Z1203⟩,⟨Z2161,(R Z7322 u28 28),Z2161,Z2161⟩,Z3328⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨(R (R u93 Z1498 93) u125 125),Z6810,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7583 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5325 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6932,Z1788,Z1788⟩,⟨Z2664,Z7812,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z288 102),(R Z4150 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1089,Z5648,Z1089,Z1089⟩,⟨(R u102 Z1959 102),Z7157,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z431 65),(R Z4655 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6744,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2204,(R Z7418 u104 104),Z2204,Z2204⟩,Z3380⟩,⟨⟨(R Z673 u30 30),(R (R Z5078 u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1582 93),Z6835,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2449 u107 107),Z7608,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z5378 u90 90),Z922,Z922⟩,⟨Z1823,(R Z6994 u28 28),Z1823,Z1823⟩,(R u120 Z2709 120)⟩,⟨⟨(R u7 Z316 7),(R Z4274 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5761 u48 48),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z7208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z515 u12 12),Z4924,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,Z6761,Z1375,Z1375⟩,⟨Z2279,Z7483,Z2279,Z2279⟩,Z3428⟩,⟨⟨Z700,(R Z5136 u84 84),Z700,Z700⟩,⟨Z1643,Z6854,Z1643,Z1643⟩,⟨(R u57 Z2522 57),(R (R Z7692 u28 28) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5447 u48 48),Z971,Z971⟩,⟨Z1842,Z7068,Z1842,Z1842⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z333 71),Z4364,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z7274,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z583 76),Z4961,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,Z6786,Z1427,Z1427⟩,⟨(R Z2321 u61 61),(R Z7529 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3472⟩,⟨⟨(R u71 Z733 71),(R Z5196 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6875 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7741 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z5272,Z799,Z799⟩,⟨(R u114 (R u102 Z1755 102) 114),(R Z6896 u104 104),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2649,(R Z7777 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),Z5594,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1897,Z7121,Z1897,Z1897⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),(R Z4554 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),Z6731,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z7346,Z2171,Z2171⟩,Z3341⟩,⟨⟨(R Z625 u29 29),(R (R Z5022 u48 48) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6816,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2390 126),(R Z7589 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5345 u48 48) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z6939,Z1797,Z1797⟩,⟨Z2675,(R Z7825 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u102 Z293 102),(R Z4172 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1100 u30 30),Z5667,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7165 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z458,Z4702,Z458,Z458⟩,⟨(R Z1312 u28 28),Z6748,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2210,(R Z7446 u28 28),Z2210,Z2210⟩,Z3386⟩,⟨⟨(R Z678 u30 30),(R (R Z5086 u84 84) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1606,(R Z6841 u28 28),Z1606,Z1606⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7618 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5388 u90 90) u107 107),Z935,Z935⟩,⟨Z1827,Z7018,Z1827,Z1827⟩,(R Z2740 u61 61)⟩,⟨⟨(R u71 Z320 71),(R Z4294 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R Z5772 u48 48),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R Z7222 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u76 Z525 76),(R Z4930 u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,(R Z6769 u28 28),Z1381,Z1381⟩,⟨(R u76 Z2284 76),(R Z7496 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3445⟩,⟨⟨Z704,(R Z5153 u84 84),Z704,Z704⟩,⟨(R Z1655 u128 128),Z6860,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7705,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z5468,Z977,Z977⟩,⟨Z1852,Z7075,Z1852,Z1852⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z337 7),Z4431,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5957,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z7285 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z587 76),Z4981,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1475 93),Z6791,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2334,(R Z7547 u104 104),Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u71 Z742 71),(R Z5204 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6879,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z7748 u28 28),Z2619,Z2619⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z5285 u48 48),Z811,Z811⟩,⟨Z1765,Z6900,Z1765,Z1765⟩,⟨Z2656,(R Z7789 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1064 93),Z5613,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1902 102),(R Z7134 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u65 Z415 65),Z4571,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),Z6735,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2183 u122 122),Z7377,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3355⟩,⟨⟨(R u93 Z644 93),(R Z5037 u48 48),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,Z6821,Z1553,Z1553⟩,⟨Z2401,(R Z7593 u28 28),Z2401,Z2401⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨Z864,(R Z5353 u90 90),Z864,Z864⟩,⟨(R Z1815 u107 107),Z6952,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u114 Z2693 114) 120),(R Z7835 u104 104),(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4206,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,(R Z5676 u107 107),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z7179,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 Z470 76),(R Z4908 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1355,Z6752,Z1355,Z1355⟩,⟨Z2242,(R Z7456 u104 104),Z2242,Z2242⟩,Z3413⟩,⟨⟨Z683,(R Z5097 u84 84),Z683,Z683⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6845 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2493,Z7627,Z2493,Z2493⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5399 u48 48) u90 90),Z942,Z942⟩,⟨Z1831,Z7046,Z1831,Z1831⟩,Z2757⟩,⟨⟨(R u71 Z325 71),(R Z4299 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5789 u48 48) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7243 u104 104),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3117⟩,⟨⟨(R u76 Z574 76),(R Z4942 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R Z6774 u104 104),Z1387,Z1387⟩,⟨(R u76 Z2288 76),Z7505,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R (R Z5165 u48 48) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z6864 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7716,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩⟩,⟨⟨⟨Z160,(R Z4050 u84 84),Z160,Z160⟩,⟨Z986,(R Z5477 u107 107),Z986,Z986⟩,⟨Z1859,Z7088,Z1859,Z1859⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z341 7),Z4464,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z6715,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z7293,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨(R u76 Z591 76),Z4986,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1481 93),(R Z6796 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2345 u125 125),(R Z7557 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3505⟩,⟨⟨(R u71 Z749 71),(R Z5213 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6884,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2632,(R Z7752 u28 28),Z2632,Z2632⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z5245,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z6889,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2642,(R (R Z7760 u28 28) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R Z166 u12 12),Z4070,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z996 u28 28),(R Z5492 u48 48),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1867 u104 104),Z7099,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z362 71),(R Z4486 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R Z6721 u28 28),Z1187,Z1187⟩,⟨Z2157,(R Z7310 u28 28),Z2157,Z2157⟩,Z3325⟩,⟨⟨(R u76 Z596 76),Z4994,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6805,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 Z2367 62),(R Z7568 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z825 1),(R (R Z5320 u48 48) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R Z6922 u28 28),Z1773,Z1773⟩,⟨Z2661,(R Z7808 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z270 u38 38),(R Z4140 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1079,(R Z5634 u48 48),Z1079,Z1079⟩,⟨Z1923,Z7154,Z1923,Z1923⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z427 65),(R Z4622 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6741,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2194,(R Z7406 u104 104),Z2194,Z2194⟩,Z3375⟩,⟨⟨Z657,(R Z5063 u84 84),Z657,Z657⟩,⟨(R Z1574 u29 29),Z6831,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,Z7603,Z2429,Z2429⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5359 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R Z6966 u104 104),Z1820,Z1820⟩,⟨(R u120 (R u114 Z2703 114) 120),Z7849,(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4246,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1113,(R Z5691 u48 48),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z7197 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z506,(R Z4919 u84 84),Z506,Z506⟩,⟨Z1372,Z6758,Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u48 48),Z7472,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3424⟩,⟨⟨Z692,(R (R Z5129 u84 84) u107 107),Z692,Z692⟩,⟨Z1637,(R Z6851 u104 104),Z1637,Z1637⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7680 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R Z967 u84 84),Z5433,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z7059,Z1836,Z1836⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z4334 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5818 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z7262,Z2083,Z2083⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u76 Z580 76),Z4953,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R Z6783 u28 28),Z1392,Z1392⟩,⟨(R Z2318 u61 61),Z7520,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3469⟩,⟨⟨(R u7 Z722 7),(R Z5188 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z6869 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),(R Z7734 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),(R Z5268 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1751 102),Z6893,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2646,(R Z7764 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z194,Z4090,Z194,Z194⟩,⟨(R Z1049 u29 29),(R Z5589 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1893 u38 38),Z7105,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4498,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),Z6727,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2162,Z7325,Z2162,Z2162⟩,Z3333⟩,⟨⟨(R Z620 u29 29),(R Z5014 u48 48),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6811,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2384 126),Z7584,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5340 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,Z6933,Z1789,Z1789⟩,⟨Z2665,Z7813,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4154 u84 84) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1092,(R Z5663 u107 107),Z1092,Z1092⟩,⟨(R u102 Z1968 102),(R Z7158 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z436,(R Z4666 u48 48),Z436,Z436⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6745,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2207,Z7427,Z2207,Z2207⟩,Z3382⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1590 93),Z6837,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7613 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R Z5380 u90 90),Z924,Z924⟩,⟨Z1824,(R (R Z6996 u28 28) u104 104),Z1824,Z1824⟩,Z2719⟩,⟨⟨(R u7 Z317 7),(R (R Z4278 u90 90) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),Z5766,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),(R Z7210 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R Z518 u12 12),Z4925,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,Z6762,Z1376,Z1376⟩,⟨Z2280,Z7490,Z2280,Z2280⟩,Z3430⟩,⟨⟨Z701,(R (R Z5148 u84 84) u107 107),Z701,Z701⟩,⟨Z1646,Z6856,Z1646,Z1646⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7695 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z5449,Z973,Z973⟩,⟨Z1846,Z7069,Z1846,Z1846⟩,Z2825⟩,⟨⟨Z334,Z4422,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5845 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z7275,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z584 76),Z4962,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),Z6787,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2323,(R Z7530 u28 28),Z2323,Z2323⟩,Z3475⟩,⟨⟨(R u71 Z736 71),(R Z5198 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6876 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z7743 u28 28) u104 104),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),Z5273,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1756 102),Z6897,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2651,Z7779,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5608 u107 107),Z1056,Z1056⟩,⟨(R u102 Z1898 102),(R Z7123 u104 104),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),(R Z4562 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),Z6732,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,(R Z7355 u28 28),Z2173,Z2173⟩,Z3351⟩,⟨⟨(R u93 Z631 93),(R Z5027 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),Z6817,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7590 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5347 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R Z6941 u104 104),Z1803,Z1803⟩,⟨Z2676,Z7827,Z2676,Z2676⟩⟩,⟨⟨Z294,(R Z4176 u84 84),Z294,Z294⟩,⟨(R Z1101 u30 30),Z5668,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7166 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z459,Z4703,Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),Z6749,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2212,(R (R Z7448 u28 28) u104 104),Z2212,Z2212⟩,Z3388⟩,⟨⟨Z679,(R Z5090 u84 84),Z679,Z679⟩,⟨Z1614,(R Z6842 u28 28),Z1614,Z1614⟩,⟨Z2481,(R Z7623 u104 104),Z2481,Z2481⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R (R Z5390 u48 48) u90 90),Z938,Z938⟩,⟨Z1828,(R Z7028 u104 104),Z1828,Z1828⟩,(R Z2743 u61 61)⟩,⟨⟨(R u71 Z321 71),(R Z4295 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),Z5779,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2021 71),Z7224,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z531,Z4935,Z531,Z531⟩,⟨Z1384,Z6771,Z1384,Z1384⟩,⟨Z2285,Z7497,Z2285,Z2285⟩,Z3446⟩,⟨⟨Z705,(R Z5155 u84 84),Z705,Z705⟩,⟨(R Z1656 u128 128),Z6861,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2544 121),(R Z7707 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z5469,Z980,Z980⟩,⟨Z1853,(R Z7077 u104 104),Z1853,Z1853⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z6409 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z7287,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z588 76),(R Z4982 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1476 93),Z6792,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2336,Z7548,Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u71 Z745 71),(R Z5206 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6880,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z7749 u28 28) u104 104),Z2620,Z2620⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z5293 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6910,Z1767,Z1767⟩,⟨Z2657,(R Z7798 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),Z5615,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1903 102),Z7145,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4594 u48 48) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z6737,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u122 122),(R Z7378 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3357⟩,⟨⟨Z647,(R Z5038 u48 48),Z647,Z647⟩,⟨Z1558,Z6822,Z1558,Z1558⟩,⟨(R u63 Z2413 63),(R Z7594 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R (R Z5354 u90 90) u107 107),Z875,Z875⟩,⟨(R Z1816 u107 107),(R Z6954 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u114 Z2694 114),Z7837,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4214,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5678 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7181,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z479 76),(R Z4909 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,Z6753,Z1358,Z1358⟩,⟨Z2244,Z7461,Z2244,Z2244⟩,Z3415⟩,⟨⟨Z684,(R Z5100 u84 84),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6846 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7632,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5401 u48 48) u90 90),Z943,Z943⟩,⟨Z1832,(R Z7048 u104 104),Z1832,Z1832⟩,Z2758⟩,⟨⟨(R u71 Z326 71),(R Z4300 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5797 u48 48) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7250 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u76 Z576 76),(R (R Z4945 u48 48) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1388,Z6775,Z1388,Z1388⟩,⟨(R Z2289 u107 107),(R Z7512 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3452⟩,⟨⟨(R u7 Z714 7),(R Z5170 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6865,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z7718 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4052 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z989,(R Z5481 u48 48),Z989,Z989⟩,⟨Z1860,(R Z7090 u104 104),Z1860,Z1860⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z6716,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z7294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨(R u76 Z592 76),Z4987,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1484 93),Z6799,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2346 u125 125),(R Z7559 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3506⟩,⟨⟨(R u71 Z751 71),(R Z5215 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6885,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2634,(R Z7753 u28 28),Z2634,Z2634⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36018 ok36018)
