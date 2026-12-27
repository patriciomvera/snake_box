import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s10060 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 14832803997) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 981886983952621714) (lf 1108019663920054450) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550824099) (lf 3490139) (lf 12550824099) (lf 12550824099)) (node (lf 14698504387) (lf 8412724220483030745172) (lf 14698504387) (lf 14698504387))) (node (node (lf 1155085) (lf 15504023779) (lf 1155085) (lf 1155085)) (node (lf 14966841503) (lf 2105589) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844221098) (lf 3449251) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698569923)) (node (node (lf 1812111379) (lf 9076870068535266394310) (lf 1812111379) (lf 1812111379)) (node (lf 125905692565637) (lf 3449251) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691405487) (lf 119857237147676) (lf 106115691405487) (lf 106115691405487)) (lf 8120967257)) (node (node (lf 14564139157) (lf 15906676909) (lf 14564139157) (lf 14564139157)) (node (lf 8707709976289488437388) (lf 3408183) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161633475) (lf 1736788) (lf 14161633475) (lf 14161633475)) (lf 990912328639266970))) (node (node (node (lf 1597603) (lf 778331) (lf 1597603) (lf 1597603)) (node (lf 86322065875085) (lf 16712130791) (lf 86322065875085) (lf 86322065875085)) (node (lf 2523156) (lf 3457381) (lf 2523156) (lf 2523156)) (node (lf 14027448523) (lf 9150593986731289870426) (lf 14027448523) (lf 14027448523))) (node (node (lf 94567664820356) (lf 1859779) (lf 94567664820356) (lf 94567664820356)) (node (lf 53330676293649) (lf 2007261) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559227) (lf 3391869) (lf 12953559227) (lf 12953559227)) (lf 12544200349672429731908)) (node (node (lf 14161207443) (lf 15638257893) (lf 14161207443) (lf 14161207443)) (node (lf 1400875) (lf 3293455) (lf 1400875) (lf 1400875)) (node (lf 105565935485086) (lf 8412553052910864777244) (lf 105565935485086) (lf 105565935485086)) (lf 16711885013)) (node (node (lf 118759605043336) (lf 16040911023) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819243183) (lf 3391803) (lf 12819243183) (lf 12819243183)) (node (lf 14295802051) (lf 1867876) (lf 14295802051) (lf 14295802051)) (lf 6241869853))) (node (node (node (lf 9463472261) (lf 122610177917086) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873428) (lf 25233924200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 20804255766) (lf 3482023) (lf 20804255766) (lf 20804255766)) (node (lf 16040714443) (lf 855785093397463048) (lf 16040714443) (lf 16040714443))) (node (node (lf 1695889) (lf 13134568226422340206660) (lf 1695889) (lf 1695889)) (node (lf 11476967587) (lf 25636487262) (lf 11476967587) (lf 11476967587)) (node (lf 12953559197) (lf 3539325) (lf 12953559197) (lf 12953559197)) (lf 9003002018649834406036)) (node (node (lf 5704491029) (lf 130857723248810) (lf 5704491029) (lf 5704491029)) (node (lf 11745452195) (lf 3195179) (lf 11745452195) (lf 11745452195)) (node (lf 175926222913568) (lf 123156845821996) (lf 175926222913568) (lf 175926222913568)) (lf 16711950553)) (node (node (lf 102815008792731) (lf 2007267) (lf 102815008792731) (lf 102815008792731)) (node (lf 16040452263) (lf 3522881) (lf 16040452263) (lf 16040452263)) (node (lf 125908377182341) (lf 119858310889516) (lf 125908377182341) (lf 125908377182341)) (lf 761941))) (node (node (node (lf 11074183301) (lf 1153045214564909264) (lf 11074183301) (lf 11074183301)) (node (lf 10671579287) (lf 9187586568371679461560) (lf 10671579287) (lf 10671579287)) (node (lf 172627486793770) (lf 3539315) (lf 172627486793770) (lf 172627486793770)) (node (lf 745555) (lf 855785095410728998) (lf 745555) (lf 745555))) (node (node (lf 9731940489) (lf 1892455) (lf 9731940489) (lf 9731940489)) (node (lf 1351717) (lf 17249018049) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 3441023) (lf 4362592315) (lf 4362592315)) (lf 6376071191)) (node (node (lf 1237015) (lf 7315693613) (lf 1237015) (lf 1237015)) (node (lf 97318390292621) (lf 3424565) (lf 97318390292621) (lf 97318390292621)) (node (lf 1153027620096901296) (lf 1523770) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 12765561280206010400794)) (node (node (lf 120409073885339) (lf 2023603) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751783085) (lf 3490133) (lf 106114751783085) (lf 106114751783085)) (node (lf 15637979273) (lf 136352327729216) (lf 15637979273) (lf 15637979273)) (lf 14832853205)))) (node (node (node (node (lf 1204357) (lf 1826911) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 2040053) (lf 1286173) (lf 1286173)) (node (lf 12550824083) (lf 3318163) (lf 12550824083) (lf 12550824083)) (node (lf 119860593516738) (lf 123159530176596) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 95118293082253) (lf 1876195) (lf 95118293082253) (lf 95118293082253)) (node (lf 35736342749213) (lf 2105581) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844221082) (lf 3539321) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569875)) (node (node (lf 10134659219) (lf 9076843046387410583718) (lf 10134659219) (lf 10134659219)) (node (lf 125355399856260) (lf 3547567) (lf 125355399856260) (lf 125355399856260)) (node (lf 106115691405471) (lf 123155772080156) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769429)) (node (node (lf 118757323341960) (lf 1957999) (lf 118757323341960) (lf 118757323341960)) (node (lf 3288719403) (lf 3424567) (lf 3288719403) (lf 3288719403)) (node (lf 15235375299) (lf 1785946) (lf 15235375299) (lf 15235375299)) (lf 6510321755))) (node (node (node (lf 106663500726404) (lf 123710025195727) (lf 106663500726404) (lf 106663500726404)) (node (lf 121506572230797) (lf 16645021926) (lf 121506572230797) (lf 121506572230797)) (node (lf 20669825044) (lf 3506533) (lf 20669825044) (lf 20669825044)) (node (lf 14966989007) (lf 125358956118106) (lf 14966989007) (lf 14966989007))) (node (node (lf 1216014783430770704) (lf 1859747) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 2617548835) (lf 1941725) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 3416479) (lf 12685107373) (lf 12685107373)) (lf 12544200349672429731860)) (node (node (lf 12013756563) (lf 16712016103) (lf 12013756563) (lf 12013756563)) (node (lf 1342097980676988962) (lf 3277083) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 105015844126878) (lf 8412670146501176623132) (lf 105015844126878) (lf 105015844126878)) (lf 1777877)) (node (node (lf 1269787) (lf 131407076245678) (lf 1269787) (lf 1269787)) (node (lf 16040468655) (lf 3506491) (lf 16040468655) (lf 16040468655)) (node (lf 125908377182403) (lf 1884262) (lf 125908377182403) (lf 125908377182403)) (lf 6510321749))) (node (node (node (lf 10000375941) (lf 12986944728738600517712) (lf 10000375941) (lf 10000375941)) (node (lf 990895282651873420) (lf 25233924184) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711688377) (lf 3359091) (lf 16711688377) (lf 16711688377)) (node (lf 16040845519) (lf 972878683709308936) (lf 16040845519) (lf 16040845519))) (node (node (lf 1433759) (lf 9003074085041039229124) (lf 1433759) (lf 1433759)) (node (lf 15235063971) (lf 25636487230) (lf 15235063971) (lf 15235063971)) (node (lf 12684992669) (lf 3359103) (lf 12684992669) (lf 12684992669)) (lf 9002984002601856041108)) (node (node (lf 117108525670547) (lf 129757540335786) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550758563) (lf 3211569) (lf 12550758563) (lf 12550758563)) (node (lf 141300197744817) (lf 1409068) (lf 141300197744817) (lf 141300197744817)) (lf 2040025)) (node (node (lf 120407194837147) (lf 2007251) (lf 120407194837147) (lf 120407194837147)) (node (lf 16040583343) (lf 3547567) (lf 16040583343) (lf 16040583343)) (node (lf 15638077637) (lf 125355869110316) (lf 15638077637) (lf 15638077637)) (lf 6241820701))) (node (node (node (lf 13221666949) (lf 1153045214430691536) (lf 13221666949) (lf 13221666949)) (node (lf 12819095707) (lf 9445854496202495295672) (lf 12819095707) (lf 12819095707)) (node (lf 172627486793754) (lf 3375481) (lf 172627486793754) (lf 172627486793754)) (node (lf 14698586323) (lf 972878685722574886) (lf 14698586323) (lf 14698586323))) (node (node (lf 11879456909) (lf 61029942616103) (lf 11879456909) (lf 11879456909)) (node (lf 6778363941) (lf 17248821441) (lf 6778363941) (lf 6778363941)) (node (lf 4362592287) (lf 3506559) (lf 4362592287) (lf 4362592287)) (lf 1777753)) (node (node (lf 253975) (lf 892973) (lf 253975) (lf 253975)) (node (lf 8707709976289488486564) (lf 3506485) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6644392003) (lf 1572928) (lf 6644392003) (lf 6644392003)) (lf 122610245066907)) (node (node (lf 120409073901723) (lf 1859795) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751766673) (lf 3359067) (lf 106114751766673) (lf 106114751766673)) (node (lf 15638077577) (lf 8265123246295321624660) (lf 15638077577) (lf 15638077577)) (lf 14832853149)))) (node (node (node (node (lf 1597573) (lf 6510338139) (lf 1597573) (lf 1597573)) (node (lf 18143888236565) (lf 2007269) (lf 18143888236565) (lf 18143888236565)) (node (lf 102266595197074) (lf 3440993) (lf 102266595197074) (lf 102266595197074)) (node (lf 7315529797) (lf 125358553464916) (lf 7315529797) (lf 7315529797))) (node (node (lf 95118293049477) (lf 1892579) (lf 95118293049477) (lf 95118293049477)) (node (lf 35736342732817) (lf 2105565) (lf 35736342732817) (lf 35736342732817)) (node (lf 855787295844155546) (lf 3219847) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369429)) (node (node (lf 12013707411) (lf 1908841) (lf 12013707411) (lf 12013707411)) (node (lf 11678310562) (lf 3383707) (lf 11678310562) (lf 11678310562)) (node (lf 105565935583406) (lf 125354795368476) (lf 105565935583406) (lf 105565935583406)) (lf 15101272277)) (node (node (lf 118759605059732) (lf 1648378493358686254) (lf 118759605059732) (lf 118759605059732)) (node (lf 7449485359) (lf 3522871) (lf 7449485359) (lf 7449485359)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (lf 6241869909))) (node (node (node (lf 2483101701) (lf 123710025195679) (lf 2483101701) (lf 2483101701)) (node (lf 846763051944411276) (lf 2039929) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 20669825044) (lf 3285391) (lf 20669825044) (lf 20669825044)) (node (lf 13893198023) (lf 136354072559706) (lf 13893198023) (lf 13893198023))) (node (node (lf 1302673) (lf 1876069) (lf 1302673) (lf 1302673)) (node (lf 6644080675) (lf 1810621) (lf 6644080675) (lf 6644080675)) (node (lf 12685107357) (lf 3441021) (lf 12685107357) (lf 12685107357)) (lf 119311307415701)) (node (node (lf 14161240211) (lf 16712016101) (lf 14161240211) (lf 14161240211)) (node (lf 11611234467) (lf 3490077) (lf 11611234467) (lf 11611234467)) (node (lf 175926223028272) (lf 8412724189696705167388) (lf 175926223028272) (lf 175926223028272)) (lf 16711885013)) (node (node (lf 50031738724379) (lf 24831082578) (lf 50031738724379) (lf 50031738724379)) (node (lf 11745452199) (lf 3408193) (lf 11745452199) (lf 11745452199)) (node (lf 15369674949) (lf 2031736) (lf 15369674949) (lf 15369674949)) (lf 794717))) (node (node (node (lf 11074117765) (lf 1013431976714764496) (lf 11074117765) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 9445854497302812360920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16644571321) (lf 3391859) (lf 16644571321) (lf 16644571321)) (node (lf 696403) (lf 855785095276511268) (lf 696403) (lf 696403))) (node (node (lf 113261375897744) (lf 9003074085041039229092) (lf 113261375897744) (lf 113261375897744)) (node (lf 11476983971) (lf 25636356158) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 3383707) (lf 1564735) (lf 1564735)) (lf 9003002017000365523092)) (node (node (lf 14295474325) (lf 1941613) (lf 14295474325) (lf 14295474325)) (node (lf 1417261) (lf 3375413) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151800) (lf 105565599039546) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 12765570287955625001034)) (node (node (lf 102814874558611) (lf 2023651) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450033) (lf 3391829) (lf 1450033) (lf 1450033)) (node (lf 14027366537) (lf 125356808634426) (lf 14027366537) (lf 14027366537)) (lf 761885))) (node (node (node (lf 13221798021) (lf 1859683) (lf 13221798021) (lf 13221798021)) (node (lf 14966579355) (lf 893021) (lf 14966579355) (lf 14966579355)) (node (lf 172627285327898) (lf 3408249) (lf 172627285327898) (lf 172627285327898)) (node (lf 14295916739) (lf 936853188446388286) (lf 14295916739) (lf 14295916739))) (node (node (lf 14026940557) (lf 135805726957799) (lf 14026940557) (lf 14026940557)) (node (lf 10773348923200854310916) (lf 141303889002688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 3539327) (lf 532543) (lf 532543)) (lf 6510288981)) (node (node (lf 10604437650) (lf 1941733) (lf 10604437650) (lf 10604437650)) (node (lf 8707709976289488486540) (lf 3522869) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13624713411) (lf 123159530176596) (lf 13624713411) (lf 13624713411)) (lf 999920078253867210)) (node (node (lf 120409073868947) (lf 1859763) (lf 120409073868947) (lf 120409073868947)) (node (lf 97318457409680) (lf 3391835) (lf 97318457409680) (lf 97318457409680)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (lf 15101305045)))) (node (node (node (node (lf 1597587) (lf 794719) (lf 1597587) (lf 1597587)) (node (lf 10478164982626875768844) (lf 2007253) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2523172) (lf 3514795) (lf 2523172) (lf 2523172)) (node (lf 7449862223) (lf 123159932829786) (lf 7449862223) (lf 7449862223))) (node (node (lf 85771571798148) (lf 15504007331) (lf 85771571798148) (lf 85771571798148)) (node (lf 53330676293661) (lf 2105533) (lf 53330676293661) (lf 53330676293661)) (node (lf 846779546229620890) (lf 3375485) (lf 846779546229620890) (lf 846779546229620890)) (lf 51133264076821)) (node (node (lf 10403111059) (lf 66527500755045) (lf 10403111059) (lf 10403111059)) (node (lf 15436464295) (lf 3293449) (lf 15436464295) (lf 15436464295)) (node (lf 105565935583390) (lf 1277980) (lf 105565935583390) (lf 105565935583390)) (lf 15101272277)) (node (node (lf 118759605059720) (lf 16040911055) (lf 118759605059720) (lf 118759605059720)) (node (lf 11879702695) (lf 3359035) (lf 11879702695) (lf 11879702695)) (node (lf 6778691653) (lf 1835104) (lf 6778691653) (lf 6778691653)) (lf 761947))) (node (node (node (lf 2483200005) (lf 123160269275294) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 206716307046488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 20804255782) (lf 3309935) (lf 20804255782) (lf 20804255782)) (node (lf 14966972619) (lf 125359358771296) (lf 14966972619) (lf 14966972619))) (node (node (lf 1433745) (lf 59930162520101) (lf 1433745) (lf 1433745)) (node (lf 2886000675) (lf 1153055660864929980) (lf 2886000675) (lf 2886000675)) (node (lf 12953559213) (lf 3473789) (lf 12953559213) (lf 12953559213)) (lf 9003002018649834406084)) (node (node (lf 1220629) (lf 130857723248842) (lf 1220629) (lf 1220629)) (node (lf 12550774955) (lf 3309861) (lf 12550774955) (lf 12550774955)) (node (lf 175926223028256) (lf 125354795368476) (lf 175926223028256) (lf 175926223028256)) (lf 1843417)) (node (node (lf 10404224882845128286226) (lf 2023669) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819226795) (lf 3440961) (lf 12819226795) (lf 12819226795)) (node (lf 14295801989) (lf 116559775957036) (lf 14295801989) (lf 14295801989)) (lf 6510321693))) (node (node (node (lf 13221601413) (lf 1153045214564942040) (lf 13221601413) (lf 13221601413)) (node (lf 990895282651824268) (lf 9445854497302812229816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1531963) (lf 3424627) (lf 1531963) (lf 1531963)) (node (lf 6107603027) (lf 972878685588357156) (lf 6107603027) (lf 6107603027))) (node (node (lf 5435957257) (lf 9003074083391570215076) (lf 5435957257) (lf 5435957257)) (node (lf 8338730055520019054755) (lf 17249018081) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592315) (lf 3408255) (lf 4362592315) (lf 4362592315)) (lf 9003002018649834291348)) (node (node (lf 117108525670533) (lf 893029) (lf 117108525670533) (lf 117108525670533)) (node (lf 59926672416805) (lf 3391797) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151792) (lf 116560715481146) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 12765570287955625000986)) (node (node (lf 120407060603027) (lf 2023635) (lf 120407060603027) (lf 120407060603027)) (node (lf 1369121227842879504) (lf 3424597) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15638143173) (lf 125357211287616) (lf 15638143173) (lf 15638143173)) (lf 15101305051))) (node (node (node (lf 145136608681988) (lf 6913040483) (lf 145136608681988) (lf 145136608681988)) (node (lf 14966579351) (lf 25502253148) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 3424633) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916691) (lf 972891881070067792) (lf 14295916691) (lf 14295916691))) (node (node (lf 14027202705) (lf 131407277777063) (lf 14027202705) (lf 14027202705)) (node (lf 125905692565667) (lf 3260675) (lf 125905692565667) (lf 125905692565667)) (node (lf 516155) (lf 116558702215196) (lf 516155) (lf 516155)) (lf 8120901717)) (node (node (lf 12416360585) (lf 1941677) (lf 12416360585) (lf 12416360585)) (node (lf 8707709974640019669132) (lf 3359031) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729795) (lf 125358553464916) (lf 13624729795) (lf 13624729795)) (lf 999920078253867162)) (node (node (lf 981871590655615122) (lf 1728691) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105564995960976) (lf 3440987) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698537163) (lf 9150566961834990714964) (lf 14698537163) (lf 14698537163)) (lf 15101304989)))))
set_option maxRecDepth 524288 in
private def p10060 : Prog := (q (q (ReplayFast.packedGroup 6 0x22c1eb8389071a06640ec83010676101a037c081019e088c12f825304a206440a981b304fe04cc0be8285030605741198141024a01c401a80f901ba022c04481b5019e04cc12f815302820494122828f063a0bf4035841504c601bc0a1819903b1050e1c38207064d05060a081428327054c099807903f601a40c9812481030204142819f082b097c0ff83b4836704cc1db812100e2050401a41538266008c07d80dc810306ec111825f019e0944129819102660a1410082af082a04cc1db812100f2054c06e8183011202040d94047808e018a20bc07903c1105613f83c286fb079c1be40998412066404c82b086ff0adc0e883d28673079c0f8837e866b08040d84331866a0cc419c42ff83820bfa209c1bf010d0eee0cc820901320ad2177c201042209dc177437b864a0eec08342ef80aa07340d841eb83d60e12165c2ef02110a560e981130529025600b80948293103409381490245042e0858336843b01ac0484041843a08d2000c041000101be0f8837a800301bc16580008427084c149437b83da079c1bd4411808e01920c7c18f041d103e091840d8202040c005440b840201540e581b68813015404b440784120ac214bc1d3052d101612c840486a302ec1a8438983ce07b41c4440581760b62201c27d02410fd614980b907e910060e581b087ff07b41ff434383ea0d0a1ffc1f506990ff610382b0861307041c0408786120a4a010c021010d0436086829e862304f418843fb83860fa21fcc3b70242026c03f43f784120c321ebc12f07ad0ef609b83bc85070a0c15b82ae861704f415942f985f20c2a0b1c16302ba08ca1f8c3f106710216042814e87eb042c18e415182120bbc0a843f3800a030a070c0fb01c10f5e14183d687d30fa414943bd877a0a4a1f8c2c905210fbe0e0833287d7097c1f5421182260842192c13d05690c3e050830e807b00f4192404d813a0132034c1df04fe049a02ec22304ba08d2021c04300d100fe01f8214809b013402e43ed8336077a193c32705610fae06780da8463095c11841e583ca065c0d4410d85ba043218fc31f05210b46168810887d30c7416b81088443088411a43e7832a06a21f2c13d056a053419ec2f10679099603c8090809707ec157404580960114048424183820d320d9c005001206740d941db84ce0894120408182ba060a02ec1db01010126024805c805700ac13243b585760ed20d5c1eb03550f8e09e814e87c3071c1e8410b85ae042a108c2b9039a0842181c1f1066500ae181802a874f04fc1d342d985b2041a184c31d05ae041a15fc2bf061208c2160c2c106710f7e088829305860c8a183c30706710f7615681588773005c0144325863204cc013431f864a0c6a04cc31f03ad011e04c804700b90bbe1dc82ee8643073c10b42f785ee056214cc1d105310bde190821a835706540de833503560bdc19c43db83a20f660ff821687af0ae415743d5835e09ec119414981de05221e9c11304210f460fc819b03610f3e0cd81b4879b05b40db43cb827a04421e4c0cf076d0f1e0fd807903bd0eb60b683ac878b04ac157432f83ca0cba1dec3bd029d0f0e02a81b08783033c12843b180c202421d2c3a5051d0cce1d2829285ff0efc17f833185920a4a197c19703b1047e077811f06650cb6112824e843307fc04b421584320a9410a40e384ba038a047c22b011d0cae10082ae8653088c1194143828600d2190c0e901420f020c9c0a10325010e021805c832703cc0c940e38446094a065c0f304d502be05780e301950c6601e8028862f097c06e4311853e0bc40a7430f81e6052207bc2df05a9032e07b80ca860f0c8418b42f386560c62178c2f305e10b7617982dc86030c1c18042f9860e0be2166c30705990c26188830886070c0c18742cf86060b3a14fc331053d0c66194829e857f0cbc14f429b865a0a7a136c31904d9000615f800085330a0c14d429785060a6214ac283076108d61428234846f0a0c14a41b1850e06c2119c285046508a61428236836f0a1c0db41b3850e06ca0d7c287035d06d614381b484230a0c14b408f8452002a046c08f055a0232018c09d078100b6016803104210f0601f818b006903fe07580fe862b0cac18a826c877f078c0cc820503ad0ba619582e8877b0b2417740e781ce03121d4c291074b0a7c18e832b06510c7e19b82fd86560bf2164c321063d00ae164802a85eb0cac17a4335840e0ad2199c09b02950c9619a833305690b9e19a82e685a7041c168c3bd052103de16882d301ed0c4e136829f07520c4a186c2c505690b4e19282d285970c341654327874a0a3a172c2b3058b0ccc1628147864e0a7a0a2c14700660512161c2c305c90b8e17182e6877b0c7416bc32b05ad0b7e19a82de87770ccc19a82d48767042416cc29f07660b6218bc31704d90bde19082f685d70c0418382ea85f70cd417d42e3866a0c6a160c2c105c604421dcc32105b10c1609882ae8427084c18f832106090eb61428233055606ba0afc15f07590a6e15b829a876f04ac09343b5825e0aba1d9c3210659064e0c9803487630ae414d429985120a621d7c0eb04d50eb60c68182875705740c4c18903050bb614f814d06520cac17641d583aa0a7c17d83a9866a0c9a1d3c29105660e9618d83a3866a0cca0cfc1c1037e0e0a0cec19d033e002a1d0c1370231) (ReplayFast.packedGroup 6 0x44023405b8276016c088403d854e04b401e426d83fe0154136404d80ea01340a4423f83da0ea20dcc2bb047d04ae09581b8855f0934157408b81160942013c25f004d007612f801c85670714159840a8353015410081a88567015415d823f02ea012210dc2bb043509fe0fa834484d707041b341bf837e0e12134c1f104d107ae0df8308836b07ac0da426983ea0d2a0eec1f103b9006602982b2802b005400c809684cf07b416283fc841f07fc15d8304841709841da41f983e207b41c141dd83ea0cfa0b4c1690089076e0988408836b07c41c0417f841605fc0ee418d85fe0e2a0a7c12b029d046e09f83a305ce0ad4101811b00d6083a055c2bb01550416135822681bb099c13480348137099c0ed818d065901c60388104809b026c048403d840203740da8055038e0ac410d8217002e013401e41b9819e100c090404b825a012a092c1b905f2049209cc0c90271068e15d815482b302e40434127857604c40ac408d83f20f3a01ec091007a0232069c257043e0afa04ac27f0346034c093401b803602520e4c24d02da072411b82a3054a0f52158c201036d0abe13a827703920eb20d1c1a30342002a154c1210322050a150c1ed06850a6e0708384852f081c1c7422b84be08ac0668250849304ac0678316829305240a24221849208820f9c25706e9065e0f9806d032e08f611e811a804704c40114073857601ca119c2b90465089e15d83d880cf089c033428b84ba0ca2079c12d01e503760ff80dc84db072c1e6419b8336064a03ec0a700f909ae15d81ff02620bdc0ab41b5838e06d211fc1ff043508ce14483d280e707f4039423184960a5a031c21b02ea018a05bc0d3016d00de12e803684530704149420d843e09b2063c23f018d001e09580cf000e00bc1fc408b8116094a034c20d00d1037e12f80cf0256037a0dcc167046106a60998090831f081c1c34157857604c40aa413984c603c204cc12d013104a608881b9056904960ca816703e206a204cc3c7027202640c7412184be033c12940bd825a0a1c19540ab8262055a00fc26b0322094a006c0ab001a007c05e82cf058d00de1118228803f00dc00f41038256040a034c1fb00d1040e1db809b02410276028809c81a30a4c17183a080fb0344192403b82520492003c223000e033c081814301c60edc0c8807d0305009e067812b0246037c01d80268197064406541af86a20d92050c2a90542028410b409d83e60eca04cc09d013100a610081ae802300440144119827e0462068c33d07c5027e1b68369048e0daa033c26901a20942021c067013e010a024c2bb03fa071c10b80630362027c02440ed857607f40e3821a806704cc12f8032818b0adc10d40b5816a03b406240f184ba08ca063c0f1018d0a0e0e0833085030c1c15a41af833a06ba11ec2eb03ad05760df815d052508d616082b48467088c128420f83f20fb20efc22502850766131817d049d06d610083c2836701b41df4193840201542004161826e043a0aec31d05ea0f9a0a7c143019e100a0a1c25f078104e60fd8416824704ac1f5410b856e0f6a082c0fb01f200d207fc1e705350386028810880e7071c10b4039859601ca011c02301c100a601c802881ef04c410c40f3801601d420740dd80aa071c10b808d009a06c2060c203042d02fe02a83e08133028409140898272046a03bc1f106ad0076111801c80e704e40a7406f820e03dc1e5406980e6077a00ec01d04a1014e09e813f06a90116100819d0016014c0d8403383fe0a0a00ec25f044601a411a80bf04660074129815d00de04cc142808b03f6022415782bd006607ec111828505120a04022800a806701bc12f822304a601a41198235003a02fc04581fb02ba02240c8826b0066002c03b8098811705740c8818280d3097c045826300d1026610781de80d3091412680b900d2041a037c25f00de022e09980df01b6008c07f406f8266097c1118253005e07fc14180bf018201bc11980b902da0db42098360810306fc181406f80de060404080898346002a040c18103fe088c1428081047a0a040228104810307fc005828b008a0a02037c19104460a140c1800702c20414140823d051501a616a82dd07460c8c148830b06f100be099822304be033c128806f005e01e40fd8069061e0492017c22304be033c12882530322060c0ae823301120924099826b019600bc04081248113022403782850446097c067825104a606440c1815d046604cc157824d05790226111825f019e094412981910306057411981430112097c11180cf04a609440c8818302ba08a40b08233026607fc14180b901ba008c04581c7071a0ce40ff8263013200d40388125012204d4027810b0565026613180f3024a01ac04c408b83fe098c0d7808b06720494035809907190226111825f019e09441298191030605741198089028709241d740eb87e20ac2044c0cf0446097c128806f04a606440c1815d046604cc075828d022a03740e7824901960494044841081d7097c11180cf04a609440c8818302ba08cc075802f049209aa075c06f0446097c067825104a606441468133050a0af41e28081024a022e12480ca810304cc038808b006a03ac06e406f8446097c067825103260a1420a80cf0446097c12982510322054c099817d04c601bc0a0812500d601c401a80f901ba)) (q (ReplayFast.packedGroup 6 0x2600780090062003e0ff81fd03ee0d1c1b0816704460d8c028821504aa003c1ac80710242058c12282d1049a0db2004c00906d100c6023821480130954004803107ae0db201ec0f50172035c0918352805708e409e802b03e20bcc172803d05c2043a024c11305720552007c06d001d011e142820a804b05b40d04011804a0042007c0e105aa0bec173832f01c60472000c313053e051c1d981d502b60b7417d810703ae02b40078000808b044c118403f82260744082403d84760daa01dc2a507b9004601e80bf002100a612c8028806b02ec1a9403184b20d4a015c1f101a500a605d810c804b097c205819b032605bc13d808b0339006e012801a802b05a40144011838a102c02a816f0095002600a8027002208b40e78009000900561168005001a059c00c400983fe04c400a80c3016202cc11381b90316097c004822b04a6032c1d780aa8013097c004813103fe06e420a801504e6030c058806702a6094c01a8188801300241f94011845a0042013c34703ea095c001801981720b62001c02703ea00ac0018333028e005e09e803e800700ac12d800b002e00c4001800b003200ec02282290301011618e832305ae0ba4178810906ea04dc0428088807f0e8c16f812880770d34120834904520ef4068813706360c8c05482df05e20584057814c8063005c005802b0006002c00c829d027a07cc018804d07760e2a018c3e10236013c16a8108802f002c00c801680570014005801906ed009e00c800b069d000e00180c6804703241d04019800a095c011824700a60d6c00c83468047011c0ee82a103ea079c022834080330c4409e82ed01460294172830d01ca061c0154013855e0722002c023000a095c1b3800d07dd00160058019004600140308026800b0a340058019002600140118027871e0dd409f8282800b048c067802701f6001404f822503be0aa403880dd028201ec01d402380260064005828d00ae008c1b0834702ce0272011c25f048a1054011805d04e609bc138809f01f200c404d803504a6057c0c182430012039a00bc26902ce017a009c01304ae08fc0248366802701a401f801705220c7416b80190016042402781a9002601ac0c640698092002c1c74017809201a412b823f05220c7400b835c80d3012400581b5071e0e140e183a9052e084c0c2815c80c3097c09180df004600940308141055209f40478075079100d60ff817f0069012600c803f082a09c412f81ff05760174018825104c603ac1018320802f07c4024401383960f42001c0cf004e005c0098003000a0234038827d00fe0f2201fc03f0016059c034407182420aa40c1406985420ea2029c1f5068d012612b82f2807f0aec00c812f001601a40fe807301da071c101831f026a055401f8053009101a60348291063a0b5c14d834e808b0114168406984ae07741d44061819e04ac01d814f032201c2018c0f903fe04bc06c80f70126047c0ab8061043600c4113401f84be033c0a1810301ba007a02ec41504be07fc09781270156048c06d80ef023e052c1d880a080af0a1c12f818e8033002c008c353002200640068404803310140f881f506c20acc1a3401180d2017403b80c70022015c0f683328023080409881bb00aa004400c407780d206d40f580c70665017603483ff018e0a7c16e83ef00b901a60638069056602041af406980d207f40e2827f0766013c076804902ea06da034c26900bf06fc199405d835e041a02bc1af010d014e02782d0807f05d402f81b6805b00b401f404b81220862022c04f07c1006e1008057012d006610081da8017040400580cd052200bc00d400d83da0d9a005c00d04ba002c08080cd051a0af400c804b017a0112025c0cd00d10066066828d0016003408082bd04ba0a140258044801b00640668291059208540064019819a04040058019008b0a4400dc31d05d201da00cc13103f600dc03c80f10036103404a80988017002c1308285020207fc066828d005e0ed4148804506360e8c0a28223006e017413080d5045a045405a80530032098c12783ab02f205f2006c0ff06c5002e080828504ba083c00680cd00160a4418d82df0746014c094400b819a0404142825d041e01140ff800b00d3085407983a8808b0334080828504ba0a4418e82e9006e01a403b400d808a09841428101051a083c006407782320d62022c10104da01da005c03702e205ac09680b7001606b402240b7844602da03bc077006e0594066828f063a0bd40b980f304b60cca03bc10104da09740808285019a0a3c18e803700d20ba410a83a500ee04661d38139023101a610781ff025a01e4078801b081e0254034814882e70dbc0f2837082030334148831d05ae07841b080e1068d005e013801701bd003606a805d006e08b40bb817302f2045405a839707360e7c0068392816f040405b417d87220e641ce800d072902de02e80b5016d0336122805c81170334045407f820601fa0b3c25706d1038e064817d01c5034e0b380d2842b096c1a941e182da00da0d0c2450515004e013801301bd060612b838e806b01a401a40f180f207ec0d0818103c1031e12b825b06e502d605a80c701e1063e0fe83b4803f007c128413b8412063a079c1f106f902461dc8319005a0852026c34f00da0e2a023c257075100460088090801703cc026800a8023) (q (ReplayFast.packedGroup 5 0x4027800306da0ae40898155026a06ac18683610026059a001c00303820fd2003c007042a00340048367000a0d1c1ad80a703de0004027810902a20b6c07a82cd00420922006c00506b600241b38347014e0004027803906b100160028167000f00240068001009e0eca002c009001a00040278005042a0eca002c005005e0d62002c009001a0004027800506b604241d982d502ce08541738023003900160048001009e0d9c098805506c20fec1b68049026a06aa000c001001e001c00282ef06d90016000801102b20012000c00906ce003c00a800706b600641b181e30106045c0cc8205002e000417982e100b50066096820104c9005e0078007002a0a741ad812d040204f410e83ba800f001c1b6800f004e000c1b480b9004a0b4a003c347002e00241b381ef002a003c0e6821107a209dc13c827502760d8c0d88199000e0aac13381d903a9005e1a3800906ce003c1ad81cd07a20d8c102807c802b003c005836d039a002c1b6800f0026059c1b483d106c6002400682d9006a005c1a3801b066a0ac400a827b0031005e005836d001e004c0b38009001a0d641b3814705f606ca005c011001200340054011801209aa007c00903f2003c1b6819f00170a4c043831d0172002c0b382f2800f059c0038214801f00241b08367001e0a540228245049a0dac1b481bd043e0492007c00f06d6092c144835b03a608dc151813d001207e41b08367032a081c140837b061a02e4117822106d1003e1ad800903f20d841b3800f06d209340ca8207027a0dec186828101720954020400f86c208b41ad816700550026004835b00220d8c104800f068e07a400b8359027a0dec1fb803d07c9006e099801a8033097c0454017801e0d1c008836303d200241ad806d026e0664104823c802307dc007834700120d6c008836101c2014416a801707460db419282b703a20302008c1f700120d6c1f081c7009e042400b82d506da0e8c15b80c10649003e0e781ff001e00641b6801106c200241ad813d002e013c032805907be01bc08881a5034e02e417082c3062a0a7c005822f06d1005e1f48109002e0b5200cc2b70031003e004835b027a07fc08a82b70066042c0e88203064a08d41bd833700b202e401a82d706d2042401b804f00c50026004800f05660d82004c2bb068e0024089837f03a20a6413c827500620d8400c82ad03ee00ec0d18363005a04d40748209032e03f400f835880330a640e880c50032085a018c0ed00e600660bd804280130db40048347000607d400c400f801e0db40ca8031068e038408981d104660b7414c836b041a09341b44031801e00fc1b6400f8102) (ReplayFast.packedGroup 1 0xf000e000c1a98005068e00241b381ef0002013c014801306d1001e005836c800700241b38207000a0d1c003812f03de))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10060 : (runProg 5 (evenMask 217) (s10060,get4 s10060 0) p10060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5145 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s10060 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u126 Z2393 126),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z651 u69 69),(R (R u121 Z2964 121) u125 125),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u121 Z1279 121),Z3739,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z1914 117),Z5768,(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨Z247,(R u121 Z2535 121),Z247,Z247⟩,⟨(R u71 Z751 71),(R u126 Z3200 126),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1495 u125 125),Z3861,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2126 121)⟩,⟨⟨(R u1 Z392 1),Z2660,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z909,Z3333,Z909,Z909⟩,⟨Z1581,(R (R Z4913 u20 20) u84 84),Z1581,Z1581⟩,(R u43 Z2248 43)⟩,⟨⟨(R u76 Z588 76),(R u126 Z2816 126),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1128,Z3574,Z1128,Z1128⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2346 u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 (R u43 Z2413 43) 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z683,(R u121 Z3046 121),Z683,Z683⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3780,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2007 71),Z5821,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u121 (R u117 Z2550 117) 121),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z778,(R u126 Z3205 126),Z778,Z778⟩,⟨(R u126 Z1530 126),Z3874,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2157 u58 58)⟩,⟨⟨(R u65 Z428 65),(R u100 Z2695 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1023,Z3388,Z1023,Z1023⟩,⟨(R (R Z1604 u91 91) u127 127),Z4973,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u100 Z2282 100)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R u117 Z2864 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u71 Z1163 71),Z3591,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 Z2358 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2453 u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z701 u80 80),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3830,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u71 Z2019 71),(R Z6839 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2581 u58 58),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z843 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1542 126),Z3879,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2185⟩,⟨⟨(R u26 Z459 26),(R (R u117 Z2767 117) u125 125),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u117 Z1062 117),Z3519,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5066 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u76 Z2287 76)⟩,⟨⟨Z628,(R u121 Z2951 121),Z628,Z628⟩,⟨(R u71 Z1174 71),Z3619,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1758,(R (R Z5289 u56 56) u120 120),Z1758,Z1758⟩,(R u62 (R u38 Z2365 38) 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2505 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z742 71),Z3121,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3841,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7588 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩⟩,⟨⟨(R u71 Z361 71),Z2613,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z864,(R u126 Z3303 126),Z864,Z864⟩,⟨(R u63 Z1557 63),Z3883,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u43 Z2196 43)⟩,⟨⟨Z493,(R u62 Z2790 62),Z493,Z493⟩,⟨Z1105,Z3566,Z1105,Z1105⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2320 u61 61)⟩,⟨⟨Z635,(R u121 Z2957 121),Z635,Z635⟩,⟨Z1210,Z3713,Z1210,Z1210⟩,⟨(R u100 Z1860 100),(R (R Z5650 u56 56) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u126 Z2380 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2401,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z652,(R u126 (R u121 Z2992 121) 126),Z652,Z652⟩,⟨(R u121 Z1280 121),Z3756,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1919 u69 69) u102 102),(R (R Z5771 u56 56) u120 120),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩⟩,⟨⟨Z287,(R u121 (R u117 Z2538 117) 121),Z287,Z287⟩,⟨Z761,(R u126 Z3201 126),Z761,Z761⟩,⟨(R Z1496 u125 125),Z3864,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2128 121)⟩,⟨⟨(R u65 Z415 65),Z2663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z3339,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1582,(R (R Z4914 u20 20) u84 84),Z1582,Z1582⟩,Z2254⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z2825,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u7 Z1132 7),Z3575,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2351 62)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2429,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z687,(R (R (R Z3069 u91 91) u107 107) u127 127),Z687,Z687⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3782,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u71 Z2012 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 (R u117 Z2551 117) 121),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u1 Z814 1),(R u126 Z3207 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1535 126),Z3875,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2159 u58 58)⟩,⟨⟨(R u65 Z430 65),(R u100 Z2700 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1046 u5 5) u53 53),Z3446,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5015,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u100 (R u76 Z2283 76) 100)⟩,⟨⟨Z599,(R (R Z2876 u120 120) u127 127),Z599,Z599⟩,⟨(R u71 Z1165 71),Z3595,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1746,(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),Z1746,Z1746⟩,(R u62 Z2360 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2475 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z702 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u76 Z1439 76),Z3833,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u71 Z2023 71),(R Z6844 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨(R u71 Z330 71),Z2607,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z847 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z1546 126),Z3880,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2186⟩,⟨⟨Z473,(R (R u117 Z2770 117) u125 125),Z473,Z473⟩,⟨(R u117 Z1067 117),Z3546,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1641,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),Z1641,Z1641⟩,(R u100 (R u76 Z2288 76) 100)⟩,⟨⟨Z629,(R u121 Z2952 121),Z629,Z629⟩,⟨(R u71 Z1175 71),Z3620,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z1856 100),(R (R Z5300 u56 56) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 Z2367 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2506 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z745 71),Z3123,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3858,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u121 Z2115 121),(R Z7593 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u71 Z363 71),Z2620,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u26 Z882 26),(R u126 Z3306 126),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u27 Z1559 27),Z3885,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2242⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R u62 (R u38 Z2792 38) 62),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨Z1124,Z3569,Z1124,Z1124⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2334⟩,⟨⟨Z641,(R u121 Z2961 121),Z641,Z641⟩,⟨Z1222,Z3733,Z1222,Z1222⟩,⟨(R u100 Z1863 100),Z5761,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u126 Z2384 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z2402 43),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z653,(R u126 (R u121 Z2996 121) 126),Z653,Z653⟩,⟨(R (R Z1282 u90 90) u91 91),Z3760,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u38 Z1936 38),(R (R Z5776 u56 56) u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩⟩,⟨⟨Z290,(R u121 (R u117 Z2544 117) 121),Z290,Z290⟩,⟨Z772,(R u126 Z3202 126),Z772,Z772⟩,⟨(R Z1497 u125 125),Z3868,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2140⟩,⟨⟨(R u65 Z421 65),Z2666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z3341,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z4915 u20 20) u84 84),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u100 Z2279 100)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z2848 u53 53) u56 56),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u7 Z1139 7),Z3579,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1712,(R (R Z5172 u20 20) u84 84),Z1712,Z1712⟩,(R u62 Z2354 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2431,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z699 u80 80),Z3071,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3823,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 Z320 71),Z2560,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z821 1),(R u126 Z3209 126),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u126 Z1536 126),Z3876,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2177⟩,⟨⟨(R u65 Z431 65),(R u100 Z2706 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u117 Z1056 117),Z3456,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5036,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u76 Z2284 76)⟩,⟨⟨Z609,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z609,Z609⟩,⟨(R u71 Z1167 71),Z3615,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z1752 100),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 (R u38 Z2362 38) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2502 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z703,Z3118,Z703,Z703⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3835,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7522 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2608,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u65 Z849 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z3881,Z1553,Z1553⟩,Z2187⟩,⟨⟨(R u76 Z479 76),Z2772,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1076,Z3563,Z1076,Z1076⟩,⟨(R Z1655 u80 80),(R (R Z5102 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2316 u61 61)⟩,⟨⟨Z631,(R u121 Z2955 121),Z631,Z631⟩,⟨Z1182,Z3708,Z1182,Z1182⟩,⟨(R u100 Z1857 100),(R (R Z5574 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 (R u38 Z2368 38) 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2507,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z746 71),(R u62 Z3191 62),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z3859,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u121 Z2117 121),(R Z7736 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 Z364 71),Z2644,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z887 u20 20),(R (R Z3315 u120 120) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3886,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,(R u43 Z2243 43)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u126 (R u117 Z2803 117) 126),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1126,Z3570,Z1126,Z1126⟩,⟨(R u65 Z1692 65),(R (R Z5150 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2342 u125 125)⟩,⟨⟨Z644,(R u121 Z2962 121),Z644,Z644⟩,⟨(R (R Z1231 u84 84) u120 120),Z3735,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1871,(R (R Z5765 u56 56) u120 120),Z1871,Z1871⟩,(R u126 Z2386 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 (R u43 Z2407 43) 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z678 u30 30),(R u126 (R u121 Z2997 121) 126),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3763,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1997 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u121 Z2548 121),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z774,(R u126 Z3203 126),Z774,Z774⟩,⟨(R Z1498 u125 125),Z3873,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2149⟩,⟨⟨(R u65 Z424 65),Z2668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z3357,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u76 Z2281 76)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R u117 Z2863 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u71 Z1161 71),Z3589,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u38 Z1729 38),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 (R u38 Z2356 38) 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2452 u107 107) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z700 u80 80),(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3824,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u71 Z2018 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 Z321 71),Z2567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z823 1),(R u126 (R Z3210 u125 125) 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1541 126),Z3877,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2183⟩,⟨⟨Z440,(R (R u117 Z2766 117) u125 125),Z440,Z440⟩,⟨(R u117 Z1058 117),Z3495,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5044 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u100 (R u76 Z2286 76) 100)⟩,⟨⟨(R Z620 u5 5),(R u121 Z2949 121),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u71 Z1169 71),Z3616,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1753 100),(R (R Z5274 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 Z2364 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2503 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z704 u80 80),Z3120,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1447,Z3837,Z1447,Z1447⟩,⟨(R u57 Z2089 57),(R Z7527 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z341 7),Z2611,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z859,(R u126 Z3302 126),Z859,Z859⟩,⟨(R u27 Z1554 27),Z3882,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2188⟩,⟨⟨Z484,(R u62 (R u38 Z2789 38) 62),Z484,Z484⟩,⟨Z1089,Z3564,Z1089,Z1089⟩,⟨(R Z1656 u80 80),(R (R Z5105 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2318 u61 61)⟩,⟨⟨Z632,(R u121 Z2956 121),Z632,Z632⟩,⟨(R (R Z1205 u20 20) u56 56),Z3710,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u100 Z1858 100),(R (R Z5640 u56 56) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u126 Z2377 126)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u57 Z2509 57),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z749 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,Z3860,Z1487,Z1487⟩,⟨(R u121 Z2119 121),(R Z7759 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R u71 Z370 71),Z2646,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z897,Z3323,Z897,Z897⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z4911 u20 20) u84 84),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R u43 Z2245 43)⟩,⟨⟨(R u76 Z586 76),(R u126 (R u117 Z2807 117) 126),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1127,Z3572,Z1127,Z1127⟩,⟨(R u65 Z1698 65),(R (R Z5151 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2344 u125 125)⟩,⟨⟨(R Z647 u69 69),(R u121 Z2963 121),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3737,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u117 Z1911 117),Z5766,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z2390 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10060 ok10060)
