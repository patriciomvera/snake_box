import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s40585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 828753601639006240) (lf 57349)) (node (lf 2617548835) (lf 864776895462899740) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1144014369366933558) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538181550126) (lf 1130493676758532122) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9740061028098951421958) (lf 128652189450280) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6862972516324592599178) (lf 1008922871206674472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 981901273039798348) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056315) (lf 1130514568285077542) (lf 2056315) (lf 2056315))) (node (node (lf 14027202705) (lf 1053944574500093959) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 981879283478380588) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1144034160576069722) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 1103500669920936016) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 954865381221548056) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 835670) (lf 12685107373) (lf 12685107373)) (node (lf 15101305041) (lf 1130491476795719692) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 828752500785184780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3539321) (lf 891813892295540772) (lf 1335429)) (node (lf 55528088969251) (lf 85768618557468) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768159698950) (lf 954865381355978810) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906513073) (lf 1130493677161185312) (lf 15906513073) (lf 15906513073))) (node (node (lf 86321394720901) (lf 12886007872) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 128650914381864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 123152013983820) (lf 1695947) (lf 1695947)) (node (lf 2007277) (lf 138001058758704) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 9329115222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 12214517814) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374874) (lf 1144042956669141092) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293467) (lf 828744803935240200) (lf 3293467) (lf 3293467))) (node (node (lf 10478164980977407000588) (lf 123151745384472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405495) (lf 15704342628) (lf 106115691405495) (lf 106115691405495)) (node (lf 128658095751330) (lf 1130517865075179532) (lf 128658095751330) (lf 128658095751330)) (node (lf 3162443) (lf 6493974571253223391252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 9060024331) (lf 909828291610361904) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 1008900880973791272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777861) (lf 1053944574500454458) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 15033171979) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 819749695282135084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 1053958868151484500) (lf 15101206673) (lf 15101206673)) (node (lf 17114718399) (lf 138001998348358) (lf 17114718399) (lf 17114718399))) (node (node (lf 47830836387863) (lf 94560953106456) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 12483231802) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1130488177992351752) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 828753600028393480) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 8053768216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 864791189114060854) (lf 35738356162593) (lf 35738356162593)) (node (lf 109412288176133265261609034) (lf 1130496974890811412) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424597) (lf 7453367392674450538516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 981870490002604060) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 15704342568) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 954868682172563520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1103500666968145956) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 100064886882358) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 864785693166534700) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 123152013983830) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178761) (lf 1130534361105285182) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 12885426200) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957909034) (lf 819276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114603727) (lf 1130511267736879112) (lf 17114603727) (lf 17114603727)) (node (lf 3244337) (lf 6124985642184786214924) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 7822194192156302082076) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305052832) (lf 100062269718582) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315742797) (lf 1103472078725873686) (lf 7315742797) (lf 7315742797)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 1071957877122252832) (lf 548869)) (node (lf 3422904355) (lf 85767678951452) (lf 3422904355) (lf 3422904355)) (node (lf 55531042021443) (lf 864793389747929146) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114718415) (lf 1130500273828397082) (lf 17114718415) (lf 17114718415))) (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 6711590952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 116556286296140) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 1130534359494672422) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 119856096297036) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 1008900881242652716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 9371999951612480929882) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 7231754255613330292744) (lf 3227925) (lf 3227925))) (node (node (lf 981870491076804746) (lf 102261426962456) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 123159932829786) (lf 12684992669) (lf 12684992669)) (node (lf 15101206689) (lf 1103475376589717516) (lf 15101206689) (lf 15101206689)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3391869) (lf 828755801064947750) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 981870488727535644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253893) (lf 102261292974138) (lf 14564253893) (lf 14564253893)) (node (lf 974947) (lf 134702523744288) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1105996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958095) (lf 1144037459110920268) (lf 1958095) (lf 1958095)) (node (lf 1941693) (lf 1103490772168654896) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 123154631262304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512780695877238806) (lf 128655075131446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853147) (lf 137998105485324) (lf 14832853147) (lf 14832853147)) (node (lf 3440925) (lf 8781325793804024987656) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638235) (lf 116554004594712) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117047) (lf 983142) (lf 140200686117047) (lf 140200686117047)) (node (lf 107598678076771388835266596) (lf 1103464382010146836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 6125057704176870785044) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 1138712) (lf 936856486981271620) (lf 4630618117)) (node (lf 819750800901554310) (lf 94566053412904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335753) (lf 1144016568390189114) (lf 14564335753) (lf 14564335753)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1138788) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7084387488397454164012) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 981901275053113428) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 138002669437008) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 11543085080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 12885606464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1130493675550572552) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 7969786148149640167432) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615890572) (lf 128649974808600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926222913568) (lf 864791192066850870) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176132714901618730) (lf 1103486372243030036) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408215) (lf 8781623037976501747732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 1053928084040663068) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 981886979388424232) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053955576127045770) (lf 981890278594658368) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147447) (lf 1103478676869480486) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 100062269456395) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 981879282807177260) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 8053882966) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 1103496271069052996) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421454868) (lf 14630469656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105016045559979) (lf 17046683724) (lf 105016045559979) (lf 105016045559979)) (node (lf 139653010899150) (lf 1130514566271811592) (lf 139653010899150) (lf 139653010899150)) (node (lf 3408183) (lf 7010429357724455305228) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820304) (lf 105563585773596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 981884781170737206) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 1130496975025029142) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 8781623039076013375510) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 7969741127546529169444) (lf 548875)) (node (lf 12013838499) (lf 1053928081825824796) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 9371810782835944980538) (lf 14295802051) (lf 14295802051)) (node (lf 1144045712696787118) (lf 1130511268944838682) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269899) (lf 1053936880133685292) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 119853613269032) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 6711590988) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 138001058709546) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 128652189450316) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 94566053871660) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1144037459110953056) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 6124985639985762959368) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 105558888153112) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 14630715482) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3260741) (lf 7674755338759085572108) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3506557) (lf 882806693175001126) (lf 1597579)) (node (lf 11074289796) (lf 1053928081826021404) (lf 11074289796) (lf 11074289796)) (node (lf 1712327) (lf 8634058113476532584506) (lf 1712327) (lf 1712327)) (node (lf 811091) (lf 1103489671583268896) (lf 811091) (lf 811091))) (node (node (lf 774704907278172292) (lf 14227767307) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076880) (lf 139646433280076) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 69826975227967) (lf 1103496269726875696) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85771907383428) (lf 128651921129578) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 12482871354) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569883) (lf 138002266234954) (lf 14698569883) (lf 14698569883)) (node (lf 3211553) (lf 6493974564656153624584) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 116555078336536) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866543) (lf 17046683768) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029808136231) (lf 1103469879568367636) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 7305649324896429572116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 9060679704) (lf 972891881070067792) (lf 10000343173)) (node (lf 819750800901554310) (lf 12885426216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 105559827775552) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1130507971080994852) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 837764095402262572) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9371954912317672259668) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 134706147819630) (lf 3260675) (lf 3260675))) (node (node (lf 12215050374) (lf 954857684640038936) (lf 12215050374) (lf 12215050374)) (node (lf 12886417590) (lf 12885737536) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 7674728314962298044424) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 10469310492) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 1008906378532192310) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411765419) (lf 1103496267847827476) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391835) (lf 6493974572352735019030) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 105561169854504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1008911876358930496) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 101166210834470) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 102259682131979) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 1144008871808434220) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 139646433280086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 1130514570432561222) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 15704342552) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 14227898452) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 1103512759717183496) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506491) (lf 7674512144379207122956) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454621) (lf 119857237147676) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 100062404050998) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 138001058545686) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 909828290133966874) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 7674638258362913259556) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8265096193911231774748) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 102261427109946) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958065) (lf 1103500666297057306) (lf 1958065) (lf 1958065))) (node (node (lf 42334217805837) (lf 12214951990) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 123153356161064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448519) (lf 1008926169741606988) (lf 14027448519) (lf 14027448519)) (node (lf 1711434936395595868) (lf 1130514568553513002) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9371999954911015813216) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 5682272789415183171592) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 105561169854488) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 128657893703776) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 1130512367516958732) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 7453160227091591118868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 972878685722574886) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 837764092583575592) (lf 56627600613411) (lf 56627600613411)) (node (lf 1630345) (lf 8634085135074296856634) (lf 1630345) (lf 1630345)) (node (lf 2023669) (lf 1103500666699710496) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 14630838362) (lf 253963) (lf 253963)) (node (lf 8707709976289488486564) (lf 128654404042796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 981901273039814740) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884832075838) (lf 134702926594110) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 1130484879457419272) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 119852807929880) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689390) (lf 837769592960401462) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61030211084363) (lf 1130493676355878932) (lf 61030211084363) (lf 61030211084363)) (node (lf 3293521) (lf 828753600833699860) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 10470121500) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 14630469672) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 1144019866924712000) (lf 58829979639883) (lf 58829979639883)) (node (lf 991349) (lf 1103492970386636836) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 983051) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 864785691555921964) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1053958869091172436) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 1130514569895690302) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 94566053412888) (lf 48929945346069) (lf 48929945346069)) (node (lf 1573049) (lf 14227767372) (lf 1573049) (lf 1573049)) (node (lf 14832803997) (lf 138001058430984) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 5534689831825006821388) (lf 3457325) (lf 3457325))) (node (node (lf 35736342732825) (lf 85769960357916) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 1144014369366573110) (lf 106115557105825) (lf 106115557105825)) (node (lf 9224435015574619766954) (lf 1130534358286712852) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3178845) (lf 828753600967917590) (lf 3178845) (lf 3178845)))) (node (node (node (lf 22541666230281) (lf 100059182333963) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498147) (lf 6711509032) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1144019866924908608) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 1103489671985922086) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 8634031084182186917932) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104419557713788998) (lf 8634085152666482901082) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 1130517869235929162) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 864791188308672536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150619963546) (lf 139652204838996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323032608) (lf 1130484879725854732) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244351) (lf 7231799293808627335180) (lf 3244351) (lf 3244351))) (node (node (lf 123158188531868) (lf 128653330300956) (lf 123158188531868) (lf 123158188531868)) (node (lf 13624729795) (lf 100063612026934) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291535) (lf 1130514567211335702) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359083) (lf 6493992592248802672672) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7674593220167616217120) (lf 90117)) (node (lf 2885984291) (lf 8265006121918684200988) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 864793388137316410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718443) (lf 1130494776270176282) (lf 17114718443) (lf 17114718443))) (node (node (lf 79174032212100) (lf 9329115176) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 116554944118824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1008922871206674508) (lf 59928820162573) (lf 59928820162573)) (node (lf 1040507) (lf 1103496269055787046) (lf 1040507) (lf 1040507))) (node (node (lf 7674638256168252833928) (lf 1053944576715079738) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 981879283612598316) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603545) (lf 1053962166686498906) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326223) (lf 1130534362313244752) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 102260353220632) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 15704342614) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 1103472078054785036) (lf 15101304993) (lf 15101304993)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3187075) (lf 909828290805055524) (lf 1597573)) (node (lf 55528357404707) (lf 85769960734748) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 8265096210403906191418) (lf 13893165251) (lf 13893165251)) (node (lf 1712305) (lf 1130494776672829472) (lf 1712305) (lf 1712305))) (node (node (lf 95117487743109) (lf 12885426187) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 139646433427496) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 123152148201548) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 1103486374122078256) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 119853479051275) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 119858981978166) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388745191309338) (lf 139646433427556) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326235) (lf 7305586267904576503816) (lf 3326235) (lf 3326235))) (node (node (lf 10478164982626875768844) (lf 6711509016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405487) (lf 983140) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382426180) (lf 1103500665357533196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 828750302298767380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 85771235328024) (lf 972878686393663536) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 94564711235624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564237449) (lf 1144016568390041658) (lf 14564237449) (lf 14564237449)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 15033524320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 116556286312532) (lf 1728595) (lf 1728595)) (node (lf 1148555360443678910) (lf 134703731900490) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 47832447000599) (lf 327704) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 139650460008506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1103469878763061256) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 7969741112153366380552) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939732) (lf 123152013983768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028272) (lf 864791189785149494) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609002) (lf 1103478675661520916) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473749) (lf 7674728321559367811092) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7231862348606289805445) (lf 1008892087766876188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 983080) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 981890277923536960) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523817079) (lf 1130534359360454692) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 954863185889493046) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 9371810775139363586092) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 123153356161110) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211529) (lf 1103490773510832196) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 622616) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909018) (lf 835660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114554575) (lf 1103490769484300296) (lf 17114554575) (lf 17114554575)) (node (lf 3260721) (lf 6272559594774731063308) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293649) (lf 774704905868115996) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194036617376) (lf 100063611895862) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742765) (lf 1130493676490096662) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3359091) (lf 7969930276531855818784) (lf 155655)) (node (lf 6644129827) (lf 981870486714155036) (lf 6644129827) (lf 6644129827)) (node (lf 55531042086981) (lf 864793389882146874) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718383) (lf 134702523695130) (lf 17114718383) (lf 17114718383))) (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8053768232) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1144030862041055308) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 1103478677137915946) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 123154631229516) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1008900882584829996) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 123152148234336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 7453115184498247565320) (lf 3277077) (lf 3277077))) (node (node (lf 981886983818403978) (lf 1053944574500093976) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 864795044787617948) (lf 14630551642) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709890961569) (lf 1130496974353940492) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178821) (lf 936849886958714892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3416479) (lf 828759099599880230) (lf 1597575)) (node (lf 94569074278532) (lf 1008892085149630492) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630405) (lf 102262635151418) (lf 1630405) (lf 1630405)) (node (lf 974931) (lf 101165808181280) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 622603) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739125901) (lf 11543347244) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 128649974808652) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 1130512369932877872) (lf 1810621) (lf 1810621))) (node (node (lf 10182981046450943836164) (lf 128649974808587) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 12214796342) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439179) (lf 137999716098084) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 5903651732698609958920) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682651) (lf 981901273039798296) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117039) (lf 17046683750) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382180388) (lf 1130485979774369812) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391821) (lf 6493992585651732906004) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 116557561364504) (lf 972885284000301124) (lf 4630683653)) (node (lf 95668720124038) (lf 1144008871808172072) (lf 95668720124038) (lf 95668720124038)) (node (lf 1712265) (lf 105558888251456) (lf 1712265) (lf 1712265)) (node (lf 2056419) (lf 101166076616740) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 1106022) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 837764093791649836) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 1008922871475208276) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 134704671424600) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 837764092583575576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 119859653066816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1103473177297993736) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 855785093397463048) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 128650914381848) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 954863182198439990) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407546245323) (lf 1130507970007253012) (lf 131407546245323) (lf 131407546245323)) (node (lf 3490135) (lf 6125012669280108625942) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 94560953106439) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 102261426962472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212746) (lf 981890278728876096) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 100064887078966) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1008900880974053420) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 139646433263702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 1103500669115629636) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421454856) (lf 15033171992) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105016045559963) (lf 14227783764) (lf 105016045559963) (lf 105016045559963)) (node (lf 17047486670) (lf 1103496267042521096) (lf 17047486670) (lf 17047486670)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919787536) (lf 10469605404) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 9371927874227233570870) (lf 5033730115) (lf 5033730115)) (node (lf 1941739) (lf 1103478675795738646) (lf 1941739) (lf 1941739)) (node (lf 3424613) (lf 6125039693076896153626) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 828755800930730020) (lf 286739)) (node (lf 15235063971) (lf 85769960652828) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 102260353368122) (lf 14295801989) (lf 14295801989)) (node (lf 1958125) (lf 1130512368456482842) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 94567329103916) (lf 1400971) (lf 1400971)) (node (lf 59926403964941) (lf 1053962166686400552) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 128649974693964) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 1130507971483648042) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 139646433067019) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1144008871808630828) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565912) (lf 123153356210272) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 6493920521460625080328) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 981890277923356696) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 139652607492186) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 6272568606372032331796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3539325) (lf 891813892429758502) (lf 1335443)) (node (lf 94569074278532) (lf 1053928081826037788) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027382921) (lf 981886981401952314) (lf 14027382921) (lf 14027382921)) (node (lf 811059) (lf 1130512368859136032) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 14228217940) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060496) (lf 128650914381900) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1720444884832141422) (lf 1130517867491098672) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 954848892909928580) (lf 128652189565034) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 116560715481146) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698504347) (lf 1103458883646619656) (lf 14698504347) (lf 14698504347)) (node (lf 3244321) (lf 828750301493461000) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 1053958868151468056) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200551833775) (lf 7084387493895012302902) (lf 140200551833775) (lf 140200551833775)) (node (lf 65427854647335) (lf 1130491477332590612) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 7969732111551181389844) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 139647037456408) (lf 1071975470918910040) (lf 11074084997)) (node (lf 26940786663461) (lf 622632) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 105559961993280) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 1103489671851704356) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 15704342539) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8633913990591875072044) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 116556286427220) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 138004682702958) (lf 3285391) (lf 3285391))) (node (node (lf 100065692762246) (lf 94563771711512) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886417590) (lf 128655746220096) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 1103478674856214536) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 7674755336560062316552) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 85767007567900) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 100062269636662) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224444023324234498250) (lf 1130517865612050452) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3440987) (lf 828750302432985110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 116553870311464) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8634085138372831739968) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 138001058676774) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 102263910137914) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 954857684774584364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 128650914381910) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 1130517868967493702) (lf 3260685) (lf 3260685))) (node (node (lf 50029859659795) (lf 983064) (lf 50029859659795) (lf 50029859659795)) (node (lf 102816351084699) (lf 14227914836) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 1130534357481406472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 7969660049559096819724) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454609) (lf 123155772080156) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 1053942375477182518) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 1130507970141470742) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359079) (lf 936849887898239002) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7969786163542802956324) (lf 1106053)) (node (lf 12013887651) (lf 954848889621086236) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 1053944574500241466) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040730801) (lf 1130522264061280282) (lf 16040730801) (lf 16040730801))) (node (node (lf 80999653353768227677749252) (lf 12483354682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 8053882920) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712335) (lf 119853479051340) (lf 1712335) (lf 1712335)) (node (lf 2056429) (lf 1130517867088445482) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 116557561495636) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1144037459111116896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 5903633718300100444168) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1144019866924613656) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 15033368672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024035) (lf 1103492968776024076) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 7674521155976508391444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1071957877524906022) (lf 1089541)) (node (lf 56628540153895) (lf 94563100622888) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335813) (lf 1008908579166224442) (lf 14564335813) (lf 14564335813)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 253959) (lf 14630469643) (lf 253959) (lf 253959)) (node (lf 8707655931444491223180) (lf 11543707692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843409) (lf 1008922871206690900) (lf 1843409) (lf 1843409)) (node (lf 17114783983) (lf 138001461477438) (lf 17114783983) (lf 17114783983))) (node (node (lf 116558702747780) (lf 954848888546885656) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 12483067962) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1103464381204840456) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 123151745466392) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019871287656622) (lf 837769593094619190) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61030211084331) (lf 1103473178103300116) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342673) (lf 828755799856988180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 15033172008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979607107) (lf 954868679890862144) (lf 58829979607107) (lf 58829979607107)) (node (lf 958565) (lf 1130514568150859812) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 1138808) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 864785692227010604) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1144030862041350228) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 1130517868430622782) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1144008871808172056) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 704588) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 1103486371437723656) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522861) (lf 5682263784414951669772) (lf 3522861) (lf 3522861))) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 954863182332723254) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224444022773874507946) (lf 1130488178931875862) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 128649974612008) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132727140421) (lf 9371999937318829768768) (lf 51132727140421) (lf 51132727140421)) (node (lf 206716307161204) (lf 1103490771497566246) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940553) (lf 102261292744711) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 954857687056285740) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419557713788950) (lf 1008926171352268890) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211535) (lf 1103500669518282826) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 100061329932312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224218816401005428890) (lf 14630469718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401054597152) (lf 1103466580496564236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 7453160222693544607756) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453062800) (lf 10469965852) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 1144014369366786102) (lf 14161600707) (lf 14161600707)) (node (lf 69826438291503) (lf 1103496267982045206) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391851) (lf 7231862355198526914592) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 891813892027105312) (lf 155653)) (node (lf 3422855203) (lf 864776898415689756) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 864793388808405050) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 765696606900404250) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 11543830572) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810634) (lf 116556286296104) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 59928551661581) (lf 116554944118860) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007723) (lf 1130517866820010022) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 105558217064455) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8634058105779951190060) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1144034160576086106) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 1130534362850115672) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 981886979388424216) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 983126) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 1130493675819008012) (lf 15101272273) (lf 15101272273)) (node (lf 3440961) (lf 828755799320117260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3219847) (lf 972878685588357156) (lf 1138823)) (node (lf 55528357437477) (lf 981870487385358364) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263053914246) (lf 954865382295502906) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857723101360) (lf 1130496975696117792) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293082253) (lf 12886040640) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695943) (lf 1053965465221333068) (lf 1695943) (lf 1695943)) (node (lf 2007229) (lf 1130507971886301232) (lf 2007229) (lf 2007229))) (node (node (lf 46731190542357) (lf 1053962168901124186) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 123157516910646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 128650914381926) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 7453160220494521352200) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 8053686296) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117051) (lf 17046683748) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134604257418382426148) (lf 1103512759985618956) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 7674566191972782178324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 2684551179) (lf 972881985465417790) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 94564845453352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613961) (lf 1053944575440011322) (lf 1613961) (lf 1613961)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1106020) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 819749696892747820) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 981901273710936148) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 138002266783818) (lf 3162371) (lf 3162371))) (node (node (lf 84022336846697872777953286) (lf 128649974317080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 12885524544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1130491476527284232) (lf 6510321693) (lf 6510321693)) (node (lf 3408169) (lf 7969759126551875895304) (lf 3408169) (lf 3408169))) (node (node (lf 8117414157133615939724) (lf 123153356161048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 8043645207327418089526) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261412394) (lf 134702523645972) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490133) (lf 7674755343157132083220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 85771235917852) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 17046683688) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 1008911876090413120) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147495) (lf 1103475378334548006) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 100064886964278) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 954857684640301100) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 6845923414) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 1130512371275055172) (lf 3227913) (lf 3227913))) (node (node (lf 48929945329673) (lf 14227767320) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957843482) (lf 15704342604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034171598) (lf 1130512367248523272) (lf 15034171598) (lf 15034171598)) (node (lf 3309873) (lf 6493920523659648335884) (lf 3309873) (lf 3309873))) (node (node (lf 87045020344130017658339344) (lf 100066027552796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869298094524989600) (lf 8265123229802647207990) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693645) (lf 1103473178237517846) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 828753601907441700) (lf 155659)) (node (lf 11208532131) (lf 1008892084881031196) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 8633941019886220738618) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140203773485263) (lf 138001058578458) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 614411) (lf 94567328743468) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 119852807929932) (lf 5436465223) (lf 5436465223)) (node (lf 2056427) (lf 1130500274902138922) (lf 2056427) (lf 2056427))) (node (node (lf 3422740499) (lf 6711509003) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 9371954890327439704108) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1053965465221365856) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7674476113383164837896) (lf 3162391) (lf 3162391))) (node (node (lf 8043618171440365453450) (lf 1144016568389681176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 14630568026) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1103478675124649996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 972878683977744396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7969786164642314584102) (lf 1204363)) (node (lf 11544076450) (lf 1008892086491807772) (lf 11544076450) (lf 11544076450)) (node (lf 13356277897) (lf 981886980059775034) (lf 13356277897) (lf 13356277897)) (node (lf 1007715) (lf 138001058627616) (lf 1007715) (lf 1007715))) (node (node (lf 774698310208405636) (lf 1138764) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502292496) (lf 8053882956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1126034063100707004) (lf 1103492971191943216) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117108525670547) (lf 128652189450340) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 137999850315814) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 6051252706886319079432) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 1008922871206674456) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 15704457322) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808365639) (lf 1103466581033435156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 828752501322055700) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 128651921014808) (lf 936859785516154954) (lf 4630814725)) (node (lf 100066766635142) (lf 12214255656) (lf 100066766635142) (lf 100066766635142)) (node (lf 1777801) (lf 981890277923455040) (lf 1777801) (lf 1777801)) (node (lf 2056403) (lf 138001058660388) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 835595) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 837764094462738476) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1008922871609426004) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 118759604838488) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 864785690750451736) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105180088500219139439820828) (lf 1130494775062216712) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195179) (lf 972878683709308936) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1144042956669141016) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 100061330112566) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407411962059) (lf 1103489670777962516) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277145) (lf 828747003898052630) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 94567060045864) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1053944574500093992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 8634058116775067467840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523800663) (lf 101166210785318) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 1053942377691824182) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1053936877918847020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 128649974825046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 1103512763743715396) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 819224) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (node (lf 17047437518) (lf 1130517864806744072) (lf 17047437518) (lf 17047437518)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893777) (lf 116558702215196) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1008906378800791606) (lf 5033746499) (lf 5033746499)) (node (lf 15906726061) (lf 134702523662358) (lf 15906726061) (lf 15906726061)) (node (lf 3457381) (lf 828753601236353050) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 7453250307880231714852) (lf 548883)) (node (lf 11476983971) (lf 1144000075715411996) (lf 11476983971) (lf 11476983971)) (node (lf 116561454579844) (lf 981886979388571706) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040960209) (lf 1130514567479771162) (lf 16040960209) (lf 16040960209))) (node (node (lf 1663115) (lf 12214919222) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 1144034160575987752) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8053768268) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 1103489672254357546) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 116557561380948) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1053936878858616876) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1144037459110969440) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 828743704423596040) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1008911876090232856) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 15033204832) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1130507969470382092) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 6493929535256949604372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3359103) (lf 909828290939273254) (lf 1597587)) (node (lf 11544076420) (lf 1053928082765594652) (lf 11544076420) (lf 11544076420)) (node (lf 1777863) (lf 9371927876426256826426) (lf 1777863) (lf 1777863)) (node (lf 679987) (lf 1130514567882424352) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 1106006) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 11543543852) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1144042956669141068) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544902529086) (lf 1103500667773452336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558702747794) (lf 1144042957541720170) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107859607) (lf 12482953274) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 1130480481410842632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 7674566185375712411656) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 116556286296088) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327662) (lf 837769591349788726) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400242012121219110) (lf 1103472078591655956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244369) (lf 8781388850795878055956) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 10470088732) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 1053947873035124800) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 1103490771363348516) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 15704612970) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 837764096744439852) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1144030862041186388) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1130511271360757822) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 981879282806915096) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515702) (lf 12885884992) (lf 1515702) (lf 1515702)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 7969903241739952013320) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 954848888546983964) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 100062403854390) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224444023324234498218) (lf 1103500665894404116) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3473755) (lf 7674566193072293806102) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 327691) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 119852807847976) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132458688581) (lf 1008911877701107776) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 1103486373450989606) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 981886982408585274) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8043735273822407524396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 139646433427542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 1103500669249847366) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 17046683672) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 128657088397396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401323098192) (lf 666609718516678668) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162431) (lf 8781316788803793485836) (lf 3162431) (lf 3162431))) (node (node (lf 105563922071696) (lf 10469802012) (lf 105563922071696) (lf 105563922071696)) (node (lf 14161584323) (lf 1144014369366769718) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 1130512368188047382) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408231) (lf 972878684917268506) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 855785095276511268) (lf 1138821)) (node (lf 15235113123) (lf 954848890963263516) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 102262635069498) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941713) (lf 1130534358689366042) (lf 1941713) (lf 1941713))) (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 139646433263656) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1053962166686400588) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 1130534359763107882) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 1144030862913814612) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 12214435894) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 8053899364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 6272568599774962565128) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 116553870311448) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 96114251527134608588390430) (lf 139653010145376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 1130514566540247052) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 8781325800401094754324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3506559) (lf 909828291207708714) (lf 872488965)) (node (lf 56628540137507) (lf 954857684640038952) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712325) (lf 1053944574500438074) (lf 1712325) (lf 1712325)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 14630871130) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 116554944135252) (lf 15101206673) (lf 15101206673)) (node (lf 140204310388927) (lf 134703329247300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47830433718291) (lf 85767678558232) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642742935) (lf 12483084346) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 1130485978969063432) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 7969732104954111623176) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 6711590936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019321196298414) (lf 8633913996089433210934) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 61030076801099) (lf 1130494775867523092) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375445) (lf 7969759133148945661972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 85771235721244) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 819240) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 1103496268921569316) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 17046683659) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8043645201829859950636) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 119853479051350) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 1103500668712976446) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 12214255640) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576115739) (lf 14630469708) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101288655) (lf 1130507969201946632) (lf 15101288655) (lf 15101288655)) (node (lf 3178801) (lf 5903624713299868942348) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732817) (lf 6862963500321660567580) (lf 35736342732817) (lf 35736342732817)) (node (lf 869299194305118384) (lf 8265096208204882935862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 1103469879702585366) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 7969759134248457289750) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 116553870016523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 8053686312) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 1144019866925072448) (lf 59928820162629) (lf 59928820162629)) (node (lf 1693419988264583256) (lf 1130512369261789222) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879587985) (lf 102263641915450) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 94564711579692) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 119853613351002) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1103512764146368586) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 1144014369366392856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227823600260169882) (lf 15033172054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 1130488178260787212) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309887) (lf 7674521151578461880332) (lf 3309887) (lf 3309887))) (node (node (lf 123158188531856) (lf 139648446742556) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235342531) (lf 1053942376416755766) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 1130534358420930582) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441003) (lf 7969732118148251156512) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 972878685319921696) (lf 286725)) (node (lf 2886000675) (lf 954848888547278876) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 8043645209526441345082) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040943791) (lf 1130496975293464602) (lf 16040943791) (lf 16040943791))) (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 123151745466408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939107644646129676) (lf 1053958868151468108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007707) (lf 1103500667102363686) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 116557561364556) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 981879284820557868) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348761) (lf 1053962167626055770) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 5460866824533992112136) (lf 3195157) (lf 3195157))) (node (node (lf 837755303000948874) (lf 102261292744728) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953559197) (lf 17046683734) (lf 12953559197) (lf 12953559197)) (node (lf 15101272225) (lf 1130494775330652172) (lf 15101272225) (lf 15101272225)) (node (lf 3522881) (lf 882806691430170636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1071957877390688292) (lf 1204359)) (node (lf 10773096719422698307588) (lf 8634058096983858167836) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027382981) (lf 1008908577555529786) (lf 14027382981) (lf 14027382981)) (node (lf 1007735) (lf 1130500274231050272) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 622599) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 123153356161100) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 1103489672657010736) (lf 1941725) (lf 1941725))) (node (node (lf 10182728842672787832836) (lf 1144034161448697946) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503578646) (lf 12214632502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853195) (lf 1144042956669255786) (lf 14832853195) (lf 14832853195)) (node (lf 3391773) (lf 7674521149379438624776) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 139646433067032) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 15704342630) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604253569890156580) (lf 1130534357749841932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293515) (lf 7969714097152671875092) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 1105944) (lf 909834889216999492) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1053936877918584872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777873) (lf 9371999934020294885434) (lf 1777873) (lf 1777873)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 819211) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 819749697026965548) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8634058127770183745620) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 134704134553680) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 139646432772120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 116561118134336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 1103472077786349576) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 828759097586614280) (lf 3457321) (lf 3457321))) (node (node (lf 8117414155484147122316) (lf 6845923352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047604256) (lf 8633941017687197483062) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 109412288167125515646877738) (lf 138001058529300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359063) (lf 7969903248337021779988) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 1053928081825431559) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 100062403674152) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 94563771973676) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 128649974808662) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 1103492972534120516) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233353) (lf 704536) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104749883086422042) (lf 983116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17047486682) (lf 1103492968507588616) (lf 17047486682) (lf 17047486682)) (node (lf 3359031) (lf 828743704692031500) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 102265050841116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 981884781036519478) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 1130494776001740822) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 7453232293481722200100) (lf 286731)) (node (lf 11476967587) (lf 85768618475548) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 864793391090106426) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140203773485231) (lf 1130507970409906202) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 94567328940076) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 119853479051304) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 123151745466444) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 134702523826218) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 9328951372) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1053936877919043628) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865689) (lf 123153356193888) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 6051198663690790535176) (lf 3211543) (lf 3211543))) (node (node (lf 981886983751221386) (lf 105558217064472) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244535) (lf 128657491050586) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013430876934635680) (lf 1130500272888872972) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227973) (lf 7674737324360576057356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3473789) (lf 855785095410728998) (lf 1335435)) (node (lf 94569074278532) (lf 9371954881531346681884) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335815) (lf 981886980193992762) (lf 14564335815) (lf 14564335815)) (node (lf 1007699) (lf 1130507970812559392) (lf 1007699) (lf 1007699))) (node (node (lf 774704907479523466) (lf 14228185172) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 11543429164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 139646433263692) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2089087) (lf 1130514568956166192) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 139647305891940) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569931) (lf 138000118751274) (lf 14698569931) (lf 14698569931)) (node (lf 3178785) (lf 6125039683181291503624) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 116554944118808) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866551) (lf 139653681234026) (lf 140200551866551) (lf 140200551866551)) (node (lf 65428391780423) (lf 1130488178797658132) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490125) (lf 7231862348601457147924) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 128652189450264) (lf 972888582535184458) (lf 9463472261)) (node (lf 100067236438150) (lf 12482723880) (lf 100067236438150) (lf 100067236438150)) (node (lf 972891882010476680) (lf 1008911876090331200) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2056371) (lf 1103486373316771876) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 15704342535) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 8043618180232095678508) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1008922872817385556) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 138003206307928) (lf 3252619) (lf 3252619))) (node (node (lf 10134634630) (lf 94563100622872) (lf 10134634630) (lf 10134634630)) (node (lf 12886417590) (lf 12885721152) (lf 12886417590) (lf 12886417590)) (node (lf 15101305051) (lf 1103475376321282056) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 981884780365316150) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962027) (lf 1130514567077117972) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359067) (lf 6125039690877872898070) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1144016568389681192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478159274122) (lf 9371927879724791709760) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800631) (lf 134702523793446) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 100064887242806) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 94566053675052) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 8053899350) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 1130534361507938372) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 835608) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1103500665089097736) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938193) (lf 10469687324) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570617411) (lf 1008906380142968886) (lf 5570617411) (lf 5570617411)) (node (lf 1941677) (lf 101165137092630) (lf 1941677) (lf 1941677)) (node (lf 3506533) (lf 828755800259641370) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 828759099465662500) (lf 548899)) (node (lf 12013854883) (lf 8043735265026314502172) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 102261292892218) (lf 1630279) (lf 1630279)) (node (lf 1958097) (lf 1130517866014703642) (lf 1958097) (lf 1958097))) (node (node (lf 1155085) (lf 12214255627) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 123152013983784) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448523) (lf 139646433149004) (lf 14027448523) (lf 14027448523)) (node (lf 893021) (lf 1130512369530224682) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1144008871808794668) (lf 12550824099) (lf 12550824099)) (node (lf 15034163412) (lf 1053965466160939104) (lf 15034163412) (lf 15034163412)) (node (lf 3490073) (lf 7674512142180183867400) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521691) (lf 1053947873035026456) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 15033221216) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 1103489670241091596) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 828744804740546580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3383707) (lf 936849888703545382) (lf 1597603)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 1008908577824047162) (lf 14564253833) (lf 14564253833)) (node (lf 111830139851395718072385586) (lf 1130517866417356832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647185) (lf 704523) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 11543560236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712335) (lf 139646433427532) (lf 1712335) (lf 1712335)) (node (lf 1720444884832141374) (lf 1130534360165761072) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 116558232961156) (lf 774704900767711256) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669479) (lf 119859250413626) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1103463281693196296) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 828752500516749320) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 1144030862041055256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1144019871287689398) (lf 8043618185729653817398) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925227) (lf 738671711003901972) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 6494001592850987663380) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 704552) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 105561169952832) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 1130512369127571492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837190414745734) (lf 1106040) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449600047) (lf 9371783753541599313964) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 116556286443604) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3350935) (lf 1130512370872401982) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 94564711235608) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886417590) (lf 139650862661696) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 134702523547656) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 8781623031379431981064) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 1008892084880736284) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 100063611813942) (lf 106115557171361) (lf 106115557171361)) (node (lf 9224444023324234301610) (lf 972858891627593748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490139) (lf 7231862349700968775702) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666164741) (lf 1138728) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431523) (lf 123151745384488) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710789) (lf 1053947873035321408) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114783927) (lf 1130507971215212582) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715081) (lf 981886979388424203) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 954857685714108460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 1008926170010091610) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 1130534361642156102) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 837769590141796376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 14228062292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098144) (lf 1103463281961631756) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211583) (lf 828744804203675660) (lf 3211583) (lf 3211583))) (node (node (lf 123156108116112) (lf 10469818396) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 1053942375477198902) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324303) (lf 1103492969447112726) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457383) (lf 6125057710773940551712) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 882806693040783396) (lf 1204357)) (node (lf 1351717) (lf 9371900838335818137628) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1144016568389828666) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1941681) (lf 1103472079396962336) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 128649974825000) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 119854821228620) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 134702523875376) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 9328951382) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680279) (lf 116560447045686) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388745191374922) (lf 128650914381924) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3277083) (lf 6493929528659879837704) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875817996) (lf 5771984920) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96114251522628260181950494) (lf 835684) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 1103496267310956556) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 6051252713483388846100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 972878685991010346) (lf 1409359877)) (node (lf 56628540203047) (lf 981879282806915112) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027366537) (lf 1144016568390025274) (lf 14027366537) (lf 14027366537)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 7084369473998944649260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712273) (lf 116555078352980) (lf 1712273) (lf 1712273)) (node (lf 17114783935) (lf 134703463465030) (lf 17114783935) (lf 17114783935))) (node (node (lf 30238650343447) (lf 85769960259608) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 128655343566906) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 1103466580228128776) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 8781388844198808289288) (lf 3260711) (lf 3260711))) (node (node (lf 6936696433977169445004) (lf 6845808664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 837769594302578742) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 1103475377126588436) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 972878684514615316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 835624) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 1130517866685792292) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8265006130714777223212) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 119854821228630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 1130522266477199422) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 12482723864) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 15033172044) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603739) (lf 1103489669972656136) (lf 17114603739) (lf 17114603739)) (node (lf 3211569) (lf 6051198665889813790732) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293661) (lf 774704902915325980) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118368) (lf 1008906378532274230) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742821) (lf 1130491477466808342) (lf 7315742821) (lf 7315742821)) (node (lf 3408225) (lf 972878684648833046) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061023700435124228) (lf 6845431819) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 116554004594728) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 116554004594764) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307144792) (lf 1103492970520854566) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14027071633) (lf 102263910350906) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 94566053756972) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348821) (lf 1053962166686482522) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 1130534361910591562) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 864793387331960856) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 819286) (lf 12953559227) (lf 12953559227)) (node (lf 15101305049) (lf 1103469879031496716) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 819740902141902876) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9371999931821271629878) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538449985582) (lf 1130491477735243802) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457387) (lf 6494001599448057430048) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p40585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee41808eb7077e443406580c505161a7c347868d01ea03c4077846b1e0638ec1f28d731dfe44b41978065011a3a24163825722314566250856ca2af208c3ca51558e36454e41286faa2a31a4434582dd07a60ee205dc0bb1da5453e39781e6a29b1a4434583b901ae0efc24481e50186446c39751418d221a3c048818aa22f445c0ca808f1b4d4446327864300de01c41a491108177116474e86910d1602ec012802700da031c06890ff1ae60ee48a18e1d079e38ec88b86d31d6d02ee348868b2282450c05d8eb7079e0ee28a1c6910d160f441dc40bb88b23a7405d828d1cc60a3c6d38059011e0b148a086910d1e38ec896914d1ae61b4c0c880a9221a062c18d8331065e38746fe8e890216081c8a146d3858a1a4434583bd07720cc419783bf1bfa3a240ad86d2a29b01648a2c0ef0105450605d84591d3a1a4434580c9019a0b0c17382dd1d123adc146828f1cc6369c02c80a9032245041db83bf07a238ec8a2914b8da605840ad8dd91bfa4526087814c8da7095c074912d03ca1cd4369876305f1450606480cd08b23a7405d82dd1d6e0a34731828f1b4e016405482e71d12081c161831b066245046fe514780d2090439c86c70dc20394896914302b6001403d514180b208ac01990ff1c3a07440859141036a38ec8a19145810635ca8a1c06902b6095c0a282410e271c4c401873ea283387408581d100d21a7c34e8dd90386424c6b98157007e095c072913f828a01ec89ec70d2277208c37051318e6228fe4128706817744c476983cf1d6e02ec348868b0442398c1298e89147e44e619783bca2631a4434583b9147f02ec17382dd1d123adc12982211cc528e671d887187a23b4a436c837101521ae1e78ed288b31a44346822d812608b2204c095213109a636a874081771a345238691147221c42048e9d04ce09a455a85df0b2a21ac436886f0d1e28fc3458a4b01760e3489883b707720c6c06482e705ba3a2475b82410e7a1b3c37e84590186037c0728da71ae644de027808288b31a0422c86b90b8244d641c913390561fea898ced3077e1a345238691147221c42048e9d04ce21ac437868f147e02ec1e883cf1c763adc074911f091211642358efea25f0cc40a651218e82030c36a87009e0b1a44347912088131a44346822d85c60a1205dd12d1c7602ec70e81d11bfa04ac7694221845a008411a412b8d221a2c19883d1076d02ee8968e3b017602e40598ab50d221a3c048818b031e06940c881a7003e00cc08281171bb2369c6fe804501361bb437786f10d8e1b2c36786c50ebe1c24897822f1cc60884093812b003205640ab84091e0a35cc2218eeea25f44b471d80bd01661a44345912507720efc1e982f31d6d44b6348868f0396073470e8dfd225702448905129817a02ec893c20704814496347868b224703542b6476b8ed637f2890c117031d447e179911d81861d7488dc8230df14466347868d01da0bcc3ae86c70df2030c245848d2225445e0c88193032a37646d3911580ae02a2889cef721623bfa888c6910d1603441de510f8d221a2c1de510d8d221a2c885c0c9077944261f283b8a20f198c35a906ba0d64152882c023006e08aa881c6b50dbf20d436f8827904e1a62880c0f7010543fe348868f21fb02440c750fb894a15b2836c66320d91dae1988ed28dbb1b743b550f9842e086432b467d89be1f1433e86db8db6207a87bc65f0d5943d62a281db0aed43ce3329054a1e3198c86f50dba1b61db236cc8190db21e141e150ef85de0f0a876c6c70f6212ba875c4ab0c4943a684d8038a1cf19bc35b50e5878a0c9c871c7810ecf20dc3b350e18bd61ab286fc6830d6d203e0a183268f9f203c31b47298e521f0640d87c08e4b1f3c41b87248e2f1b6c38b47718fae1f943b847bd8f7a437641b87cea1b720dc40a50d983e2163a3e3c8370f8d435e348837706f20c5c14150d58b42195a869c30705fe035a868c6130d59168601980350b41433e33a8507219b050c27d50cb870e1ab2864c2e30501431e1708282a18b103400c878b10461b12861d0550aea1f8640c881b0fc14306108820f215142fe1bb90a90126083c1718282a17b083c1528280a17712942b250b9874a0dda85bc06d216b03e404150b3822604c2845c3f9211542c604a849f07f211ba857c131006608c2856c2f521571ce4411875c86f71a441c0837aa1531a441bd50a7819615923bac8230ee942961c286aca147032c0fb400180120014000848d09ea106c0a3879b2143200c389509f819e034c01c509d8d321fac40d882ca13708441098656a133128423750978952035a84ac49b0ac9424e07b909180da020a847c10f02654236345868d0d22311a845c095093e119a2c0c5810d5942260fb85830d59421604a83f32109421e2c4849b0ad1421624b8466a1071a641e1882910561e0a840c6690a2219f283fc53d0d0e115c2f0907d8a3e1a643e7907b906e209a83cc2e50509171634385e108ae171283bc6590cf6169483ac8170fd320ac3f450738d321d64404882ea0e31a1c29e84570a4941be29c8520896b12d425e80d6a0db19ec35a906b902a41a641b8834a0cf196433385090cf9419608f8188a0c71964334867ca0c3133c2688038a0bf1a24186838f06c1417610a82e104a1416e29c90598d0e132428f50578476096a82ac6590cf1) (ReplayFast.packedGroup 6 0x21605d82cb0da61a4434591e3010a463c037833102560edc1de83bf019a03541718e67029a22447018e23039647a434f869d0d1e1a343458035021e11bc6de81c31d02064c2df886701861be436385690e5e15bc0f4518f8da602148f1869b0d1e1a2c6f391dd039a45dc71140858d221a3404280890116380c8c78e66a3c703640728d4d00da478a8eec6d31bce019c05d91e905961a3c34580c30df21bf436386cf0e5e1c448ee8e232246450a8eed1eb23ba019c348868f0d16051418d83b7077e07ac8f9c56f0acd47c62df8e80a3df0c6c1db83bf05f147b60ad81e4a3d7056c0aa8d4d1b7a01b402880830196466a8f4c68f0d1a124c24a8e81216239f28f3c69b0d1e1a2c8bb51e580ce030c8c4814aa3c7039406f8d4d226e361a8eec105021647728f0c0ed01851db641b876ca3bf03fc2c681fca3bb43fc70151db8d1e1a348ecc09508d5475e07480e51a89475604780ac8ebf116487f81111b8245040c882cb228e362c022809b0ebe1bba8e9c1cd03a237fa8e8c74d0ebf1d7c17a51cf851a36128e6c03f00f5472e348868b0c9e190c8a183490779472674085b11de1471e41286eea23b447417a51c58636449a8e1c68f0d1a380c70a85b12162384a83dc6370d3241ec40551c18df21d2c061817504e146fe36f86b6a37b196436f90f0a37746c4779486d8c6e21b43f351b980b202a28dbc8250e99461e8c3873ca36b07c41f251b380d2467a8d8c4a5233542b67408d69233e039485651af83960654061809d235b1be441186eca33b1a7c34e804f00a2071a3cac03d0daa01fc12186e1002e1b1c3ca841ca2d3125c8ce47398926125477846d78f3e030c36b87028dab1ce43a086c70daa1b843ce9168a3571bf406151a981861be437e86c70d9e1b843cc9169a2d201fa8d3c8130f3146961538284a3471d043ed879ca34301a40358e7ca33f081c121519d811e1a3c346846aa3371a3c345856ca31f43fc171910980660a22782c2e305113a868a38e269123024478246d38da6457422c918f1d22463c173869f0d221a2c8848ea101761b4c8c7915d05ce1a4434583b9077a0cf44488d92a32f01ec0028144a32b03b4247917c912337c414782d1011601c48ca81d1112129ae535848f1ad9224603380df051e0efc168808b1122465c06b9199891245f28cbc69b01fe1892448c68d012a22442df8ec4a32b0efc0388e0d21fe450400f8033032207b4041822b1c9a037c023915f01360bcc377875f904a1d7a750d18f1d41464e0288082a323025424b80d6a31f0b9c348868b227146168c280c2a31b204c388518b80e2020a8c4c711230f204c37e51858dfe460e85081448da70b9c3699181841a45fe038824a94d70b2c535917d81861c0417b87658daa1d928bbd0870c4945a6004841ca2cf02240458e0694d703b40728d6c8da70b9c04786d300e202ec34f869b0d221a2c15c83b9077a0efc197833d14d60f9406b914722ce45a47488df11d42383416881d1011212240478067223e03948bb8d58a2f7381c0e88de8a2d33a848b48e4ca2f3023c0da9114a2d30a34748470d90461c328b3c68b05ce1a441de832f22d2013c8b35177809e02b28bac0670082038c0ad917380f6446e061911b0dc145c61738071065e09228b7c8030e3d45a617380710d221a2c1de832f14d6020c8b3ce4d22bf3a8412c8d5894d71a7c348868b01e24422525c62501ea02b2522c6910d16099453785f314d521ae346868b148e292c2f98a448da71a44346916681771a7c34d86910d1a02ec8af808f0da64464173886b0572459e10a8288a25b1a4434583cf065e0eda88cc6d31cc6457c88c8e89225a09548b4512d8da6398c744820100d202ec145869f0d361a443459167016602f48968e3b22a23adc15c82e3077a0ee48b6c31b077e45928b5d0ab05e5459e3698e631d120804034915f011e446405d86910d16459c75b82dd05423a7404582cd22d60ef41dc831b079e090439e881322221bf406b8489018545ae8af91671d6e454471d911901c645a66b9804f2121459e3698e631d1208048af808f01760a2c34f869b0d221a3417782b905c60a2401990ff1c3a02248b3914b01d238ec8a18ed2a2cf1a44171868d22be023c14480292232122406b514b858e01a4348868b0186447c37e83bf0d9e0edc39e831b048144ee1df831b076d1b4e8af86d30322016488c8a39811e02aa438d13b0e711dae0e881448da721c418d915f01760abc75b876b1ae6039403286d31c760a9c74e82c522321a443458a39077207d417381b51d12376412b9127007e1ce436386e100f63b4c0ab83311bf928e63698a38a28f069c8a048718da638ec348868b10e20eda3b5c6d31c76457c02c90928da71b4c068876b22ce35ca3b5d15f01760a9c74e86d305ce3a2406882af1d6e0b14348868b0ed60edc1df914a8ed7457c05d82af1d6e095c1538e9d040e0b1418d91470ed5459e8af80592232020a8b2c2f3215609028b1c8230e711b4e0eb915f01760abc75b82a71d3a016488c869f0d221a2c1dc83e50da642446b9486b85ba1a44345886b07714586412871aa2bf02ec8ae82dd0d221a2c1dc80bb10d6457634f869b0d221a3415e82c101260b8c8ad511981761a7c34d86910d1a1a2c06280c907720c0488c82bd0582456e1078288a23302ec348868b0192)) (q (ReplayFast.packedGroup 6 0x466634c8817105620a23a3c8090e8d388671091cf0d161a348cc8399175d063600f804f039206328a4c06f229119f632c84c70a1e14ec33e46db8db61f128e9c7e10aed473e34691ce9c431a3471091cf8d222cfa8ccc68d165138863468e211651463e331867a810b0214735518390721f4641587d09c43460c34090e7107220ac3b78e20949736bc1e88dff02aa05846ed8d4100a6292a8c1c68d0d162eba8bdc81b10311c0638080c2a2f3383c4488df2a2d745448ae514b8976163a89dcdf12273224470647cb8f961f9441e47bf90561efa846c68d14c12f1e1df868d0d222f1c89c908c98f7380c707864f0c861a343488ddb069a0c845e38bbc97ff0f3c7064bc78d161a345e3838f073231ea5e3c68b0d1a2ffc1c98bc6a2730e545de46b78cda1ada892c0910d1a1a44143910f806643fa886c26107b6451c4228d8f0522391a875c0910d1e1a4401e803f1b2a372c08881ad03193886186839906c5379e07891789b67056c0ab8db3228e35e24e7c837106a43c2383c707104a1b8a095c12b146d1b2e70385bf1c2904ae17789cf0da604ac73982571ab20bbc3654dbd80a644324e7c2eb0d161a3425486109283127406b4937858a0b1c733486f895215a2095c2ef025602141758941228617c41c68a3710de24dc4e7832f1a5a379c7118a6b1a9a056c8924a6b80a244324e7c12b05de0214175910e926f0bac4a091430d161a4489c869f0d3a070c6f38e231c0636f40aa8193126d2506345869106620ef2437c2ef010a0bac345869121fe0ef4019801f065e44346a6822b04b238fa11ac11121fd04ae11a8a6b02560bac8a1845905de1a7c34e863b0c9a443400f804f00a2014c02a8e2121fe44bc0e284f101d221bc4e7916704a625024e7cdb902aa378a4a0c45921d6273c51e81251b8121be4a0825310dd4436036868b0d1a020c4aac0cb0c2121be348894b0d1e2554029919d1c0205c449b423594d604ac175914308b21a7c34e91d7046a007c87f9167225e4434875825723ee351469e805900ba071469a8d390336055449b423590de08d4897c06f225d08d622c886f21fe459c09582eb2286475c535910d21d608d48fb51298d161a348cc8610a24b1a04345895b20da2562886cd511c4a37a412b815b128143ae175868b0d1a081c875914a90df00cc09582eb2286475c53582c700d21a2c346869107720efc11591f710de447c875c4890c2129ae09582eb22860b1c22c869f0d3a1a3c345869101661d7c1de83b906360cc41df8a45012243fc0c58033004e007c08881c9045645148fb916b225104ae363812b00da29ac87f801f22020bbc363812b14d643fc01a80910d1e224452380bb08b21a6c346875f0b7e2c142378e43892e1892582ce35039a37e2535c06d14d6007c8ce8b05225e2912582c3d101ee07d2535c06d14d5292e0368a4a94d7424c5228a4b866244340414a478d1a2ae2095c6c70d1e1a34348812b160a291c569825723ee05d46a08947a1fe21ae019801f045d04ae36380bb0256251c52290ff0066007c11591f710d529168e98ddb0396377a4a3c68f0d161a44198912307791d7e71281cb039a381c4488de882571b1c05c80b3017611640959143019a03544a3917b1aa2095c3af49478b7e251c12b886a928f1a3c3468d3d1ad207442378d41006a43fa363c2ef0d8d1cfe8c180690dfe1cfc06185f9048d251606191530e991d2e411874a908b390c8e78d8a8d9f1a6c87546c78d8e1b2e34d844b0c491b1e52280bb010a47ac36386cb092612548c746cb817602148f58a450d8e03a403482cb108a354404580c3153e1bec37e86cb0d9e1d3439e894514960a3c69a808f128d292e03480bb0596022c06186fd0d9e1cf437d86cb0e9a081c348868b04da16fc8c785b1048e0c6c8be83bf076d251e8fb869b00b2292a4a2c207011601a416586910d160a2c8ae826d0b7e35a48c791690b6229ac89d8246908b1a44346809305c60a14144828b22ba0a9c01981ff23ee43fc8a580891a811b1e07486910d1a095c363809305c60a14144915d005200cc01b90ff128a481c044884502b6376a4a2c68f0d1a1224247849308de3be407a80d68d8f095c346868b224a1b1c244849323b637e40ad89470bee25128cac68f0d1a3a648588e96a24b022c422815b1bd11b1e12b80e900d20b2c346868b01861be437e86c70d9e1b8439e8a9f1bd2056c03d8947128a001c2f98242953f01a416580c30dfa1b3c39e86f90d8e1d748f74a45810a01a405d82cb0d1e1a348ca912523ae351412b92051c6a42c471984950b6221fc54f92071c4a291488e520580d20b2c046849301861be437e86c70d9e1d7439e92051c4a481e04982e30d221a341428289051607fc8a5520580d20b2c8f7c6910d1647bc8935203840e16c4123520180d2449c12285b11d2d47fe409873ca24b44948a151fd9bd237046a891fb82ae05128fcc0e501be34d28fbc25304ae3522721c295051e390a8cac06d232a0f4407b81f5010647d68ce801f21fd4656036806905961a443458e210106032407780fb077245746c08e37077e11640439195051e3892710c69f0d3a007c027805300a243fc8ae8d81038a38846d98dff03320a5412989cea3d70cc48e651e38e66477640986e4a39b01bc0a8518f8d1e1a346b490b11ac9219e03482572399) (q (ReplayFast.packedGroup 6 0x3b02950c68b0d224a7673b929d07714a7e18d83bca50b0254347868d092e0404942846ea53b0f3c7394ee181763b8294dc69b0c494a660328e891d6e3bbc12b9297808601fa94ac03d013d4a1e07180e5250e38d2949ceff0d161a449494a9f84ae2a7a949d1c918854a4625191daa497095c925528f891601941f6841ca51b019420e524ba496449a6c7c0e501b6363a93ed27d01854a2e12b9250a513434c1e79110a50f454475752818d1a1a44049828900521a7c34d868d0d22024c142828901ae083c940511583fe081c1258e809b3b064406580cf032606546e791151b394a1601580d6a5070a34095528181ea0b0293fc69101261a341728289006e1a3c251846ea4fb1bf48ee807ea4f737f4770810b06be05f293cd12d1d2149de8dc8e90a4eb38ec770911706be0a2c0be801304d51c0e38180c2a4e748e493951138d1e1a3488952739d260b44770527182ae01f2937c06502b6051a936c24f06120c6c1df839aa4d70efc18452698042092a933c18b24cb1b2c70e52638b7e1182930c38f03c948e61679238a4bf0c6c124525da3e612c292dd1dd0f69116e167835f002a005c0be845b04e146a603291a89b57056c6d547398e723bdc2488efea4b31be40615257a4760b247495255a2ce381c1039250a4a7494c16a82d71ced494e74482d31dc149468908242a49f1a343488c40a49b204c70d524ba1560be2406c82b101a18da924c20706be0a2c13552478ade12c2922c7b109592fae347868b0d222fac1c78395186931be347868b0d222f146378399180d490e0328255008201ea920c30307c11d868ee8760a47f056c0718257058e1d0291ece9d242a398a91dc2cf058a3a9291cc2d71d3948de1e082f8a27f1a2c34686108e8301948cb87db0e8209040098007227d465e03286e90e2a465a8c3d18704892fae347868b0d222fac1c98bb6a46b200c3bd523385160c22918c68b0d220b741de522fa31a1c728a9c0190186454c364522d8fb61d4a915c16102b6371c9148df09c8f1a343488e471d1a456e049915aa42b083c90a522183a60224910522980de043c0a7478f90261e3a913c20f05794896037814e8f3f1dfc3cf5223811e1a3434882a1050948861cd81770efa1f6c39051ada35a030a90fc059054e4876107822aa437209490cc6fb018545561af80c322aa05da90bc03f00ca038c0c9807d0e0e049a8dcc0932169364e0c881952372364a90ac68d0d22024c14e8286a427478c0f25211879e0d32907c32f07c148361069170a41301bc0a6516b80ca036c8b5518f82ae371a8b5c09b00fa457e8ee86f0a21b042c0a24de386be09aa6d7c539099214824a3c08b04d5062e71086e50316443c4a38dae9497206412d87471039251e44880910d3e193c321869b21fe451c013916b069a42d415e82db0495206632c918e83171b944488819128e378c6d780910d1e1a440c581a51b72055c5254947928e1b92846c2f107912066345868d175e20646d74a4787260f0a40cd08d241219648c7881910361e1412c821f0dca22440488e2100ea1a340eb915f21fe451c019920d224a291c1e48b53221a0f6c7464a478dca024410f914721fe00cc523920d8d3e1a6c346869105820afc16c8288a4131a345d6515f8c9e190c1a3915122bd42d63468691241936be372868d14d625c23b7c82b0edd36ae03280e3039a07940a2918d0e651d46401875094d71a7c048868f0d22062c34e90ff0222072404b88911b6636ac0b08dde94971a344b846e59c42423434f86e51c1242d46ff8a4b1a82095c7068e03065e0cd470783e11bb6056c4c54a4b8dca292c6d7869b00da014404180c901f629ac31250b5949636bc85a8d41240b01b40289100a16b1b94704908d04b238045258daf00ba095c7018c7b841a08c2372ca4b1b5e1b94036805121691b966a086e517fe31ea70dc799083931ee3728e210c9e190c3468c7b1bb60d1c1ed8dff02b625c263dc6e5149636bc0878e21211a1a7c34e864f0c8631ec1a28e0307b60954700805d0262071404780f324091b967108c390dca31ec327864306b20d1263dce21066a3832372c6e5187231ec6ed815b1bfe03f42c381fc9a331eec3bf86f698f7383c4c5c68b0d1a1a444c546e58dca30e6345869105ba0ee2372ce1b149636bc8468e0f18721b947018c7b04aa0b4c0878e0100ba04c40c8822104620a2c157829d03fe35f4703916701b600f4136809b18e71d4c3ed86f48dcb019471082db241e4824372807d02be383419a8dda9873386c34e868b0d1a1a4408080fd1c2e37fc2c78573187234641c98c728dcb1b9440987b505b601c45258daf0d3e1a6c18486230c32385c70e848f096215bc2b98dff0496083410a81fb036a0afa904c0e72411483e01e80411afa3804905c0f3055e0c22904c6231c2d46e604780f3055e46e24e6d1511c11265e8bd8784931727344c58393132d292e52583591c19292e710908d0d1a38349058d4112e2292c700920f07b637fc0b19208a41f38241298e03066a376c0ac9209889a386a525d20b1a8238340918a4b2411483610a82e10511482634f9209212642dc1f0520b9c423834846868d12e2055c0b08ddb1bfe0cd41ed8e0304ae3822904c1230d3e1a7431d868d0c9a018402c84f1038e25c45ba812513f1481615780aca3df0b6c12451cf8cf6) (ReplayFast.packedGroup 6 0x3b120b7cd811a5202d42548ee102de0b4424480d501a60224032868b0d1a1a441f685bf188e31042d78c3d0496311432d81ff21e209c48e088350e9e208c41b88130f6220543cc84b10cf2141420d4d818912022405a84a91dc205bc168806502ea030c37c88230f621a3c345925c9a5302d40b784a101aa1a2c3488d291b023b641dc83cf1d89360625480b51dc20354345868d0d2216fc62085b1253934a605a84a91dc205bc16884a10912035404480650d161a440ba80c30dfa204c3cc873d2542081c2d8928f048e4a7c76c416f8952126c34d816f0c4923f616582d51cd505be05a816f237249e4749416f816a12a477084a109120354067808900ca23f46ce8d2902de488c7498e6722a20b5495b875f0dad05be05a8d9502de45440e58d809a5311cc6944d9d8d161a343488e991db20a1418183b89a531a2c34686911836307c2f98c1891fb02d424480d501121a2c348817502e223f40a8816f24463a4c1dc83cf1d2105be05a84a91dc212842448d8b02de361a47ec0b509523b8425084891d323a040b7c2d502dd054601e8473013a1bbc41287b323e502d6347868b02a2038c07380b52376421c8d88e3288d7126c2528ef2816b054407180db01ce34ac04780e5131623f41af80d90d1e1a3405a8d2d08d634a2696c07105b6035a05ac4a1016934ae347868b1b42421c6c04d298d1e1a2c34686910c321fec8438e351c76388c2df92a68ff73be478185bf0ff5262e347868b1c4e421c75948fd8d1e1a2c3bb90871c4a488c6c047779b42488c74d40b582a2039c06d80e5016e02d406c81d30d1a1a4406980d509364af477c8eb31b42488c74d835f0b7e1fec10488250eee49b4536830300f2262a104c71b0e9a1e8c10447fb8d1a1a449538e8482a31a3c34591590d1e1a2c0a8820b891215b20a8c151059e074c04480650d1e1a2c06186fb104a1c6c3a687a304161fec10492ba8ff7082c347868b0b6615b2367c68b0d1a448a2ddc1d301124aaa2d9c4a509523bda105c68f0d16082c2b643ef8e9a1c6c0448015002e0fbc0bb82710a7e16ec83e420b82a20b3c04481d300ca030c37d88250e361d343d185b304121fec03885f106be035424d8ef9222a09ac14586cf01960354038808903a6019406186ff10061dec936420986be0b3c0e980890d021a2c34686910a3a146c22d85bf08be09c4481826f188e17a400982030416082414586b102ee064404c907b1a5234ac02c80b08ff716cc2f8841702a20b3c04481d300ca030c37e88130e7a1e6437d88250f461d3438d835f0d221fec74092932392081c928824711fa23fc1358257072a0a2c7578ec518160f6c8698e35251a367400a81768ff70d7c16781d301121a0434686910a3a146c22d85bf08be09c4620826f0bd2081c10582090b5e34b483d45b38d161a342d987fb1dfe12a4891c2e90c211fee347868b22464afa2d9d2c302a20b3c04481d300ca030c37e88130e7a1bec412874d06be1a04345869125823a04757820704ae09c4135919f0bc6165c2e085b30ff620ac41c86b314dd4b0e0a882cf0112074c03280c30df2208c3d8868f0d164b0c16d92bf1dfe12a430b8569248e3be295fc07102a20b3c04481d300ca030c37d88250e9a1be441187b106be1a3c345868d0d224afc8f9845708e649a4481826f0ada0a2c06584a9015a369a961d2c10c323bfa960c151059e02240e9806501861bec412874d0df2208c3d8835f257e1a3c34591f308ae09c42b6820709523a2295fc68f0d1615b495ec49b09523c0a8f9c68f0d1647cc256415182a246963478e638d1645620a8d2af234a398c16b81d30112019406186f910461ec40a88e3fa3721a3c345919b0936497474d41519cc60b5c0e992b902de054471f52bba1f63bc271fc1d3011238fc945c68f0d1643ec73e4e3f85ae0194061868f0d16448c049868f0d161a343488285051643ec37c88230eba0b5c755825705e9054604982d70112074c03280c30dfa204c39e868d0d22105c71f8e8123923abc12b8243048a07fc18d8321051237e406881509c7f022403280c30d1e1a2c22a8e6b2246361604986f910461b84032868d0d220a241078e3f0082096403f44558126019406186fd10261e64347868b0d1a1a442d8928f0ada035424d82891d6607fc945416f8126022403280c30d1a1a4416c921524460a14144828b03fe05bc8d88ef10df6209436486f910461bb404480651cae3664020845482df022403280c30df6209436486f910461bb46c2804125763a046c383ed02dd4aee03285b104aa49426c2c6fb104a1b2437c88230dda02240328e5b1b0a0fb401e816f82de026a95cc2d70112074c03280c30dfa204c3cc868f0d163a6473392b721f63a5a95bc68f0d1616c49478e9b256b126c2b64e63a55e398c8d2d1b10e71398e74e8093216a3a241c6925303a6022403280c30df2208c370923d1d6e095c04980650d1e1a2c346869100fe00f4020856d1b4e398c06a91a4a47b1bf4409873d1d3a024c85a8e89071a494c032868d0d2248f416c825504020a24120802900660c6c190814d1bf94ace1908740a5630b9430852af8d1e1a2c956c4a90ad94aae08592a986424792953c5b11881488e16c922288ab4a5404d845502df05bc00c5285a50a454471b52a5892e11aa042c0851ce54a8e76b83b9079e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c47a868b186a019412b9127233e0c6c777814d24f536166828d291c5a0224032815324a6030c37c88230dc23b046c28edb1dae39dc12b8427252e3b526c2cd05251634a4716808900ca054c92980c30df2208c3ae8ec1016a1a3c34582571cd6024c6c28e3f152a3bbe347868d0d2217cc618839305f138fe76082570112019406186f910461b8471f807e9cd734140a98e9d232a114495c4d858126030c37c88230eba1a343488ef324a20c6c0ff8beb050e0a2c1794d059a5238b4044806502a6494c06186fd10261cf437d88250e9a1c6c37c88230dc23b04056929b1a0a36141af8e771dc2095c2d8919e9b0b02b405a80890d1e1a2c3468691186230d447c817d02f630bc0098109032217cc1358dd925320a2c147805f1b4e03d40544d0582a6494c6948e2d1d820224032868d0d22341473b8e931dc2095c04985b124a207fc143828b2239341669481531c5a0224032925301863b046828e67233603546c24d05816a34a40a98e2d0112019492980c30dfa204c39e86f910461d74760868d0d22095c6828093223a0be41458beb050e0c6c0ff82409a0b105c347868b0d223a7490085b1185e0e646824e2d83a6072c6c041539c5a185c7608d29016a1a3c3488e8502a63b6a716c6171d8234a434686911d0a3a6c76d82d301260b94144828503a607fc1458e2c9c8f1b4c7358eb70d3e1a3c34d868d0d2216c46818c2f1522095472382610b7e09947578b0322d20af2723ce8d05c6391a760c0ad1a523acc24d919a82a7095c0a9408584ae021271fc08900ca030c37d88250e3602d401d8005000e00f40bc8e2d1b4e064414580b09c5b022403280c30dfa204c39e80b504ae447c120831b17d5364e25486ce9a5312ac056869b255e1892622c4a90c4923f692988fd223124de06a80cf0d1a1a44144828503fe0a2c8b2445b926e0b34735415386be29a2056c0ad05b6054c244913f23623bba0a9c0ad05b6054c22d81d3188a34a222dc45b02a611ac8cd445b8d1e1a2c2b6845b015a054c8dc80b50112019425480bb0936128474d8ef905a2030c6f98d2b0df5116e8cd80ad2372022403284a924e6030c37d88250f46054c05680b50112364c24d84a1257a37cc77c4153a33602b416d91b90d161a440a9838d22a20ef48968d2906360cf422d8e3f017602240328e9105a2030c37e88130e2237c4886815b1c5938fe2538ec088b7054c056868b05b61a441de833d07720efc1c691511a5202d404480650d1e12a405d84a108b60b4406186f90df6208c412872f0f46159c2b78df31c6a37e40ad81ea9be70fb4931445b815a44b493b415382a6116c0e98df288b7054c22d8df3894a3b5a22dc0ad23721864939808900ca030c0a980b50d1e1a2c346869108b6361c1af8c31186a17cc6174d87894a3a5a0a9c0ad1b0e074c0e881531be5361e05691b90c3249cc05a808900ca030c37d88250f4638fc77084a11db20fb46c34e3f815a46e430c92730112019406186ff10061dec37d88250e9a1c6c06582db00e202d46c9835f02fa004c135828b24d9364e37c88230f6238fa0a9cebb00e20cd48f7803302a502b673e8d93015a1a4416e868b07720f3c8d88ec0a2231a2c16e869107720f3c8a88e2c9b2702b434582dd0d220ee41e791511b26072c7164d938c3202b405d869105ba1a2c1dc83cf1ce61a2c05682dd0d220ef418d83b9079e0efc8a8808900ca0b542d880c31de61be412a88231c5a3934397922b1b260792779d18701853b961669126815b02b477286231db53b96347868b04163b92777c68f09121a348ec87389dcb02b48cd80b50d1e1a2c3468691019e035424d84a1257a11ac7428ef90b62340c6178d050b7e0e4c95c8c6b06060a12056c0ad1cfb12248cd40ad815a39dc347868b0ada02d404484a50952128476b8ee11db216c41f6928f1b0e396e3cb8d2b904a1e8a056c0ad091a123c2458619222502b6347868b015a15b2236c09305b2035a056c1d3016a022403284a50952128492980c30df21bec41188250f621e8c0568e7d1d023a241f6846d23e502b604481d300ca030c37d88250f461d3438d86f910461b8425484a50942034c05a8e5b1de202b4695845c9cb702240e9806501861bec412871b016a1a3c3488e5b06be05f46178105021616c40a78dfc9cb702240e9806501861bf44098799247a4ae42d8921523524a3c12a8e5a9caf0c1406b4d9981fa07da6c3d26308ba3a4c23992231b29116e37d88250e9a1c6c0e98089222648f422d86fb104a1e8c38d81d30912032c06780b50112444c91e845d06be11c4239817b1dde369c0c8805b015502b616980cb019e022423884731dca3664911805b1d2e49240564d2b83a60224032800908b601fc74b8255242a395a236d26308e6399c9118d8682df00d423640b58d161a4405a816f01b2038c07280db01ce36044c58d2b05ba45441dc808f1c6e0f3c24d85ae9d93185c7704d9d818646240a3416f8d1e1a2c0b7856c9b031a3c3458edb210e38ba694c16d0d161a440e58a451c5e0cf41de4c4785ba4a12622c68f0d16421c8a88eda906b1a3c3468679812a11ba2d7d11101ad05be34d849b0952189434580d50d2202d425292a30952126c34d86250d16035434880b5093605bc76d83b9079e3b220b7c4a909361a6c31280b5094234a40b78ed9225a) (q (ReplayFast.packedGroup 6 0x208c409872f0e2207940a28dde8e7b16bc0a8838d010a382470a8e030e7a124c2458ec91c2d1cf612b80851c2a02340a880650d161a4406192070dfa3414703881305d61cf48e283bc8b5f0544042864f0c861a2c34882dd07720ef41e7913906910546042868f0d1a1a440a88e0f0122063c01a8d29010a05440c585af1cee46e474985bf1b263b82433c0650dfa204c388925f028916be046808502a245e4707868f0d2202440c781111b96055c8a081910b5e363c8758ea510ce1b8c41286ef152a07347178d81228e3654239809c952b16bc0a88ea5010a45e4707868f0d2202440c781111b96055c6c788670dc2208c37c82c7011a0194345820a8d974a44347868b0ada1a6c72141518d1e398c0a8416f82de063a22ac68d0d1e42c40428065094649fc41a803507e643fc7088e091c26380c8b3804301ca095c03f86e110461be4061848d0c2e385a0a8c08503164abc0a891b91a0a224463792af02a246e4682868f0d2202440c781110b5e363c448923900ca1a2c22a8df91b9e3a6401f81570116082c03286ca88ab4abc0a891b91a0a1a3c3488091031e04442d78d8f112248e4032868b011a1154105c20b01851156042818b237230d403286f910461b8422a85bf1c4e370222ac6f910461b840328e271bb105460a8868f0d1611544488a9503aa43ec6fa4a95a55e494c2d7815117d6115604291b11c25054695785af010a062c22a91b91a0a22446c7873f18de341434786910122063c08888912472105c39c806502a23a646fc8dcf011600fc0ab80c30d971be441186e100f90546347868b0ada48e4032808d01861be4411872f0dc202140c58891186a1a3c3488091031e04448a0819109361b2c71b81510b7e36cc54a8e1d8782079261acc351bf91cfe7578e8d0b7e3ada22ad2af0b5e494c22a919b0e7e1b2a5f5c68f0d2202440c78111020a00cc4488d8f0d1615b4346869101aa0a245f54455882e1ce4042868f0d161a6c70e8d051c2a380c22a81cf22ee37fa22ac08d010a382407284549b1f038c0728ea11b1d368634786910122063c08888911d1a37046f48da11ccd38fe91d92571d1938de54880651b8237a4713c03f24e136860ab88668b670efc0fe45af810a062c347868d0d2218642d98e0f1dc202440c780350b5e16fc694d0991db116be2d985af05b23a4a2d9c5b3233529a634f869d0d1e1a445344d05810a499a2d9c5b30d95340e04591e4930b37a46d58e248d970354067808503161a3c346869109364af42508e171df2063c2df803305123a6a2d9c6cb01aa033c042818b0b6646c425089850b7e3bc25f5c489010a062c0328d030116030c37e88130e2234142df8e811bf22fac6e74d0580ca37f46ec8beb1d11340e24480d5019e019403a86d71cce37a40468321018646248fe46cb81aa034c06786190d1e1a44365818f0066092c39fc69101aa1a34067868f031e00cc1448111020a2244042818b0c9e190c1a684a10e7e31be0ea8dfd1bf230d62df8de88e7f48e40738489010a062c032873f0f2a022c06186fd10261c4461a80650b6237f46ec8beb864247ea39fc0e70912035406780650d1602b477f8e810dae37e46e7820701161cfa54ace3b228e369a39fc32102ae1cfc5fd47959d3a16c473346cb810a062c70e879523721b2a3cac0851c3a0b5c07384890316380c2d887950d9712843654795810a019490a92231c0235f412a879495270b4c7334a69812245040c78027022229a406b4a91810a038c06d80e71c6e36848a38e1694d303cc07e81c89317455c37045af810a1a3c34686911c1e3a4c04885ae930b0214347868d0d22384c2d78e968daf0214347868d0d22385474c85afa212063a05ac0c321da1be2056c065011a1b5c9474085816a021406c80e301ca039c05689851b1e389c759808f0b5e391c2188eaa8b5f0bac24e91430b5d2616056808501c644423bbce771dc21a3c3468ed70b62340a056c08501ca039c071898b016a021407280db01ce02b4311868f0d1a1a447598edb1e061ddc1af8c310b7e2a42056ca69093a186c04280e50d221a3c05a80e7015a26147524a69810a039c06d80e5016a1a3c3488eb31db61ddc4c2c35f14d2021405a868f0d2201e44c24a91a34a3be20a9cbeb18dd021673e8084815b3acc74682e52501021605680b51d82054c68280bb0da60214347868b0d1a2a5454985f3152124de0328257126d34166948d050c2e364c7424d059d823414162868b02a638b63488dd385d60ef418d83b9077e3616032924a9a0b054c1758ec11a52185c3458691077a0c6c1dc83bf00ca1a3474d8093216a11641448e85051607fc12b82c722c923d604a92a482a7054c05687a38d1e1a2c95a929a88d7126c74d41539a5238b404480651d8202b40a991b924ae030c37d88250e9a1c6c345868d05d21e8c47a846b1db523d669480b501121a3c348835f11f205f40bd801302120644135828b051e0a3430b8dd31b42397c367805d019602a23d1c2e923721a2c3468e9b08d7127430841539a5238b476080b501120194347868d02a6494c06186f90df61bf4411882510261d7438d87a30e7a34146c2846b1db63b5c77090b11db2498c1f584271da911ae05a8d2908d6494c347868d0d220d7c61891db11ea30d68f88e8891eb34a47168089016a0d7c0be81050d22) (ReplayFast.packedGroup 6 0x27a05dc68d0d2202ec30c818b03a63b6473b8e931dc246c42df8ed70eee16c40ba8c4081771a3c34590fb06ba18640c580850d1a1a4405d8d5d1db239dc76b8ee100da03e42d885bf04d61dda05dc6430c320d740c5864f02a20d34348835f01763a046fc8eff23920c845dd40bb86ba18640c5864f0c8605441a680bb22ce466c24d835f0d1e1a4422d846b08aa2eda235c68d0d2211ac74485bf178e39cc1ed8c0c88b70d7c347868d0d22116c6188bb70b7e11ac744445b86be1ce48d0845508d63a24742845b1c4511ae1908df51bfa30d42d8924e88ab1a34348845486bb18640c5864f0c8605441a6868f0d163a4c74c8e671bd20c8487d8e9d1a5e1a3c340868b0d1a1a4474b879517762fa45fd8bf706ba147428d86b10b7a16e483d4455977a0fbe22b8bb482a318640c58151233509ae620817114664674041418ba4ca1b920a8c61902a211540a781510c32122405d91670d1e1a0434891b1093646840c58ed91a623a0477882631dfe0d7c2d880c3185e1bec37e882510260fbc70d418b8c32459c0a884552362468424d8489017609ac73b8ed703163b841f685b10186493437e426ba3421224065868f0d1a1a441af846b04d630c42df8e3b01d6030c37d88250e361d3493a817a88d71fec8dd426b86be4684244868d0d2209ac2df82091882209437d80c301d6388c2d88e3284d71224065806f1d1238ec10380eb01861bec412871b0e9a09ac138828b08ae445c0bb8005021246bc6ec8da700ae451222dc0eb2436082222ac0850d1a1a446a68d5d1ad235cc1af85bf23624a9c6b2426784ce05320a7c06f029e099e00f910084c73be40758e3483173b6c0758e2e82df02146a280eb1ad905468b3816f04c6466c0428d511d323a742498e6700d201bc05d868f0d16062c061908702a23a6a131c16f22ce466c7128e991d3a124c73380690176062c06180eb08d5062e74e84931cce01a437e88130f32361c1f68795083905be0428d5101f201bc16f84a901ae00b40a7415181c2362c0279144817702ec16782cd1ced02ee5498e92810b1a2c348815104c6021417383bd067a02ec0b79151148a1284534416f8d9602ee042815101761b4c0b7809105ce01c48a086910d160ee434f83bd065e099a05dc16f02a20214345869105ce0ef419e91b922a229a422d84a9017505be04291b91b263412042c68f0d1a1a440c5809502de062c04a85af04c602cc05e8151010a1a3c345868d0d22380c70484551c0e0b8c1dc83bd05120efc18d8037126e11ba22ac5af010a382470182570d1a1a3c0c590b11c26114413180bf016602f40a8806508aa02ec8e186d5233d115613180b3017a05443458e2c83170544347868d0d221154048818f00663c14347869108aa02440c7801f006622442d78151010a062c95780bb0e7e116c8a3915d025608ac42245f590061c2a22dc263010a062c3af85bf160911562d78263016602f40a8808500ca1a2c34686911c06382412b845501261164171828905160ee41de81ff22d911560428263016602f40a8868b0d2234146e98e0684c70544131845b08aa17d494886d28beb0544131845b08aa1a2c34882e7077a0cf418d83b9077e46e404a868f22a217d48a0818f0e7a29a40c881050946261416880ba8beb098c0a8845b0bee115222dc15101c6039c2fa8c471b1d115613180950d1e1a3434885af08aa063c01a846f01aa122425188fd1529115613185af0d1a1a3c8588151010a01947018e131c12095c1638455017612542d8925510fe481a131c151010a062c347868b0d22116c8dc82e707720ef41df831b067a098c54892870bea02448a0818f1b1e064408291510c3626142df80ba84c7054422d868b0d220b9c1de833d065e0ee48dc80710d3e1b5c37c80912282098c369826787ca07b484b42638d1e1a4437c8091031e04148a0819102a21a2c1de831b07720efc042818b22a229ac4c2826704c60c0c4a546f98d22054434583b9010a062c6828e07058a099c1318e0909524a24181888a8daf054422d868b0d220b9c1de832f077201c4032869f0d1e1be40489141031e08d4082873d07ca07b406b84890e22030c045808d0dad1c460a8868b0d220b9c1de832f0636019437e88130e22219c8c7814490cf0544345869105ce0ef4197808522751cf634786910122063c0828033228206440a8868b05ce0ef419e831b07720efc8dc807100ca45445348a6b130a032c244808b229a030c4338dde8df3054422d85f78d161a4417383bd065e0214706445b82a2193c321845b0bea22446c78c3924620f3c1a445f581ca038c0a88085139a37fa22dc1510d1e193c321868b0d1a1a442fa82c307720ef41df831b0bee02444489141031e472c1a48191006604141e7828908b626122fbc69102a21a2c16183b9010a380c1638bff1c1117d60a8868f0d1a1a4439e8091031e00cc78286f90b5e0544042818b00ca01d4345869117d602ec39f8495092647a42fa85f7232a095c537826521592fae37c848902a21a2c3468a9f85d6184237cc73d02a22a5417186f90116023474c46f9810a062c2d781510e7a2a5417182eb0e7e02ec03280c30df2208c3708da10b7e2a7c7404a958d1e1a44048818f020a00cc8a0819111220544032868b0d1a0ee41de91cb05120efc18d8a6b130a022c06186f90dfa))) (q (ReplayFast.packedGroup 6 0x936038824c849f01c4127428981260a22140c09305010a0e0498282850b024c142428781260a1a361c68b0d850dde348837689db197c27645d98d1a176229ac68f0a6902a604780a8815f023c05744f38cbe13ca277c65f09dd13ae32f84ea89e3197c27845d78d1a175a2edc68d0bb5174e34685d286fb1a441be43798d220de21bac69106e91cf60489064831302440c441878122061a39cc07120b902160428d688e3f02146aa471b810a354238cc0851a991c460428d488e1702146a246ff810a34f237ec0851a691bee0428d408df31ccc0f246efa42601ea372c0890212064c0bb46d78b3a00e2369c8090eb11ac612b923683830e1415c41bf83821aac0df426780de099a321c25305e916be3ae82f4884b074c034832122190bde2c4909484d70f0417b40ab811e03c4055426380ae04c2125c58703ed092616482f6846b161c0fc420b80e61092104c5870ad5063e3a8871e831b1f6c3be416f8d560f720a6c77f0f5102ee4118718810705bc762808302de3aea041c0bb112205bc0b6864f0c860d1c710808323721a3c3488091031e009c019824905d20822041c0bb02da193c321889102de0d1c71080830d3e0f740a6416f810602ec04880850d1e1a440b7818f004e007c8808d691aba02348a081a50322451c44880850d1e1a2c6aa8d3d23f234d469c82c900ce0754022818d01361bbc41286fb0b5e421c6b6418d810a0a2c14791251aa105be05d808504c602ec042824b010606348dc8e3f017605bc44880851aaa475c69e8d4503aa0f0411a8d3902aa02144488d3d00ce0234347868b228206440f2873510061bfc105426382de3572125c16f1ad1063605d88910c9e190c1a6869f01060f841a7416f846a0634036869f0d3a45140b7408381060b6c03880bb01221a3c348818f0066092a0a9c0350829030e048846a81071a3c34880bb0122030c0c7801f004e03f4448864f0c860d340428153010635720a9c68f0d2202440c7801f004e03f40b68e211122054c041818b810a35620a9c0fd07b6020c0a980851a9a35a469e8321031505360a6815284133a442df8ed2818702ec448864f0c860d3406190b7031b0144048869f0d3a1a3c348818c82df07248a0414d88ae37c40b7814c8317115c0a6416f864239ca0a6c26b1781030e0b68e210122021434686911ad218646b985bf1aa20b648878288817702ec8dc80c31c2a062c3588e1300d612440b782091c12383c70680851a8203dc8dc8e07059e459c03884550106380400f803b009e0154146814d1afa38446ed80df08f207540a84209a372383c6ff81cf1c0e0b3c70480e907820ba40428d411b7a38243588e1300d60ba48dc8e0722ce3804146912882df030c05d91b90c32062a061c2090176030c0b78ea5010a357407b91b91d263b64038869f0d3611540418e5105720144027919d00aa0a346e58d9504c63b520b7c08502de35720a6c071066a0532104c209018602ec6c991e68c7708342dec2e922fd098e0cc847913bd082606180bb2372186493985bd041205be16d807124d205ba104c35f03a646e48b380850d1e1a2c34686911ad235cc24985bf210e30c410491b1104a359437d83ed0dae02146b680e11a6a1a343488d730b7e240c24980fd05b601c434e863b0c9a098c184828b04de1d4c3ed824b0f4e008401b845f08e202ac6b081b5088213b420a45bd818603f405d91b900e202146a891370176030c04291b91aa216f407e82db0d3e1a6c36980bb2372030c1ed8e908da70afc18446cf806e10522dec07100a64402131c08507b635620b7c0fd2315030e0618263010a112c6ae40c38d3e030c1f080bb23721a2c346869102de3abc71a8e9907820d7c6088c0d1b263bfc2f98c0a82df02ec061869f07c2098c225816e84c7030c131929a86bb032c2b642639b2602ea0b7d1b9010a1a3c34686911aa235542de8d448187188c0618ed9017646e474986191dc216fc0428d5d1c5e1a743468edb089a111476f858f1daa15cc2388ca48187188c0b786d3010a35a405d86191dfe46e474c81d324e60b6c8b38ef904c6123c061835d0d9d1b4e03591b11de11b3e07c82db0df61bfc41288030e9a1dec6f186cf24650d7603886d282df186405d91b922ce05bc311869d0d1e1a2c226835c8daf1a343488739018601ac48085bf1ded1b4e0ff824a8d9f0d7c07c81d305b601c4181926c82df074c8dc9273010a1a3c34686911ae6354424985bf06be30c44808209104a1bec061862302dd1b2e4a282708d63129c3674681812641e2135c68b0d0209aa28ec51d0a3641ea340c39317b102ee05d92af0f4517de24d86248b7b0d7c1e08c0d180e115c60145b98dfe030a2d7c48b23c11266027806d22891156029909287df014c85b435d8b1e159a135c68f0d1a1a445de83ef176d02ee05d808508aa350205dc0bb010a11546ae40bb8112186434880bb0d1a024c16c828900520a141459223242a074c1ae8499087202141358d688933040424c80d688ab02ec04986910d1a0b6422a828884d702146b984931a9a01a4135446f899241fa1aec69101761a3404982d9051200a490a9223050a0a2c30c808903a611bc07c835c88df1ce48d080851ad209ac235c10108b7126c06b445581f200a41aec021010509ae0428d4d1ada352469a82d3008e11cc0708151a35a) (q (ReplayFast.packedGroup 6 0x3b863d684869dbf14e42bb4edb8aa213342764ed98f7e1fa42d1863109b93b5e2a3840b090d3b5626684f09da70e4c1b24ec98a0a15da762c77d0fda171a760c27b06f53aee32086ac9d6f07c41ef4eb3871a0dda757c7e120a93aae3e084de9d4b198c82a4ea185c60ee274ec78d0f65391e2a28e469caf0bf472b4e9b87021ab2719c53b1c653a6630580d69d2f265c1e24e9383de035a748c5011cbd3a363f6877c9d1309ec2ea4e8584f60dd2740c3030c4939f630186c29cef196c34288269cd7083c1414e67811a022c71a4e63a2f61ff272fd19920a9394635f83769c8f02240438e4383be067a71fc7591c771f4c71bd17b20a938d62ca85c69c67131c2924e2f85c60dc41de4e2d80d21e748d382692356003c1214e27811a124c3f24e25811e03c406b4e2380b628e21cfc35f073d358607f8d609c4310744c5807e9c3703fc22d4e1785920f041cd4e1585920f04380818d0735384e06f84790092027a708c5570391383e021841d1c1b262c03e4e09803e28e239ec5310e7934e604d8d3903cd381e20a84410aa213b2701c111034a061a700c0e1009211fc04f4dff80b6475236bc59f0dad37f628c85649bf3126c2b54df5806a082a6efc0fd1bbd37ce6f9815702ca3f9a6f9cf9902be3f1a6f4c5590d590ff61fe83fb0cad378e04582cf22a91b2e04582cf06be1b2a212c321084a1c4c1204ddf80ae2ef26edc3d90d59376609b85590389374e3e787d30a3d373e00f92249b970b7407e83d30611370686082309b7b0804921887190e209026d9c3d50d5936be18d91cc9b4f00f423f807d1b43457c04e4d9580fa1bac6c9c7a90961363e02b91d49b1711fc2574d87a25e361600f90909b0317ac6bec6030bad35461dc83bb070635426b9c5390ef535b624780b49ad301bc06b46218c421ab26b2c2d1235535862c481fa9abb015c51c4d5986be074c0bb4d558776354618890a89a9b0e242f782be9a930b742354d458ae612b26a0c3e9083534f630280d69a73471c3984d35867e0ce432b4d31894a082a697c2eb212d34a62f585d89a0b02ec0bc4c6f88fe0272623c57303cd31060a390a1003106e60dc81bb056b187435642b3856a0acc3564c398eda209a61ac7e50e061b843cf807f185f002420d4c118fca453a606c4db0251302e0a3922f02f12ffe1f8820a97f700a41154bf7832208d25f5c05914712fa684d823297b3477403f49cd81ca27325e3c05321212ef60da8a389777013c51c42bb8bda0ae215bc2bb0d520ada5dbc6c105d60eea5dad09d0b512c1607891d4952b00cc1194985858a2612549c05901ea28e2548c35b077e0ed2537d0dd0a3d29ae07a91d494d317b415e4a458d321e1c1e243f7837206ec35643f587ee0fd432b4a3380b20ad48ea49cd891e12ba4c2d1d104d9252e0289090928b1e643f18574926f056c3af40ab80ae06d4055434b806a48921a1c3430c920d2a480d1a308390546043815091fb01a4928487f80d23bca433c683237d211606e91ae815b12440564837858e361236ac06b0da920ce0e691749063022c6f1482f81ce12b2416c2c9246d20ae0469262905302346f945bb85a616ea412c06b2405208e084921690371a0c8de4813810e45aa408c68320d9202e02e90ae90131a4485f4807839a49ba402c1cd247d200e246928c9003021c94a47ff8d06441a3fdc68321cd1fe634890b880ff019403f407b80ca01ea03ec06500f9020603280808b931a142e445c78d0a171a2e1c6850b85170634285c08a471a1c291451f8d0e147a2d3c65b0b4d16a632d85a882ef02240bb424180d2090204fc087013d09b6045826c82f302240bc417d811205f220ec06b0839026e043809a88bf023422f441b80d6106a210c06b0841107e035841e82f702240bd424780d2091a121c0690485091603482448297019c0a5414780ce051a0a4c06702910516033814488bb023422e409d810e0272271c65d09c5138632e84e089bf197426f4271811609c2230c08d08c119ee32c867a8d671a0c35943618d120d82292c6870a49148634385208fef1a1c83743678d120d9a1b2c68906c90d8e34483628cff196433f44dd8cba137235ac6830d691ae634186b884df022c13745ab8cb616aa2d1c65b0b45169632d85a48fe701bc8c947cf90361f3a3f5c81b0fd51e5641587948f5720ac3d5475790561d5a393c82b0e4d1b3640986cc8e13204c38447e590464962362c8230d891e8641188008f13208c3d047878f121e1a3b9c7890ee51d6e3c4875a8e931e243a4472d8f121cb23f1c7e50fc51f5e3f287d68f8b1f943e247af8fca1eba395c7e50e551fb640487fe8fb720243fb47ad90121eb23ecc8090fd91b4641b86d08f9b20dc3fc47bb906e1fca3bfc77f100d1ea63bf87ba8f271dfc3c947a78fb620123d1c8030f991cd640187348d932094364478d904a1e3239bc8250e6d1a6641986988f3320c434c479590521a623bec82f0d311dee41686988c6f204431b46d1901618da2a6c7d90a99006636880188d9b1b3400c46c98d920062362c6c500311bbe07180650ddd1dde1af81d3059e0e6a3b5c0691dc91d7e08580670ed51b960e586e48eb31a1c6d746b78d061ada3a9c093218d1d4604990c88e9b0174859473f812642f2233c09508cd02c604780b088d3025423445d58d1a1752128c07104a1) (ReplayFast.packedGroup 6 0x23fa432c88b011e0074049802f20523e0c148822f2019218e2a48125231105be0b788da90b708942d548598b26196c83d484b90963df42388f78909711cc23c8fe29087023c016801d0122462c2a9884a852f00bc1284293a17e15da0b7c68906aa19644448297108605bc8a6885b0526238c2a488e50ee7199c748476d902e4152149d18b11ce05c4047809111c23dfa0b7ce0506aa222414b884302de1db4149918b11790a4e32c80cd011e024c01780910a7e05c418686891fde3dfc7e682930d321dcc1b1832104a23fb23b6d18b10c2219433486590d12217429e91ce82df222414b83551086216432c816f10c624643b6854b120d1db613285e3061a1db461c839902e224742af891690c709942f1830d011e00b400e80930a9230e47c2819902663eea0b7c2971186222414b835510862164047809102de246c48385e70132152c7bf8171122e157c8a3891c82df222414b83551086216404780910a9205bc48885e901323dfc492855f126a23b440d416f91120a5c1aa884302de21642a485eb061a19a432c8689012a023c04980910bae17642f886510b2214d448585e901323dfc301882702e2459c49390690d69217e2f58d7c82df0d5444482971086025404988630a9e217c132816f10c2247c42e416f861a196413285e30a6e1a243b6869918720e343ad816f1191217e444829706aa210c431854f0a6e1a9c18686690cb21a2442f88691222249444748698cb20d5404a808f003a024c01785d90b2208bc485809910ee3e0242fc0950126219442f886110d2131c2ec859120f5242e487890720f6131c484486386aa218c48580991232023c018801d125210542058f86923f115c81e46378c6e24563e284dc9133023c016801d0122212e09b81c69087467c46142979112468414b88991096462c32c8689122a218442185392102205c3ca88658bce219248ad18b0cb21a2445e8539122a1e5440b9081109124562ac83870bba43da425c8990cb20254048891f0a6e150429c884b122e420429a8815122a130c3e390ce923f15bc344892f0a16247a497d19d0bce246a48fc6590d12418c40b892d0f2923ae20584dc852f222432c86890a8a23ac14b914d11c6209c8c590dd11ce05c43ac88e4852f23ac2a288890cb21a2448f85e70f2a205c14b90630a0a245214bd18b0ade033c2b2416f82de02641778296923f19a42a286590d1224b43ca881720aa141448f492d8bd2243a475c5451112196434480950126142c7f9866920aa205c40a879520d217742f185e7125a35f42eb892f11d646f62f886b49fe7142c2a28659229a1e5440b90550cce2392470c09911c13fc62f8838d0d85223e04a808f01223dfc7f8847309763fca446c88d0bca223a8ddc54b0a7e24228d8c08f003a024c0179174a35f023c0499159056d46b628a84eaa2db0e140478093060645b28cfc387011e02448cf51a98f4e1c02475c8eb073224ba464c85d02e2242243bc877044a23228d1c5950b49468606680950d160ef40414925924a21a28cfc55703e207128cec6591096238c48c91992101243e2f3890ea32b115c2e0519388ae147a8c7c4c709bd462e04a80910aa245da459c85910920494459480f8cea203a8c4c4c50a06137a8c3c5430ef5405622b9014a2f3115c2e34dd9811e00b400e80911bb206fa8bbc4cd0a693816016920898731a24049809106ce381461c517584620afa8b6c5ef057945ae3be87d90b4545a63f685c291db23b41cc8934a2cf249c1cc88e6a2cb0afc8acc01d005e08c2746ce8d0b850c9e19386dd0cf524960b88924a2ab1a243ca4d7d812a024c6be476d8d121db28a7c669064e415436ec6dd104145362f388eaa28f0e6440d5145807a01f48af8800a2831f3c41d4eab9d561dea772cee509b944fe3018624a27b196482a881722771fa43ca862d0b4944e61709137842a45fa897d13d028944b616d91808edb178c13288270eda0d82894c21b043a195a893c657043a42a2891c7d10fbe15da72dc49107da108472d8460a23b124c1f685b10841107e2d8841ea03303940739018a23303cc15091d4a22f0dc40c351158cd61ad2889c0fd01ad444616c829d221f083c1404fe985ba0f4c1da49cf939e20527eed0750cf516a62ca85a89f9342f406b809121513ef623984711ed53e768cc90629f27398c2e14e0d9c1a106a6f9cdf31f26055c0b28fe90b7e3f727c9cfbd02be3e4c2df8f9c9f7b3ef42df8fc8a21b3dcc0af8f58a213460c290510788ce176a880c0ff01e23dc2876c03d08e60272639c28f18e543ae02e813698e7026c6398946a1cf07440858176a1930b741da50c7a4b612ba85fc7e30f3130360258c0ca17b024c17180d68e0f136c383807ca173041c0858f5a8e0f1c1c0944f298b0606ec0fd4f259e5216fc7924d9d80ce367285ac061046142ce0308038a1630b14101828d04d942be08b9208a15b0dc417183b4a1330dc43a850978b86421e1c6826106e941e615880f323a941be35486a70b0e070a836c3a106220dd282ed05d07c9419683486b2a0bb35242c74fe783ae15da7e3c5930b493c162628f049f331f8c41e4f0589fe1adc26f87c110753c0e2aa86ac9dff1554275413b8222061a09ac13b003e04d277cc2e307753bde2ae84689de713342754ef18fd61ff2777c3890bde1ab2772c7c50f31))))) (q (q (q (ReplayFast.packedGroup 6 0x137296ec0ed01691f7686e87dc8cfb049433e52db804608c296cc4a30c494b5e18082c08fc31f8433f49cf939e415296ac5970be617223e7c7cf0ffa171a969cea520aa470e3338b869f331adc7cc91c2a5a3198c3368b84a59f3a5c83152cda2f62062965c6590cba2dda964c795102e2062963c66320ed4b160ef819ca587078449c4215842a0b8414449a98a0a26a2762c6850bbe165476252c18d064afe3318e5ea57b466433f52bb8cc619a459652b99746177c5d652b78d121a1459f52b39d4a418c59652af86a23b2a955c6830d0a2eba953ce630b8d4a962828e5ea547142c2868972a3df466c8f747298a921ca2392c53f0e4924762ab891c924b14444924e0780c2381a69cc0dd1a71378e0e98de28d97074c36552a181ce49d2871c6a121c542fe07390be98e7037c6394e05810e38121cfc2cf073d10961698424a53f129c6fa40ad81ce02b241bc0e5106d16a62ef85a8a4ef023c93b52658bda4992915c0472455107e24a841e98df0384637529d85ba444a94dc5390a45369e0708da690630b3c418482d81d220b2415c493105520a62488828904b0b44412482382c2208a409c03d1025204632c8810a53314e42bc51ad8aaa46b2938c06124e149be245926ea46301149185297822e489294ac3950ff5361e07c8d869003036c40047f986fe1fe2840c65921011cfe171873ea5234a448ea802100460a0c06a8468a52716c436a52918192032c141803708d14a3625482e501ad4a2e341877c8db71b6c8335289841a094273bc3110689399e3f585a49c7738ec82d48c18bba17ac46988c71cce1ff43f585951156494c202840b116239dc2a1853d118222ec943c515250d39de46385dd0bd6234c73387cd1ced21d61128874a50f133477f528587523a42941c2250bce3f1a3a2c2db049d097612e8fc70fd21d12940c033003e08c293fc20d049915ee0eb857a9c4303d405746d59c421b5293dc4a90d8215a2497c207125d49e602e8138941714ec50545a9881616a2505c5490a8e282a6c7c55509d9047e08f8d8ea4ef01b40778d2ea4eb15cc258527384020b4c1204bbb81de2eea847c051211d49c614e921ca49b198c926526f87d611c422e526d877a0eec1bf90a88ea708543a95269894214cc2b4526793a2276c11289f49ddf03f40fa81fd061231862ab8eee867702540378341067643e432b84010071317e6308c5f0a0231d2630c4ff0a0a3182932c27b0571498e322863d0c96194487c925f85b645fa74ec47f0092038424683e91d3a35043cb91a70f1a1ed4206850d09593a7623f804901c2140c283840d1d3a12b292ec089021607448a952598a06141c2848ccea4af0fa4246847f009238040a886f10282469c20d5255a14a07d2929c5e50b45239e332859311ce19ea928c5e520ed3e162d88f84a49f14ec26384dca49b41ac359520184024802925c3952405492636c867e9bfb16146fe52438a66062239fc3690e7d48fe0e680e91b3948f618d90ac86d718041e7836aa477191c32a834ca4730c6c1a952378726480a5fdc01b17f548c60cd80dd01390dae35783ba8353009c0d4836b030d48be1908804a4570a5404f52238402090290dc1a71471485e132905ea42b0e0c0c452138cce41528a1d1430105481e10388fca3670b348d94dbd84aa36f2901c9cf10314806129907aa337034c8cd51fda5061c6a7a9c0270036197c09b4f0d9ea611e478651fb83060c441bb50f78cee43da8c7c53b231d47e62998f04a3e74154368c6d1102947c63cd91a7214246ac0068146a3df009c00d86ad070e04c28f4c5950bbe1692422c0891089479e695873aa3c3164c2d151db85a64aca7f5c1cd1fd5475e33186b2a3a30e4c87851cb87060ee28e4c3ed08b947162f58468a38715042bb4e21802e001c710485b8bce216a8e0c38506060f9211fd2430dc208fc3f251bf898a1372707c3e91c1d3d2612982551e9146a63b082f4a343034c2b5519d8f1a10328bacf4d02ba3c828b3c1551e413e8e7d1815b02c23e5a7d1cfa302ae3f4a793c2470e26052a78bcf2702aa3c5a832d0650fb93e6e0ad81611f35453614e830891ff0e941bf83e0918b23fc4234885918a22128a3c5530d5943de038806f075e0c441a6501784ae095480b50e58a5a119a871c6a522e942fe373879b0836002403e4e17839e385a83dc2c711f91b5636a8242a0db07440e990e49fe7438c1e24fef85120a0c7f1c3111f9b0e041bb4fbb84023e1616a82429eff15642754bd997b21ed27bec0cb03f93de606580c90d821842782c3f308cd3a4633b86c29c0b0b2c06f91aa9b1f14c487e4c73858a31ca6bec1d10216052a61cc0f1034e02a249ac533211524be1668246827706b409d492984da1d543bf85fc924f46a42fe492583c2247e74b867e923b0e240e28e111237044487e45cd89461734200846892331fb43ea4911a44a0d32487c37f20d9242e4b689f5024a2dc247fc855024a22ba462c8c5044a21ca476c07122fe00bc06b48e7902e1fa42d147258a421c940cf472981321ca2472c69106fe1ab2471c5950b4523862a08f0491bf1aa435381c51b1e070a464c5390a3d1ca60d1872909c1054e00f8152917b179c11282f10535223e02d80b091171fc43a4825a90d340a481a85bf207521968b6816f86aa05bc46f80cd005e094443d88650476) (q (ReplayFast.packedGroup 6 0x50a602b8136a6ab1a149aa54278cce38faa12c6592581508e86e8520a8430784149541f88d2008ca0ec1371609506e34386851939506626f93ab0525505e3a99415865e0dd29ecd3d90a693be68548ef906ed504e019803709ad4a965ba8b1f16d61a1495254118a8615045ac540f819615aaa06c79510721aca9ddc3a52775502e34186851a4d1ae63ca88390d7150262508468a80f4b045c946c58d8a1e2c20753fd87064ff2a02c1e10791500e7ce8b1ca80346648318b1e803345bc00c53fda75205fc9fe4a19a6562862582c1c3160a071a9ffc4c720e14ff648787530cee24429fdc3af1d224fe63048564a083150c29c8c80a07b18ac7724d098d0a3422668c4c70a4131ce3438685198d26de6688511136d011e8208f89207a011c63953f785e20f0a9fac4c51dc900960488025279d1ef629d87bca7e74f1c1ba53f1812200bc9c750459fbe40e47a69043200e48bc82253efa44a0d0a9e5c8c3117e4f2a9f6c45717214fae32c8794a7d32e442828b7aa7cf12848ec530596b6258c9828b1ca7cb2df45cd8b25260a25aa9f1cb8312e22ca49f0c4c9219d4f7e9eb8b9b170a141c4b953dd8d0e1a145c753db8cd2199c59053d9894215aa71bc4571c6d4f5e9ea896b0a122df29eac5110a0a259a9e9c383277d4af632c92bca7a3150c29c8b5ca79f0ddc1bc8093278d4f36048809306f1376606281fd1bb14f2e1c193c700724f260bf938ea72b0e0c9d4817f070648949ca53c7862e0c6401c53c58122023c0e353c3a0aa2f0e334866717854a461c190d706f2032494881fd03894eee1bc8377012619249dd53c1874a0f7a9dfc1c3038e03c40fe53bd8d0e1a146834bcf8a8614e45e753bb874a435c1bc93b985ca1b0a9cac311075e19dc9ca834ca76f04a489881e6a76b209c86e9070a7670fcc234511588ae4e124d3c687104e437482d829308ae31640f089a6a12f165c2f9909722294ec60f683e0a75f05b41bb491187420c4448853ad82da41c29c2c53927094a9633492a4a70b1a1441390dd0efa1fb494d88c902da18c431585c710ce09849c24be58a0a49325e8cbe50a7a2f429d2c3832749342634186871a114eae09181d703854ea618883af06ed4e9e18883af06e94d463439350a74b0ddc1ba817f0ea624429d1c16d15d938de71b936ea74317bc74d52c58a8a4b129cfc5e711cd4e762a1853919354e6e1aa83dea73303cc3124cfba73233ec29f8a2ca73314e42a28a28a72f2d7c29e8b88a72b1d4c1ba539382da435a9c8cb970a722e329c7d0a906ee0b8c141538d971614e45ca538ba71627cc29f8b88a71714e42a289f0a7134e24627853d18cd4e2629c854318994e1e32c8e5ea70b0e341bc5383a50235529c0c65306e94dfe1128a5aa6fb0e54831881526f741a43fd5379a6f2150c2a28a0e94072804627854b140528062a185451401275e2a589d6a6f332842a58a2a945f4de4654854b145d4de62a1854514294dde6888543195d4dd69ba8b5f0a9627ca9bac5430a8a27aa9b9cb610a9627d29b8c551099a018402e84f0a6df1f4c41d929b1d6743c40b68eb2a6db0bc4841536b89922bca740c5ef1d011b6617786d90cf54da62f882ef0c494d9e188837c9fbb177c7ee88e29c77141471d53658992330a89ad32d226a4d4a9b1c5e70f29245648a87eea6c31aac2ab818921514d7e263935d898a337a9adc53b0a8e326a475c8170f7e23ac5b2535988163b923f5c7eb0f094d5e29d854716b94d562f18798a6a717cc33586b2a6a3131c772534f88163b629a6c22520ed4ce620593390f8613727dad2d923b1326629d85470a8232627d8cfa91f6a16c47d8534b81e202a29a4c12512e935560c48d5506f14d1e1308e3489c7138c3f74e639cc617029a2c7bb10294d0e2c9866520ed4d062858b96a5bf0ddc82a838d25be205299fc38d21dd4cf607e81f49dcb1974772533b83be07644b553398fb2238a99bcb63266b199433d53338a8e15244f5533189561ebe2f88624890f102c2f0865d0f321dec76287af0fd6121c14885a8a65f14042858ce0a65b165c2f985c0a657178c2f08aaaa653026424353278816494a992c77b0fd6494a655c54b16b12bb61bf831107420dda50cca190bce17945764a19961e17a46554a0d941a4c94503854314314c962a2854b190528362a385410a922832991c1df1489317e62f8c649c8714045be43c78e5a1e1c0ef838106f60dd40b6838d1c860f1c04b82ef05794c862f085df19414c7e2f085df141d138e3e284e2a63b11a496cc49725b14c6e24b8468a63317944734ce999d2343a971d2e3175d4c5e1fc849f08d135560c48d54a62b177c3ca531382da148a988c6850b2a177c987d09d0b494c361758624a617177c9605309812a418427584ed07e604b401c4e9b8d223a6a983c66d10cd4c160a1914ea60725d48408b2ca60318ac86f4eaf9d5e15da97fc6631c6d4bf63fe87eb11c54bee32c865b17454b3e1c792ce8ee3196446b43678ee20d9a97cc66725494bde01a8023026d4bd62828cbc9c6b177c71a4ce989fe33a2979c3591c914bc633783950d694bbe07f81c4a5db395c31252eb8f8a1fba973c4a305ca4b9a974c9190a494b9e14480370cf14b36966883aa5cb045c0c452e3872a2ca2964c68325914b862808b828f7b131c3de8e32a5bf41a435b47bd8f7a) (ReplayFast.packedGroup 6 0x4df43e0831128da4f7c40d53058f820c44a3486550306154c29a918b26fa0c2c9ed93d72746150c948838d26094e8e9be85df0d0a4e1a9cdcf9d11294e162e089190a454df632d87c106160c44342859526fa19549bf9384a72b0e949fc538596562e1433a8b91099220343e490cf12e54dfe1c1818328a94df62ef86850cb62d545b3854327be50844b9534d8d0a14f49da530b89921e6498387d7071a4ebc29052a78cc64dfa71fd2ff14b51f063e093d727091f063e08b99270a1f045598b7d0cce4dfa3e5c66d02864a543e584fa9c6f13244d3ceb320a91f069c293d5134e1f049c28e371c7d3be62638eb3902e20543e890691d66148271fcb830cce41545c18817102a1f443e3875927464f8a71bc9a70f824e1471b8aaf0bbe14e432d8e3f25822af271fc6671df138ee3318a531c76295a71bc7c1270a0e0c71f866320ea38dc5294e3f934e1f049c28e3f15da05b49fe8bf3170d38fe4d387c1270a4f6c71f8b21165a3be677c87f89c7f4e149ed85950bbe269c3e0838326061fe41d2816d06ea38fc1308b5b1702115c95390f2a6072e1c4ba93030992516a83ac5df044a41d297fc5950bbe4d32835c0eb016941060eb939a9df305b471f49a7a7be1f0429c8687270a196c1c189a71572179c3cc87d70a721a1c7ce8b2917061d6495f816d27522eba4e7c663139d269e3e093851df24e542ef865b2082177c29c865b134e2e1a820c53925813be63e0881b2709348e0b68bf299332abc55284c920c620543e390cf1291206e2ef85390d0e196c40d8b21099241fca01481b8bbe14e4343865b1f391f0664c93850f82449c9f4881b27a22e4c5c7865b2615206e55893fd1646418c40b87e9289a2e323e0cc99270a1f0440d8b8f1df2198c83593531719206e9c287c10706060c40d837690771adc97f883a9037154c47594430c7e348ca08838d10353be6282850b197132669c2865b19321abc77c912715624fa42f393d1280d3be664c86af270a196c77c8ab127d241042f394069df31abc9c283830306154c1bb838d1df22abc55685051f324eaca1e4ef98706060c1bb838d0bce504440d4c9999321f0489393fb17253266a3093851932449c9f48b4b26fa2c8a64cd4610d5e4e1477c8b6d19322ac4a36d3e928c93be61c181831df151863e09385224e2ac49f493d128c94e169c2865b175a2e14a25c4c920fe2d9aa13c1e102863f4a9c2cb151722449e0c1838306ee197c26694431d8b1afc8934d238bba239268ec5df20e92fce28294268f832c5447583830f822de42858baf17261ef45b447c191d62ebc58a88eb16f2142c2a08383030642a413085530cb21a142ef877b1d8a1f0422885350986506258ac8eb28162c546918d0f1622334c68f85410bc619743ca88391a3e4d4c68e4b1597362c3c32d88eb28160e0c5f99461162e2c545838595270a512c57f5461975a2ddc2a08bf328c22e425f9cbf328d323ac8c1c65528852fce0c18383271e00841bb838d161e196c475940b16ee15043bd87c10aa62ec4582812311c2325420588670c561382587c5e70bbe2c523fdc54119a2460c3fd48eba8da23ac5878ccb161234342f186850cb233843b9854719412c3ea3688eb16e215045f98b0f0d0a196457e8a190ee52fcea3688eb16e2142c2a0838328e650e4a34946f1dca2fcaa37c50b0a82196450c8f9ca8d350e428585410cb2178ca3793a902da1dcc72f862b28d23372a37c6590a82178c285946ea8e70e0c0c193a9174251c632c86850bc651be7ce8b26a8db23ac5d1546b9a3212b2a34d3550fae1482a33c0ed095d51962f3865b27ba3e74591524fa5d6493aa2fd34f102d4bf697e9444a6ff177c9bf90749dcb0e0c77246d18da2418a475c8eb16de2e6c32d838317322df434285df28be4ea40c18c990ee5517e4758b6f16fa2e6c2808b990bbe1a1432d8b251f3a468e2a38b5e9dcb4ea40c193fa91d728648d1945f11d64fec772545d9f3a2ca2772d3db11d64f74285854128b923ae1c181832752142c2a08ee516522e0c83184c511d53b96342838303064ea432d8f9d16421314772840b2805518e55d8b91175a51862438b66a8bf468c2a08b8525462eb426286851dca4a962058b66a3472ddc57c92a527f641048d153f9a7f21b0a952caf90706060c9d4941123452be62f385df15f1468e32d92a4a0eb415483a91a2a8bb196c72f4e3b88ae38eaa2dd0cf0f8e2052a2cc60b21a64ec406b5457a5d616a2537ca6f0fcd51569dd9442a2130e3488444878d0a121a884c66d0992442486f53c9870600cc9e4545387063be2546ca770a7a2a32a0ed41d271d51465c984c920fe2da2a27c943149a050c52b544da5062962a25c539104e43743ca88390cda1adc3ac851d071a05b41858376890f115c24351238a72141c891905aa893048c0b454478c561fda832d0650aed51162ca85c2a24f1a44893938ea887154c0c193d8a88333549838cbca87f19ac433543d957a2384557543b8a8214e466250418a824102a1cc6870d0a33fa8b4c77d0b2a45a2a1bc23b0b6950d629c8292a86724642e0534789c24bac47151778ab2060c8bb47bd88ae102c92787bd0f8605b43f6934721514fd620593f4a8632e842059350a85f0ff410553118cb64c42a16c6850cba42742d4541d804200cca0e4ee19dc21f52a15c1c3038a))) (q (ReplayFast.packedGroup 6 0xdbc2c3835d11bd0dbe2ab8ef70a69011e34886d10aae121c32f83830d5a00640238621030641ba023c047090e006409786210da2060c8c585870c29011e02384870da20e0c34885570cbe1ab400c84e706de161c46f40478032011c3e58e5e808f00641c1804706ee1f2e0c1862196aa2e14595897317222ec426487ca808f0d4c1c18b0f0032196c1ad945303060dc41dd80d505ba0bac17391d9008e133a30ac6d10aae0e0c0e2908121ad139e06483ba899f502c6838d2719e6460c6594047832206b41108ac319be011a00cc4870cbe1b442ab83830d221ab46808019099e1954324831709da38dc36182830c2a38fc1bc44cf8d221b442ab865f07061ab400c93c906ee0dd458a92090ea6133c32384ed09d606941a9858f0c4210fc82244cf87060dd49f886d10aae38dc36182830ac218540148ce080331b441d7801906320db42af92090ac22edc8ec89ca80331b442ab865f003213b440483831d89006600c83af2792482449984cf09ce10245db8e5f06e2272e1a98fdf20a6413c81f85bf17fa33cc0a189ca9cbf1b442ab8383271e008458240198da2155c1d793c9241224cc27584f3099e10241a98fdf209e412c04683eb003220260d2914a8033019c1c1819106b620249c78ff5204a07fc873810b009a006271fc1a50b1d34063688515090d337e5c8845715f334045774ac3a026409c2df9022808f40d410080468f7b12e42608fc88c6f16542e04487890e1ef41888cdf1c7e2e3c3438af916e9121e56187bd06220c2c66f8e3f0d0a177c2ca865b26ae500c205848715622a9426386690c6d121e24394649933050c7ef4ac38f7a0c4466f8ac31c7e2db2561d1270bbe1a1432d94008f7b1ef45ba9291158631ce29d854719392b0e50c8b8f28622d923dec38318e64a445618ab10f7a2aaa561cac318e6177c342865b0706326429d87bd16d24c2c5ad4c9999be2b0c9488b930cc63262639cac32522337c5b685df0cb62de45ac853d25812f2e29e8e5e95eb0b741dd4ac399be24cc58a8ac315ea2e3c3438af98a762ae432d85e728b92bd658a89330706196c34285df15ea14ec3de940295eb2ac4591866925fe2962561cb7512662c5466f8af915862bd258ac677075e4e9257cc93316da449c66f893315f20e0c5b68c7317952b0e1c18ae51586115c83188170fa244cc71a826121522c549d64bcb8cb63e749aa877d17961f5c3f684571c6a098498990a8a57f0e541e152a7898e13146314cdf99be38fc772946316ed420606491d49c7f0c6432a86d10aae0e0c0c185350aba507a680c22514f9337e6808a1928160e0c95392911dca337c57e940b0cb642043de8e3ea10332dc8408c94a54f502c32d83831986336c9488ee526163322948c3830da2155c0c1941ca30714f498551278a7a2d6288ad423104d420629d930a9f3319b43378be29a0324cc6808ee59dca14ec29e8c889dcb33242a38c9e9c6f0ec430586c29a03340457e8687143238dc71fccd926b232ca71bcd0107062ddc3de8b669a03286449993bd1992337e66f93f5193d3386749858e962b131c9b54afd898e4d924d3c3b127720dd2499c55f0da123ae4e1850919c11f0648c90708da31b445ca86d10f822e82470c5970b85213e28289a68f831f04368884f11c2460c47548e1909e1f04368838311c21a5c29c8933224e340466e86630a0a415440b8815226641a484b8cfc926715043688383126650ec66a8cbd0306198c96f48e1909e1f04368838311c2449c58a85e316262bf458086630a0a38da58ac8e1224e213c3e086590d0a1b441c1893119ba33ac88a8c90934f14444de48e1909e1f0434286d1070624cc4708b150bc62bdc5898afd1602131433189a691c31b443e08933109e0e0c0c1855306ee0e3471f85e315ee2c4c57e88e127563e6271fc38303060ddc1c6884f2886130c2a986d10f8224cc32c86850f3251043e29418962b196495f8ba492674cbc97a48eb86224e7455a88eb16fd213e772932b0da2213c9ce87c10da219643428795102e24c45f09081137924c632c92f891d71414a38484f8706060c9d487c10da22ad49ea9471109b150c5b047c197461b463688b99109a1f0432a8559109e13f4276812f09d61b4418b84112795213e475884f0da22acc9538b9c91d71f0436888eb109e0c441858b250cd22e242ca86850cb6415440b880d09922df2475c7c106220e0c0c193bb109a19542ac853523161b4418593e5071a4a42427c6d11735213658a86d10f820c445598b250cd238fa368c7c106320c5c32a86d111d6156498184fd09da13ac09789310a221044426884f278d24c64998931082200e2981c6d10cb62eb455c85e726062ebc9559305171e14e495f53058f82460c981c6d10f822ae42f38bad06222ca418c865b26064f745c785391f394c0e5d68b290706060c9dd8b8316ca48242a18f9d12e20d4c959c1431bdd23ae3688b1511d6142c5ba48eb8f821b445ba8541162a23ac1888ab90bce2d94a2f92b2a443075c8e94e3b8212488240dd0d307c91b463e0881b0caa4dfc9be85950d0a0c44185865b27b638ec5588aaf154a4f5426486d09c771f0432a881b26fe19249ca831126fa4f6c98293d520ea38ec9818b2ca60b4f6c9f48c99a0ea296240dd30526fa1f041888c9927a2206a64ccab1155e141464c481ba60a) (q (ReplayFast.packedGroup 6 0x5e210ec285050208742e95041822e490a383c03f0e0d0f361e686ac9f2b0fa426d840c917f03d424b8a390046119a454c16102b63e5242ac6030ba90ca619488b48ee30ea41aa43298ee20ca418d88bf00de211c283814306aa3f7a3b8c8470a2e13f419480d30ee222a42b284cd0882235c45f814320ce20543e390cf0c6a453c1c6865f103e1f8c42a86a90e2e0c6c2788123208205a2454c0d30aa2159242ad19b0d5a0e1c87a88549137039403f4771863622fc06381fd27550ca644a8847117e0ca44508071004e078446b906710421e1c9d783c48653034c2b291a1112a0ca445f919b00e201bc87b83a9069a1904423850711ae226c8338817103e1f8c87a8855070e154c35685dd0d121dc43ca854311514f060c1865506ed39463248183070639429dcc5430f294ed607683c88997041c26584faa75f0e344a853ab86a64eaa9d6c18307060dda9d5c06f1142509c44a53a588a2174a9d1c5d108d14e6e2ba84ab1d013f6e0b8875891971a244984325861a0c92194d1a10cee225445a807300e201bc46583291fb6050c4234329917e235c8d088cb0cee225445a85050cc2415440a8767273618d427b8328a73722d433088d7117e14148d08677112a415440a87c7219e211a465c677112a232c11d8872a3c7038c0f291e300f94e5e2ac90caa703466c01388e50d5a0e1c0c3537f8a82142c757537d888213c29b5c30d071e0c929b2c5df0fd244cc7e39363a6ae087c13082b8a6bb205c3df91be9d0b0e0474253599d1209ec9c04e898bda3a221cfc1d3073d18de2ef8636899f154c26753578bbe5112973c5d125cd238e2ef88e2a4cb0e04932522b81be48aa794c0f11e513bce2a88ef2a4af019c92b423f80d208fa28ec6870a3946160339184a0db072c8364e15839e38528f8c06723e142fe2d889011f093836021807c900f056c85f90a1100e00540028e0ca6ab414c36853518cb64d8a89dc65b22750bee18082fb01ad4cbe29e877aa65713240b88520a017064c238900a928303fc4a053138d860b944d38379023a0622986c1f326054c2e74b867a9d33182474c530985ba4c32982c2df22254c0e1d580d6a5f307cc1f052f586fe4f027dfc1df0a8a15da7a6cfbf1e9a055c7ef52d7814a4b5a970c091012a14d296fc3330cad00961c18091012603346a88024a5a703bc8ea52cda7a24e5a484c53b0a8e2422948c39310cd47f629d93509e3f05840aa8f1ea30745843715167870e07c47084977872625da893c5431261337e2ac8cdf0071427e0e481c5022243aa7a5d02f04aa3d2a840d1d9010541be01c817f279d320e2888c829f474d5c8938b6c8dfb3e8c79991671e2904ae38f812b0df9414e34883830f9541461c989cea09f0a341e1504b955a151c55550458a862e72659ccb303f940fe04880932151405e1c993f69f1b02547c64d278e3e020c69387108afb15042be5013818a0334184471b81aa1c6a7fac2d905013e76132836098d708ec635471b81960c22095c45902560a3c38d4c6f809231ba143c20f050d3e6630c85d49f1b0fcc01c4f4787e64b642334f378942119a77bc107028d3b3618182c09d8b2bb41aa4e5f86aa470271fc2e3051138ee5fe8aba9a4f1a3411691fc9a2716fc1364d0987fe119a5e5c2cf1795341e173917e97970d7c71d4b1797962c5a680c393078933ce2a984d503023386a04853499932bf49ae8cc899bf04b40bf93d295f32be479b9017201933061a48cb98236195a659c0c907712ff65a0826517592f2e693826518910c4e1898bca962b016c53549558192255257ccb1515f12f2e18a8038962b09641298f40961f0e4c1b0498d871e263257cd02b202e3d1a579c05f026d2b0e08981150cad272e3318f9893730c541a249b3840e1b2a4d5ca990476344a4a9c0a50389247674980d7014a24724a8c35927dd24ce33d88192385237e1c9881091730e543fd48098bda0e2434687cb8aae1ab2310d2cd23ad185605282bc89cf17b434685572149121e1c480a506020af21b7c36f0a02143c4dc402b803600ac0368073082a113a023d2e1008d0dbe4d58509197108ce11985010a1e254a119caf30a122542023ccc10a1226ca00cc6d1090e006428a86d103e2155c8a54019808e0c5c24386d10aae195468084ed025e08cc00c831106a6196c81284e714321b442ab865509d60c4427683531d9a04bc18c8317229610440d293c7213e11a41b78ff511724e6c28d904e89cf024c0478889207e0a447c64047890e1b442738a190032196c2ab8383008e1f2c30a92d3102e20543f4906910120694279840511c61882404c38306ee0e348788baf28a22e1a023c65f0da2139c9e483830aae1a4458a92090f960d4c7ef82b520a215848ec904f27b6415440b87e90cb6011c7ee8471289e2aac9418b628f9714543684047a7ba2e3c5e58b648033121c3688557008e006432a8317062213b4097823306a6409446b8af92612413c26793ed1759133e0c185348033006424384e714320e0c32d84ce8c4334245b28b8f1706460c5d746158da2155c2c784b90ad9139e3688383099a060c9c7803706dd1396902844e808f006432d8383161e011c18884e509ce397a272c04706220e0c2438019161e196c27284e78306133e2678b8528962e42272c4e507060c4434886d10aae197c356938f006e) (ReplayFast.packedGroup 6 0x21f402182290d461a9432f85ef1b26367c6c1829d177a535c03e86eb0f5236942548dd11b36119c28c85331af607140e5918324f235da6e8c47127e1369631e8da50baa123ca0484af08e2366a6c9c22906060a2c97980430cbe2ef403e88130dc606440cd91c724f238046e84bbd8cbe058487594de90fb0d6471446cf8cbe008436744078d4a0c142f78e5708da023c8b2422986060d6411494dd003e0c1420380e301b638a45de8d90880f009c0168e57091208a40878ded0222382c0e8808929ba4a047248041020a00cc35186410d4a197c18282fd06060a2c43e8e2902b6101c09a81c505420dec7478d51076a182418d8ed105a2461243ec4890cbe04d46ef81fd032236442b784b901363b1c6c986f6884b188c76344079bda18e432083471d720944737825504021092114c027005a0c1417e80d7080e5374181835925023924a4c8ecb0c463b1c0738228880f5374181835929be5264765802d060a0bf40ab81611bda38a46b485871ef908a6a6e80410912041401a801f0066197c17e828b086a01f437086e30dd6458c3d484af082a18648bf82291cf211c42508e7e84531cdc02080650cbe095410082291dda3b8c205840710fa1b22776cf851dda11c42508efca9bf0d646e25499a9ba0c14181862309fa041401a801f0d462df4a4c858e9b2b039c6ca54998cbe0d640fa8ec71b8a064407381650e0e105475e4b7da9322df2a6ec01f060a0c0ca6f54998cbe526427f850516ed5266a6e9498a9c7129c10554e186a2355aa6fd09129b153762808b9a9a33346425754dba27244b415f54d986b2355aa6bc0370046438a9a4c65f026a07d41ac8e2902c23712935c0e722ea383472949799b3a47c400a841a92ef25dc4bc5261a69227f26d5c10b02b6038c01e819524c2026c145926b1b55498608586f10dda1bcc8c680bb0e6a1d7c9308176a9ab149ca13534d8bc24d328ddc6890d0a240a86dc4c50a02137a6a6c095012602441bc837d0d56195429a4861a0c6436c82f485da376218429e885c925b14548a548f98d0e1a2447c4917811e024c6a649098a2a363a446c92d1119241e48489170a7a241aa19c4570bc250cc28f54d3859e4612a68c37f207d4c8e2a29322a99f132429054cd862240faa65c09301220c441bd54c9819a05bc1da54c78ad653162a78534a987024c04883af26cd3c961cc88669e3b3c9478e54c1812a024c69454bf832a079aa5ed1a7083952ee3cf945aa9732194a5bc093012252d61bf8378a9671a142f0854b0f2952c616e80d6a95f1a2c35654ad8d221a3c61854ab84f60e0493294a9857e03cc51c54a7a272498c2ea54a58816238a952d2a516ed2df632f8b7d16d5528e2998564a943039c0728eb0a5471d8417c4149820e05225bed2a316f9527e52d8b95044a2acaa4ec2af0441526e7638e9d1d7d526632f8b6ea92f060c576549580c2524e3678230a9233a04368498b931643daa47c27b121d21b643685a2a91b197c4b38b852917143c5b554898dc201eaa43d1570f154f160ea8ef6a70b164c8b552e981ce3832773c20f27a93a5601892e89a4b1a8431e85d51d2a39e47738ee31dda16fc2d88d24a61719a49854ccd999a14444d848b382461a8c352865f278a22ca974c65f003a10524dec50f13793e560258f94a5c31a8c31f80cf25c215922e2d38508ae171431892e8a70b178422b853d270908be13d827f045d50de3399436a90b04449215483814a0b02a40c689210537a632f83891bd151fe11291e8a8fb0ffc297867899830d246609224a8f70e941ee4ed99db21db2a3cc21f20ed51de07b81f6a60b12a49824325873219a419286dd10310c9611d8324a8eb00f493e4f2380ca3c8a693c69f0d360ae46934f2380ce01ac7914f1b83a2072c78d5473806e00bc014802107064fcaa38d41f04b20bcaa37c65f0d1e154435653b7820e07349db546d8d4e1aac15e52d3809e4b4a537c53b098e1654205925308ae29baa34c05f09d5464e2649192a8cb017c098546380ae29aa278c55909e1518604982e51281517e35286a303854a4e24a9292a8bb036c03f545b839e03ac381545585ca0a22a29c67304764daaa23d06921ba511c35954519ed63d847b690bf892a08041f490bea89f08945d1544d964e08945524297852e035aa0fc041283d45d6020807c9fbf45d40b3815b1fbd512e127917f066e43e2a22c03d013551060858146a87b042c0bc543b870e0712a18d129050147e625091f8a84f12847825423a2521d42179c76105e5507e12c807aa83b13d42895419807a01f21b1c30d06c53c7e2ee9386915322a478f8f129f1f123c24a8f8ea817022c162828d223d1e4e3c986f6988f03ac623540780a204daa01c49f28030fe410553fd8022005c47e53fb87e650220e0c5ef03814fd6174824ea35303948d4807ea7e3122c257483b8a0a20ea89ec65b227a18a4313930ea7db194429a8401281145068a090dea7d34b6430285d2a7cb0dfc4a083e0a7c714fc3ca53df8cb2152c96453638b2a1f643f693630b4949061c29240a7ab01847c651698cb645a29e9c5ef11c94d76280935d1d494f4613e82730da14f2e0d68188a4fb019493e53c9a1f209328c1c03f0212064c0718179230601f29d5c48d09ea350222dc0fb00da116a8d0c09305c2035a87bc49107da106a867c1090396)))) (q (q (ReplayFast.packedGroup 6 0x3ac246806b0f6a1ea48d393ab1eb244e47b1808b04060b443668703020a5434904422788723db42b48f752a2a15a47ba8227091a099e30b8f70844f11147b58fbb1ec215a47ba913729323504113879d1eb209a4133831b2a26080412082532a2b18647b2551388aa3d7a855c35f02f93c9e0ea806706423c9c8d591e523fe004c1234f27801a003c7934d7d81da0b0c17382e31ec23d8c7c791df1ebe46cc85586428e270b0c16d82dd1ec23da41038321048e1c4c6be5511952207aaa87c3c10fca1cbc380818d06360cd470b87771eb20d6c7ad815b230a3b0c0829502aa1b07340e78f59067a3da2a85c2c5051a0bd265cc1191971491e0808f7129f203f47ae80f91e0e056c0e6808b00ca04047b880d9019645d437086eb23ba1f943d494ff05a23da47ba86c1248e15aaa84c3cf176d2a460ad8736928f0b1414694711522251aa63c6c10ba2531c2b6550780da03e406b550586b6540e0c88186aa03073c16487e4a9ff022c16791aaa9fb127436085850ad553ee88094f9891a53de24594f59eda53cea018f6ea9e309547b383351ec142ce1fa90b2a9df01c46bc8d77283e01ec7af803b041a010c01c83f51ed553b60ea94e99ece0cd47ac54dda9d253747b254eb8c323dd2a74c4451f7a3dac07c80eb091611348488f73003e35143da91a72756539e9128f58a9bb53740e681cb1eb2539694b8f5aa9bb44dc035808d091603ac3f287b1089a03ac43e8f72a26f0b0c16282c71ec644dc7b054d79eca096407682cb22720bd4a5dc28d1ec5451607b91011e0e0964849c04126911cde9048f58844f3eec7b082c700d611342228f731ed60fa47b3845521263d7c01d844b0402094c7b8848d01da4eac92e87970f3a3d6c39b826904820c6c1908f69044e0f448568f629f7715a47ba82e922fe008484945698be215a47ac91451f763d928a2c4451ed61254a4c8d410f3a09a407b83ef21223d7c010925f1af235dc7b082d50b6208041238f6706420f6c7b482dd1ddd3eee07b909101ee11147b59499092a01b401180531ebe3eec7b0844b1a823dc43cb91a701da46dc3da84af080e1284a0491a10b6e42c47b14fbb84a63b8c2d8879d04d23eea2b4d1451eea03dc6bc8d770ad23d94849801d2976035477794d387b63d9aa5dc06d1a5a11b47b089011ec515a67ba8495293203dc2228f6b07d2106c8d387b5095603b4a3382670962101c2b781fd03ee4a141c384a10ad249a429381c6a93352640a78f58a93313d4a14c44d1ee54d26073807e8a5b0b9425185d108d2476401b852d05124e841414643851a190a93cc3351ecd24a61688928a4eb0cbc7b352078116481a905c31b23db3d8c8568f5aa3bf094c12b8f5f1e0e45967c7914588963dc27c7c2d50b6212540768fc51e0e113422a8f731eba21f43da87b9234e1e9c20e85fd07ce0fb47c74fc581da0b5412b929288b712442468f6f1ee2025422d4fc3a2723d8a7c7c5b728123dba6c3c4950b6210743ce82691b5e2092480c4451ed610e42258f6d1f1e16c41f48901088a3dac04582d500d216c4412849507d20c6c1338f5d1ece361c7b4844b083a52ec7b84ee38b620fa424a8420844f080c14682268bef035c74c85f69c031a14700495792ae332e2f489a295e3179c2f28af0977317944a7499b8a1e1444665498d872a0e4c5dc497d92ee26344cd497792ee25f2768d06317e93b0e07191ec9d7b354c1e08d5a9c031a1c3448c3097b33ef47e14407880e3f1423c8f70880f11fc2388f6e8453039c5ec8dd081370c0c04d94d906060d64114844d1d9508a60368229291a48946f684f51d7e12942034d7b9cc237846bd8e549b1712346c54ddf894e16f401b820a90fb123493a409b86060d6404d44258116534a04dc09b011e21f4114865f05fa0c0c2128ddf29be48946f68e0116fa38c628b8eca9c033804311856f02ae01047638d95222612340398ebe9c0315bc0ab8041091212e46ca8ec69bbf06d471844258cbe08a404d9429060638a4a6f887d1b2615bc15083050bde48946f681cd02c2038c8ba86e70dd61cd43d481e7032210926c9cb7d1d9635a632f8516884b18f47118a391d7a008c31186191d8e1754a048dd11d85026e1818d9101360c14181828b1026064432f8359026a35a4a6f409b884a039c2f786a510fa0104182830305160d646c88d9301361bc48ee807f04aa536c7374d9383224d22212c30306b210926bdc4f5291935a60cd81f51c5121f66bd83031b2221f46bd8d93053a535c8ac8229060a0bf4181828b1c0235a423f8efc9ad3039c32f914510021bdc1ac90eb29be1ea40ab84af1bda12246b4487d9af6364c14e94d70cbe377c43e4d9f81b6451243ecd7b10fa188c6cf487d860608a443e8d931dc60a2c06d8ed122893b8e32f835921d6537c763816523be3b2a768cd7b06063b446c8c3591b213b466bd8d93053a535c1818ed11dc63bb423c8efd86b23af2776c3591d853b8e98d83591d8d3b4614e863d0bde3e62718c0570271382e5de84ae9b4b016c32f8da49aff11c46e885bf177b1ecc695845e90fb0bf4181887d01c6036c70f920b1afd21f643e82290cbe0c0c1458d7b25e6382c7188d97177a204c0c8819b24f23732705c29d29ae380632f8ddf80c210526d2c3f30829364e18192f290fb21f46bdc303055e4bca43ec3030c46) (q (ReplayFast.packedGroup 6 0x1e9c5fb85b106d5356663d8f6d092a01a47ac81d10602022403387030f3e1c0413481211ec216c41234bf798f63db424a81211ec216c40348f5903a20224033830106360c8c4a0c7010e0609a43cf8247848e005c20e4323804e00b4a98412180660484a8d925f1ec904860b681210066531c17082e705b63d8c7b48f65064608d2090cc7b1eda01a47ac8027005a00cc2448495091a3dd47b882e9128211ac12880d7062a03ec0908f0709aa0cf41ae439b8d820d720bbcc7b1eda01a47ac808903a2041418091e509ea3dcc0338701031a48648b08e15073605dc7ae83bf17ed08d663d8f6d00d23d6404481d1020a0c048f284f51ee6019c380818d243245846ac835f0eee064470a83bf046a3d726bac2dd05c63d947b1951b04ae481a4d9c0691eb2009c01689b298f700d469849b39a9204047b48d2d06423d824c4c043045224d47b7490186e23d8a3b1c76300fd20c612b833b0ec7001c1204721a3ca0c8e18d824c845f1c840c6922d0e3a47fc103832110620904178877680d300d41918f750ec608bc1918f7505d23d8403482e51ec6007c06482df1eca09c46d7876a8a3b07f47ae427184ae31ea034c22f06463dd41748f6100d2045c7ad82eb1ed20b947b1835f040e0b7c7b2951b0a3a03540448301020a00d439d91ff236e45848d5827102fa12442db89b2864735d439d822f06463d9416d8f6100d2045c7ad82dd1ed20b647b1835f040e04641be851d01120c04a7a92191bea3db42d88f8512023c1c03c89889beb08bc06a8df49aeb045c7ad822f06463d9416e8f6905b23d8c1af82db1ec2081c28e80d50602041401a91b722c209c40be85b70b7e26ce28c86791edd0c8e1918f611ece0cd48e643238646095c8ef8f070d9710e47b646b1aa3616c490091651ebd0c8ea7a83228b7310c47b64323aa36147408b8f5b01120c0411780d5006a082c7b685b10645147611780d50192045c7ad8301006a009c01680b30396074c7ae8f691a5e089c94e82e71eea3c1c7b28f6104ae082c9498f6c873f089c9498f06864736bc43f431d89423dba117c22f1ed247ac7b3422f845e12a4016802701ae16e48b7822f093a045c7ad81d3071a49e47b08119020a00d401986b1063a3dbca7c952f08123d8c28c90aa863b00d411794e31eda127408b8f5b01120c040e992791ec201a408c811b005a009c06b86b10e060534380922d0b7248d48b7838d020a00cc6bc8d751aee0fb44d9952f0c223d8c35786bb040e0d7c1cf88310cae1b2c0be8323063a16442f1851c936701a46bc8d770b6e118428c95330cae173c4d955338d7615b2a7cc0690b6e17444d9c9b31ec51d8ea718f6c8d63538c7b6848d1ee21ac42488f6e8d631304a0486030ad516e6117849d022e3d6c0e992791ec201a404483010b7253e411781171eb6074c044830124f23d84034849d0b7200b4013848901ae1d8c7b8910108d603ec7ae8f650d623c1a24ec027005a0364a8c80d7093a3dc2117c027005a08bca98c0d92a32035c24d8f70845f3dd4a7a80351a623db48e692791ec216c403481171eb6022418081d30e0209a41c6801f00660c6c497824710fe3d8c10091df1fde3d7c7b2822f222153d624a849329e954be1448fcd050549e693c803304a10c0618082c3298f00cc8bf4ea19f9a1d4c1be43018586009c01680331ec20b1c1668f651ec654bc1808e5705050c067b082cd1ec60b4c7b4830106e254bc16a8f750ea31b04a6384d50ad90c067b082c71eca00b4161952f05a63da401380d7059a3d8c16a8f7500661d4418086c11d4154be7b082d52a5b12a47ba4bbd891e12ac7b784072a5a16fc1f58bbca9cb00dc698541f8b7e3d8a300c3bb0d5e180219ec6af1eba073418d80d9018a3d94174807502b6040c7b3832f1ed20cf41e0839d0ef247748c0941e8ddf056c0e68105000a42e4a8186eea97b0754033951902b65394a9786e123ba1c340a2800d297a3dd46ef8f6d091a53fc7e1552faa3201f2a72c041225a3d7aa5ec48f05ae46aaa2dc0691ec6022c37087e5248f3da444dc1d51eb2074ca72433b84ae226a031cf6b1eda0fa4246806b012a546425086191eea54bc7ae806300da03e4a838d2d08da0b747b08f631ed216c40e794bd29fd018e04a84a10c323dd4a978f5d1eda3dac6bc8d771e0e085c2d88f61225a0b6c69692631ebe018c89c874522fe3d8c0198037248e441c19d8f58842f0fa4246806b2a32383c20e815b0f3e3d9c7ac8217239a4a5c7b083311eb60b547b4808928b554be255822701fa113c2c394d303f954b6a8c84ab1ede101c24584acaa57038c0b3807caa5344e48bf8f6303fe344e1688d12aa4f44e47b051f1a3e2106aa92c269125d548ea758f64aa33039c0759518aa4311347835273864249caa8fc6171ee954768948288aa3703a407295199eba089c783551782ba50a2a8ac6231ec9544e3118f70a83f507c7af54998e72022c7b1547d8c363d92a28c0e724f9441e297910728f931ee8488f06867b0b2416b8f651eea040424e8d2c842f498c24682db01ce085ca28803b008231ec7af421780d635e46bb91dd227245fc1278f630066085c19e83410cae3da4a7f81d31eb614c439e947321f951469a482db225a093ca788f5e9f77122c1f5845e8ad3089c7ae80eb082e11342228f731ed6514443e804d07d2) (ReplayFast.packedGroup 6 0x3db40348f5900ce0c04013802d044e4c147838f65186a09143ce879f04d21bac418813f0101091663d8f6d02423dd403b84a9002e3d6c01a90f7030b06147b7423982423dd40f58f61004e00b41178f5d044e4c1478382571ec908be0a581211eea05dc191807718f63db40348f59060204140e688071b3a545c783412182960c8c03b80171eb631ec7b680691eb2007c013822f1eca030c7b881211eba201c85b8f06824304840a58027045e3d9403b80691eb207ac7b08323060231ec7b685b11e4e3da4016822722260f4c78384a10e36107c12a8f6f0f3a3d7c3d3829d283e17f2090c14b18f63db40f58f610b620c8c03b80691eb20c0409081cd073e3d72117cc7b1eda07ac7b085b102960c8c03b80691eb20c04013802d23be04840e68f5d044e386c7838fc51ee1052e03b81eb1ec231ec7b680691eb20c04117814b04723dd42d88f271ed20b741718f651ec6477c6be91b31ee21d0c3cf911d1dc63dbc8428f6a8297035403b81eb1ec231ec7b680691eb2041405995192a363dc47b289b305be0b640a58f751ec61c542d89524847301dc0f58f6100d23d64180810505d60b947b48f6303aa0c84681422f80ee07ac7b080171eb601a47ac8301020a14cc7b7808d045e08e47ba82eb1ed207549544239845e005c7ad85331ede146403b81eb1ec231ec7b680691eb20c042d88f271cb63da42df82e31ec508be06a807700d23d6408280b32a32546c7b88f6513660b7c16c814b1eea3d8c3878d2b08b501de0f58f6118f63db40348f5909ea3dcc03b95192a360c8c7b88f6501aa16144d982df05b215947ba8f630b6224bc8f3845a80ef31ec7b680691eb213d47b981eb1ec2005c7ad8027005a01dc0e681d51eba3da4113858707963c1c7ba822f1c363dc47e28f6522260f4c7be422f8b0e032406a82090aca0eac0c081fa80ef07ac7b08c7b1eda01dc7b4822f05ba0b8c1758f651ec63dd404582070b62477c83d422f845e05dc1388f74845f01a47ac81eb1ec208bc7b38143063601dc7b48c7b1eda13d47b98067060246ac38191dd0efe08e412282471eca54241e786011ee9091e12b9520848b07ac7b080171eb601a47ac8067060200cc90388fd1ec608041b89099215a3d7c888828b077e447c7b2423984760204a90422f80ee3da463d8f6d00d23d6427a8f73004e00b41ce8f7529fa0f2c6978619045d01de63d8f6d00d23d6427a8f7303d63d840338301020a0c84122839d1eea05dc8d59219230a47748ff8247083201dc3b1952080ef07ac7b080691eb2019c08282390d9201dca90424780d23d641808067235647fc8d381eb1ec231ec1238f6c873b07ac7b08c7b1eda01a47ac8067060216c44a0827198f63db40f582711ec109160f58f6118f63db4122808b1ec60b947ba82718b622332122c39d1eca03240f58f6100d23d640338301003e46ac8ff82451eea0b947b182710ed5091663d8f6d060216c48ef8244873b07ac7b08c7b1eda01a47ac806706020b7c16c8f751ec616c40459121125d07aea6382e11ec60ba47ba808b06020b6c7b2951b00d23d6403382e71ed20754381814d08b61f943978701031a0354082803308423d741e0872103aa15942b6856f0d5e07ac0a1839c88b7005c7ad8c7b1eda146429988291edd1086a6382e11ec6022c18082db1eca546c0348f5900ce0b9c7b481d50e0605341748f7501aa005c7ad8c7b1eda108427a8f730b0e0dac2b28f6f0a3220a2210d4c705b63d94a8d80691eb20b9c7b481d505c23d8c0458301020a00cc39043cb89521b04104436b8942528a11ac4a1030b14cc2334177802e3d6c01a8033011602347b181771edd05f62d891df024105de25185d10512061433c41219c5a4ff4210401782ee005c7ba81211ec201a47ac81d1011231ec7b68301020a009c01682df093a05f406b950701fa04047838f5d1ee2056c2468f67230a0c6c19095091ed105f600b952c82ef005c7ba84a91eca01a47ac81211ec205dc7b383211ed20c6c0be80171eea05b4016802701ae00d400f86c11ef22edc1de83cb278e1d4485441779eca05f40908f6118f63db40348f59004e00b40bb8489091a116c06b91011e0e20147ae41779eca05dc7b4951b002e3dd40348f5903a2022463d8f6d06020414013802d23ca13d47b984a91a5e1b04a7e8209045f1134081417782fa546c00b8f7502423d840348f5903a2022463d8f6d00ce0c04013802d006608bc90c87010b7608d40bb8d2b031a13d47b1835b1ee612a414480d70b6e17447b783ed08c214641ae85650d5e161c1ce83c11eb908be63d8f6d00d23d64013802d0912123406b8f7101f64404783922f1eb905f6a8d80171eea04847b080691eb2074463d8f6d0602041401a80d505d60b947b48f6306420d7c117823502fa124428c8f6f0cf2183c2b6401782423d840348f5903a2022463d8f6d060216c424a801706d63d94a8d86b11ab23c1c1908d751ed10dae00b80d518f63db40908f610b6201a47ac81d1020a0b6416e8f631ed21c4c1af832109ea20946ac8f730e7654648b08f711bfa05f200bc32318f63db424a81211ec216c40348f5903a2022403383010e021c0c134879f1ab20dac7b291df0d623e147838017000e10840a1917286d701a47ac81211ec235647b383211ed231ec7b6849503a20c0404480670e02))) (q (ReplayFast.packedGroup 6 0x3d743618208830b04841708f6305d23dd4056951b00c63c1c1178f5f1ece10c422381851ed908be020825900fe1ba43b2950a8453018c78382591ebe083485a4173a9da49f2090c071015a018c78381211ee246447b78173042f09648c08f5e82e704847b8807108a2126c8d080d71ec6185c7ba85bf0c2e18742eb8880824302b417780631e0e46047af804104b24d24374876529ae54b447640ad9eca02b409082471ec10486a8a8f711eca02b403982290242123c2458f751ede0b7c04a80d682433d94a758f65024205cc7b182cd2a2a3dc4a8c80631e0e0194117808b235647fc497831b045202b40398017042e3dbc04a80d705ba0c8c7b442179eca04840b98f63059a54547b8951900c63c1c0328217045f08a40b98f63040e3d9c7b280ad00e6048405f924705ba0f3c06b8619061202547ba828b1ede16fc49442299eca129405642178b7e022c49341739eca02b4039817282eb010c11440ad8c4608bc7b6812100c63c1c7b89519091a085c7b7928f234e1ed40568f63012634b47b08619095e3dd47de82d5063a49c412a8f5e815b3db409080631e0e3dc410b8f6f251e1e74134833d015a3d8449782d9063647347ac40ad867a09847b6812100c63c1c7b882171ede4a3c3cb8d2b045e01c493182db052e052c69685db121e3dd404882d10b7e20a47ad80ad02ea240a19ec2171ede3db47b8822f067a3d8416d88ec867b04840318f07251e1e5c8db8207059a02b430c8f75248e344c16e923286470c8439b42d9891a018c783951900ca3d9c1e78f69248e0c84a7f91ff125d085e11780951a5a3d847b88f6d00c63c1c30c8f7505aa0c7412a8f5f042e0c0c5fd90d2842f018c78386191eea3dc416a831d04aa3d7c30f8d791aee085c35682ad0441085e0318f0705aa0c7412a8f5f05b23d8c2469519024253547b583e91c1e361c886857f042e147216cc2d9229908be7b6812106461a9c355822f0c32188c7ba8f71067a536c7b0433d851612240318f0705aa0c7412a8f5f053a3d8c103833c863b018c7839519252508e611c8f5c845f048430c8f7500c63c1c3118f712a321c6c2448065002e0c747b0912d1ebe3d9c1ed83cf1eba3da411781cf0e722a447b1917523ba53fa18ec0631e0e0b547b383db079e3d747b481cf015a0c72191cd791aee0d0438d861f06450d0630f828b024212246bc8d770c323dd4356829f055a3d8c7af8203067b24a42df831c864736cc7b34173894a11b20a6ca911eb9048630c8f75029a3d842d88f6d024218647ba8431086a10ac7b584a500e611b47b18f7328063dc45de856f0ae61472090c14d1ec2018c78386190c460bfc7ba8f7105aa16c47b68073086a10ac7b98f6b0086129423680d71ec6048404a8bbd07a615cc7ae412180c63c1c21884351ee23dcca8c848f28b654ac090414daa2644e47b186191eea0b4404582db11da091c7b680631e0e44b47af804122fe07fc244926300ca005ca8c84a10c3e34a47b783ed0b7e0c8c38d828b29b654a41c083890e9e1d548db81870d9a053490c8f5b02e620a2191c0631e0e44b47af804105b645fc0ff8745227201946bc8d77121e2984a788f591ece4974a25811f1eb5091e16d8246860343e48bf4227859646aa031c6cb00c63d9489b844b1ee254641138f5d00ee3d64a148011891a07340ae84f5060200444bc430182ba0c02031c44508963dc41138f5d08723db4a6e80631edd0c060e684f523e109c67b68f6104e23d7c2548f751f8a15a478342719f1e54b2123d4e522fd0636252820b2a3200dc1f383f107f23dac7b7848b227216f47b18d7f1ee902de7b3818d1eca0b6c123950d01c60c6c0388335045e3d647b880b7084a030c85c40b78202122405b8d2c831b0b3c130808b048e5434071831b00ca0bbc0c682591ece3d7c19a950f041a3d64138807d091201c400b803b00863dac7c68bff1ede12447b6427187821b84138877506b6385a138c0170dc21b9c3ba87350eee3b0ca818f5a831b091ca86831b1eca546c00b92751ed20f04138818d1ece0cd419b832d1eb253bc377912e84e33da47b180911eb64d9c1af887a831b091ca86831b2a36005c1ad83111c2e1de40c691dd232e53bc1a08f58848f056ca7442458e8a03f47ae81011ee208e67b3822f86360cd41978f59297a3da20f5c257058e546c00b91dd23fe0204418910d063648220c2c4950596546c0c28f63011607ac7b091df252507ae7b9920d24fe3da419a8f59221a13d40ea8978830b0b2ca8d81852272477c7b04185a526549a0bbd1171eb5052e17488ec8243534c7ae4077802e4892034cf5d1e0e01a403b947c80d302dc03480c185be11aa05bc0951ede12442dc407782b602dc05f801700e23d84402922f04ae0c6c7b48081176e1b9c1df87352a2215bc09040699eba3c1c7b280690912035c0a58f6102ee030419e84b500ed03067b483c11e0e01a40ad80b701824a247af94710e7252ea0bbcf5d1e0e122403486c1096a15aa0a5c069245e3da425a81218d8201de244856a80d30ba41758f61245e3da200bc03518f63db400b8f5b00d21224248818480d3005c7ad80691eb20c040828027005a01dc0a581211eea05dc25480d703d63dc488080c301f63d747b28f0702b648fa0f5c1eb045e3d720f5c239029604847ba8177064601dc0f58f6118f6) (q (ReplayFast.packedGroup 6 0x1cc002800d0dc2458c120831b001e1d2c0568f65128e3d8c12180771eb202e4856823f03a23d6a007c0771eb2001c7af8201000a0034370916304823d9c039803b01b2018c783806502b604fc7ae87e507a2003a006c0071ebe018c7838041000a01dc7ac803b01b201ec0ad8f5d26924402003c00500ee3d6401d80c700c63c1c00b800d02b63d7488080810dc206347b580070e8647fc3cf814d011602347b18ee71edd05360318f07007601dc7ac815b1eba44040c68f6b221a036403291ab030a10a47b68c2f2691001e002803b00ee3d640318f07001a056c7ae910101021b8400380731ece0f4491c8240800f018c78380072691020603980631e0e01dc7ac800d1ece056c7ae83d1000a00ec06c8065002e35e46bb9163001e1f9409f81d104821dac7ad81ff1ec6445c84c873f03560aa4356400f811602240078f631eb648f4120400d800a00ec06c80ad1eca00341df92a3000a0202006c0ad1eca001403980771eb200ec06480631e0e02e400681d1039a3d6c7ae910101021b848b1814d1eda3f147ba8bb70d820c6c1dc876b1201053601d80771eb207347ae910103a23d6c00280cb00c63c1c5ff89891ed5020601d80d900c60204783400d800a003401d40b980ee3d6401d80d900c63c1c045808901723d8c7ad923d0e8102b6002807300ee3d6401d80d900c63c1c07e8f5d039a1d047b3831b079e02b4045808923d902b603b8f59007603f47ae81cd001b03640318f0700ca1f943708080800b01cc03b8f59007603640318f0700ca095c12a8f651ebe3d9c08080fd079e3dc47ae815b039a00343f291ab0dc2469c70680ad1ed6002400291850476200c2158f6c801b01dc7ac803b01fa3d740e680631e0e056c045808924160032056c03b01b2018c03e8f0680e701dc7ac803b01b2018c78380651ed207540398f6501fa3d740ad814d1ec20c846de80ad1ebd053603980b79eca018c7838245007501ce03980631e0e02dc12c825703523d7c1068f60816f00ec06c80631e0e019403b8f591ed2075405b91ab23fe1f94370814d1ec20c84418414d80e6018c783814d00823d7c106803b019209420a6c07300ee3d647b481d500c63c1c032803b01b202dc3f286e10192005c8b98a911eba4a240b98f5e816f01cc7b480771eb200ec06480c7002e022c0468003001e3d8c7b780b71ebe083c9ea8f6b03520534370916303d64a247b041eb864209020d4c03b0192018c783825704a23d820a6c03b01b2018c7838017031a01ec880814c816f01cc03b8f591ed2018c7838259016e3d841908878816f5264039cf6900e602dc7b0417d8b0e0daa0b9d145007502de05b808b1f8502de18d80771eb2075401d80d90192018c78380650fca46ac370872f231a05f405b81731eca3dac10b818c82fb01dc7ac81d5007603640318f0700ca005c7b8910102023d747b28937078238547ad95051d8505ce03b8f5903aa018c7838065007603643f286e1018e031400b8d791aee12ac05b8f6502063d9c1968337024245147af4121841a42ca05bc03b00c63c1c07e823880e70c6c03b8f591ed2075401d80d900c63c1c032807323b636f412b8f5f1eca02b600687e5230a1b84002807c801b00ec03b8f5901b2018c783808b001a3d8c0a2927121423dac3738e0c80e70c6c03b8f591ed2075401d80d900c63c1c886815b1eba440407e8f6504ae01cc7b584291eda05cc001800f10e20cea039c043031a49f4370800f22c6090201dc0b71eda129409080b71eda01cc01d8f61015a018c78380771eb207540e68f691eba42f47b1817d027e443441b85870b6505f605b8f6d00c63c1c056803b1ec2095c09080771eb207547b48073217a3d8c163951b02fa1ba43b282f50c860a2c7af9105041505f60318f07015a00ec7b082572a360202090c121016e3db4056803b1ec20b1c0318f0704ae546c0be8f6b008649f404694f282fb0484056803b1ec20b1c0318f072a3601940be91ab016e3db40468f6f093e2ffa0bec0631e0e02b401d8f6104ae05f47b891dd031a3dac05b8f6d085207aa0c6c043269104860908f7102fb02dc2dc4121a9ee02de00b80b7017e048209fc31b002e04fc39b40b7816e3dc40318f07015a546c01d8f61058e095c0be86d4830b005c0a094e682434894090417d8b62547a090cf59015a00ec7b082c700c63c1c12b951b00ca04847ba85b1092a05f446688fd10fe1f9400381432911048613380b7882e02b401d8f61058e018c78382572a363f14138848d1eea02dc7b1809305ca035c0378f59024221040b9c0650fca46ac93e8c350dc247fc003808102860902090c1d502e63da205bc03b1ec2018c78380ad04ae3f147ba841704e2005c05b8f690242539c0b9c2eb002e35e46bb81d1039a3d6c7ae809101ae184c0d486ad035614a40c4412180763d84103808b091a018c78380ad058e095ca8d8065002e1f948d58c350dc247fc04082410286539a05bc03b1ec2081c045848d00c63c1c05682c704ae546c0328017113646ac8ff82410642539a01dc12105d23dd405681851ee20b847b1808b05ce3da4161951b00c63c1c1178f5f016e123ca8d80631e0e49fc0b9820d007608c205bc0ad030a3dc40c68f6d0452018c78380ad1ece546c09082e905c23d8c1738f69045e3d7c0c280d5082e113c93f80b7066e) (ReplayFast.packedGroup 6 0x3b32265c4c50cce142c2a0905526fe205c40a881f0f7e1f1c3f190db237e13ec2658575009607340aa812701d61c2437c467d80f22e642a18b648af73a0492084ab0af518b6186880e83d7155c1c3905d03d5187629f8171222916b62ab90d88a43151c9a741418cb24b2209ec141027a454a27cc593286d10662848c98863f17bc85242058a92049436d90da8353197c7814079897601e20a2c3b31d2101e603c810d8c5a2e0a03cc67d14c218745d681a90a421e9c40a87c720d220743a388170c4a0bbc32c84890aba15845c193dd171e2ebc33384c921e213e427d81d505ae233c4698ba70b5a16c420c880d04be096c086831f008208148a986c900f21c3c0a2467d975a06a429087a7102e1fa431288d111aa395c55c8a61174e4a0c5d0461d975a06a429087a710421e1c31288d111aa49345d7856121a6395c5a98ab914c24fdc1c68e91174e2ca41a88745047640ea290cbad0be2148433e84fd0e4a148433e84fd175a2e0c30e8b750f4e205c3df8b6501722e82290cbad0a6e15542ab854f0afe160c5ba89f916ca2e3c2638b830a021e9c40b87bf0fa246fc86d905920161482392d24d175d19f65c188d511a2163c2f88bad0cce1c945ba8501249a2ebc2af8e99171e07bc4b8867d13f11c962f88bad0c5a493430e8bae8c5b2eb428489708c3b2d942aa865f175a06a446888d50abe52bc74c93dd171e2e0c264853d0cce1454316897113f214248339387102e28643e893a10a4205c459f41a98f8206a45d68b83175e2d945d0861d0a2a2dd4205854726b91876353861c8353161c0eb87c1175e2e8432d85ef15722d9435485dd170619b4392855d100a06a44018b528353075c2f78ab916ca2e840f8897113f21ca45ba8ef31db606a44034729881613140928728900f1a9c2668edb0a6a09048e2480596ca1a9c2a3854b16ea27e477984cd1db6069429a83f32389200e5d792ab0f32219c395838d25c60e4c59f831106ee05b40c189f90132067a392cb830f822ebc9558ba10cb62d942f786a90bba23545c7856d0a7a132406a872516a64c1c3cc838d07261f5c59f93930a411c963e0856d01aa2e0c5c784c916ca0d740eb85ef15721aa446a81f112e227e405780990e4a05b40b88b3f21ae0e841e88b29239a050c7bb47c196ca157c5c7853d17064f745d0865b0bba2eb43ca881720ce25c230ec61d0b1d1e9e9098b828f3b4dc45f4418d870a06323c9c7e90f7e169434b91888eff073c4e7429b8132152c839829a8ef312ec28b4777891e4b721a4c34706920b9c1804775a0023f640ad8f408ed740a41af902e8ec70b9c128475588ae1f042e047518b264c9a3a1c65d1d551d06334873f8cb2473a39dc3a509391cde1bf947a8e431a24186880c8e2b12342574713809210343c9809c8e0f164431491bd0ba91c0e2888ea48ddf17cc47046d58a0a484a365c3930d6d18b635580cb0192031c0628e93096a163a2edd0d3000d16ce11082310bde489a2c2c6d71a5115a625482eb0d8216142d9862d070e072436585690bb60244869865f0222501c30b81028bb7161431683870bb51b2e2c2862d070e07247a9862d05d61b042c285b30c264e02358c515026d18b617586c10b0a16cc25483b90c03060c2b645db8d8212a41388a9e8b77123440345b9839a079a2d9c1c52876472a2c2c5530aae49ea2b4c6c105d612a469790bd01223544a1d919f0aa621ba0b1c163188d14760b18c0c893f05848c1449d87be0f74235d3050d85116e7a884731e9d10964258fe0884303240fa441f81e202ba1fcc60325090f9e238847712890e7e0b18c47226230321cec1090e0d0d0606281fa867b1dec31685a2866f102c9a3432d8bca17846904081870a0202191c11103110c862f485e516010c76285938686130c2418e8f3104aa3ffa18ec25904a63cba184cff91e5a095c7fb42f586e2047a170c5ed04f60e0415f42db8bca177c64e42d98bbe45a2154cb8b14b22ac49418b8c852f2bb448783a1022e44e41a642718d1a4382134c6071a79099e3169076848f199c5bd42458712070a0b4c67f02d21c5c40f4243a42a0dd2120c035004604c2114d2590452143c2888cba847f4d046664239812a128406b422f8d520f72114d25919c649642868cc2842f085c4e289b509fe2702113cf4d044e3e5c0b28f20844f057c0ac8f14842f085c72189ac842f142c4d44201933a268428589a483d70e1c75b41a9822251920c6c30307b9061694b8346824301c4090417789923aca0b9d0a906ea05b4884414d8e1204a209fc10b181502e628080ac816f17b46f440ad898a102c2a384dc810317bca3740778bda09ec2ec40738ca619141a2406985d6035a031c1350df900ee8658308802f04449e5400f81d2089a006c97712fa0e541cc897e800f0e1c1f04005800a001c7b082c705aa548a003c005000e3da416480b6800b00ec00294fb000a018c007803b020600342dc400f800a00347b6803b019604047b8848b28023dba006c0771eb200ec031848d092a3dc488080691ee9001603980051ec2001e93a803b0192093a002c07300ee3d6401d80d90192018c7838017000a001c7af8201001a1b84373874b22c61cd4120831b1ece003c0568f65128e3d8c04083bf07a23d740e68ec31066064404481768103018c78380071ebe080401d80d90192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc341b1838f229e41b41e2810b032e05e405d854c8c57151c205867d0c5218ac48a92528edb14843b64d3b84c200c2694c28928aa0b8c3614cd18036158425a92ec99730b8c345821d0a5e508a63dc0f30389116e6c0845b0061231629e9432910b115c63d4873870a0f92429c6650e7d21461c08cd0899f0e0c9e084ce908f0e0c8a348338cae1b5e00d86d6815b4c9c97580ac8c270dac2e9445b8b3a3cda194c5ed0d5908ae343907c82d30f4c77740d399724892068c45b1e11031e1f4840c80e314240b4406f898a1d0a00dc01b10e501b62f288b480770e1c8da402b8bc24652014c2531a95009e13886d080370ca4423919b00e201bc0368027070a0c0c2f781a9003635dc41990a51a52184c320863906aa23141a681f1071a0ea4184885310a1006e4238385018e006c2ab8a3909f5009e01384bb0aaa15fc0154027a3360344063801b0052034c1aa822b1a52009c30f88851c9200ea309c07100da36f43098f1104a63c4a309c25504b23eda069cd3b01a6009e00d8027026200a411588472336187c4428613118a36d46d98fac8c27211c8cd865f1bb624b2069c01b004e34ec09880290456211c8cd80d3018e34a44428dbd118a197c49685151db60f5c2b690890c264a1269dc847018e009c00d81f1125a04dc8ea916690a701c4037806d1152214c6f282571a75214e0ad81551a6d2146428920310a5138e287812509c536f6038806d1f523c3c12b8faa9b5f3edc78982551f55367663091d49b0f140c8df4d7d8a9e09c26bcc5511da935de014801b046135d61c191fa9ab3458c370833a9aa314640bc4d3d871e413c82f484786b2211a46bc389057122d6343932e8d93141436448af816601f233ec5e50cf922862f28593264922562f2873e908f211c45088af11ae22d4036806f0036009c26c81370dfa075c0388894916b01bc036801b004e136409b822709fa19a483188150f8e22d4696c4c5219922be45788d7114201bc6968d3d083222d269ec06f00da3f7c038806f112b225445a834320ce0e3474b4d2d8a2a0ca2579c4e915e5342668490209a5301c40368af89a4f40848068d098b62409a681c4bb0c49166e26291f28b3316642cd4d0184b23d0a496c5551259254e0f6895299a31a442f68ebb1d810dce32b837328611cee1bf83a5279a1cea533c6650cd2299a327c2e30c9d3336228905a99770c345924cada27239da64cc549024a436a641c3af1cf931ee47186379de218da62ecd0d04ca30da624c09101ad14be29784a11a11090e12190fc986b0e041ba4c2f8a2a08a62aa84f2842f08a410b4c0b89923172425c68f0cae135626a84d30071109642584251ef611fc7f24a098d8615b2503ca07142628245058772950f14042858a869803123c25844e5a29612ec2724bff80ee128c7444bfb80b208c24ebc54313ad1306260862497ef1a0c3448c48977b081c166826c975f2ebc0e581d11f9d2ebe7f58fca975b3c6c79581cd1e312e9e2f6859f04f217525d0c38104f629a2121c24306f92e6625193a2971f024c9464b8386fe0dd25baca6516cb089455e405580aa10525a9cb870a022de2189c31325bd2cfe0df81c90aa643f2588c08b058a46aa271c5470816138c9934835894243fc01a883495df2bbc65685e916212bbe2f385e515dd2ca62f385e515552c0626481710ea92ae61c489fa9523032c0fa4a618d0e1a2459b49f982e20d8a4e7c7e31f7d265e1c98996936740948218253207105460708150935b128c23349a9811e0ada4d2d3090771265e1e28997103126869308b78931300d4011813892ff17849ef497d8e664634392415188e6122c0a8497992e627ec0928b7692ef0e3c5224363871e0d8a4b8c1df1a010d263298348928f143c64149458bbe32d2242cb9513ea077c5a742d385120ada167c2d3059e40a223bc47708fa12147c8464f8c92190432786552a39250608c9208830f061c29a493787321ada497c9cb0cea3002394c1cb0e5114862f28520821b07840864297862a0a5a24fc1cb093d0046075801090fb03ac43e46b38cda1aca494c3872761249e29e919292071a446934901891e519a47ec5eb27d123b61c392d691c312448e448d588e23eea469c48d1a8104ae8ae812a91a3036ca0c41c186060702467c03d28b921560c990ce806317ac42a402580620092418c5ef1061226e34694ac910303d4711487f87624c4a3b9c65d0ee521ee1c1906e90f3177c99c48718bca50b2420c54f26c120ce7a991ee804b00740124831870a3b32414c5df25f920961bf93ba901f14ec668480786fe4f3a402c2210462083ca36480381e2388a3e0c0f124351e9e02e90e88e530374a5f472583a25102387c28f28891c0e1c183891fe91be617285d11cd5093e173824e8cfb150c205850b1db1147e28887e121e90f9e3cc91fd0fae0f9c28f410d9a02265c38140798cfa2eb45c1866700f22e642828eaf021a2d4c03c8b9903c225c236dc5ef1bd11b161c7862c8b37164c2cd86c482d3050c0b4410d9742043432d867d175a1be45d786db1572179c96046f997062eb433e80791732234446a87250e1e1be2392d3dd256e158c1bf83a521a60f840eb86c88e1f17945b246db975e19f403c8b990cc61b6c1c692412442415237cc079173219f449846db939e2eba364d1d3242513ee2f783030b66) (q (ReplayFast.packedGroup 6 0x1a0c8a04eb3a96e3aca755c3871d550f1e2a283c6866f179419b50658a72419218ec54106391dde16587769db3023c76c475581c2495a349c5e10ea90b6634282d884cf1a4c133439d82ca0e72859c0e92a010ffe1ff91068c870b14321506d8bda52aa2e2c53d0b89116622c94229a8b12346a248798a8e21e2438c54710e13b369e68ecc9e2b452478a4fff9292485c4af4dbd968a31845b08aab1b7a485c5984c21a58627ca4c1c53f16b926064c085010a1e260a4c0c9810a1230827f9c5ef0351247e1c6891e9fd73fac7f984689caf017c20a4c818a7e1d0263fc4fd0b1e085a62dc28d26ad302e1d88e5697bb302c62d4a2797ba289c29e8a1097bb14fc2a58c9c944b07c42ab9167022250ea475c515144a1062427c84f11d526764ce850918fd2f6e5b1854716e52896904914909a2363a50bc5151de61574837841108d1282e512854b20d9281e5038fff17b9281e285850517b51a5650586950a9614fc64046958d2a282c50b8a06a1570b1c8d450998cbe17bc3489053004d4226209805d09e52fc6334866517e13ffe2808bde9e27242c86d4cc5870200d400f8ecd04e6035a4dbce43136d309603c8b49166a2abc90b8b2094db1a243428a6c982f4d6c642853d1989283e6128547182d26be50789ae9d771b047894a1b893a158475d881a935f3ffc50d499b933626ba655d41123462dba645ccaf0a8e3352543c35507b9287e06480cb03da0ef42ed49d793ae287c2a38a1493af15242a58c8a93a7275c53b854513a5283e2a48547141d27b69998cab13d927564ea8549150d41f64b6850916fd1f3e18687ce997b32f415c507b9d862a7a839c0f1057941be7f58eda944b289429e8a0ea0db14fc64d4c37986e150c60b46b58cc61ad2833c1350009418e31784dca0c3153c0c3505d969a150c5a24ad38d121a14569504f8cce19945c0504d81e63572824c2fb03e60e141f050478cce2daa822c05900ba072236fc3b30c163a42359c5430dbe1aca821c557219529ce188909693ab29cc2a589d4950f151c4e94a7f950e29fa7c6cb3907262d32611cc210a0a308a721c50b1c8532fe2f08078997b2fac15e4ac3819607ea3a9c677274e1d4c1be45a18b422b0a4dfc6911b7926f67c689bd197926c64df8cbf0a1226c24dfc50f0a0226fa813c393260d270e2f88e90935f270c28589aea04b17949dc50218a9e1ab2805d13923020ae27ffc54b19093fe62f48ab49fef385c9204f758d123dd27f9c4a11fd53fbe10e85d69fd713342a88187022214d250bc53d142d13ee1c284fa9fcb4b34a124fe187663f3a7efd04516d13f3e25b84bf01ad29fe53f850515013a861d980d69cef0eb406b4185862239dc0c28ea097f70ae45fd82bc9f9712e406b4fc9803e029c59f4fc5a8d213b27e1ca190f293ef6331853921853ede7db89650a122daa7dbc5010a1e259a3cec4cd0f393e5e25492849f2314e43644f8f8d124d4214dc5e905350df618883af069a4a5c912837d00663fba7c6c5090a0226ba7c5c31107064ea41d78f89a52e0d327c3c3af1ae93e161c6883a8f3b197c347879c9ef71a0c8814f778d061a146904f758d0a30f27b9c38126b13dc69789369257d3dbe0aa93b69edb0e141384f6b8bca05027b4c5df26c53d9e13081c087330e649bd400783e2001a0f5c1f1233e07aa7b2d155102d3d8e2648dd29ec34b941a64f5f8cb645aa65cc6030bd632e27aec5ef0c06217c73e845b05c633427adc6030bd639f432486450c260dda7acd2410c060bdc74047cf84ca1f3a292c65f272d0d9e22b84c902e20d9c29240278db6197c2ac8383004d3d4e13293569ea30e344924cb99cfa32e422d4f4f8fce1f349ab4f4d8a8a24c27a1c2651c693cbe06481fa9e1b07b42b2801b030652d2785cf2f1e1611cc2388f869e17411c23f8f8881a30344786847108fe3c2a797cf8b209a11e48244f2b875253247614f27800e3c863b883e49e3729ac2c7491d8756247278cc38f03c23fcc3164f15a15e4efa789cef125f23a62784c3a5296e0dfc7554f078abe19dc576829703113c0e1d294b712523c0c7288e990d853c0e1d294b712523a649ca85650c8a126c47e94909de3158470a4ee78cce1cfa5c7c0f3015d0da61b4845a8037006c5c74c4980363122425c01b1095135600d84d48e77006c39d47a780361e9a235c01b08d5201e00d88068627006c18941eb803607aa24ec01b0939161600d85848473006c11c45db8036176a134c01b04d13b8e00d91908183006c0604069803601a22fbc01b0bed3b6600d94b09dab006ca304ecd80364fca17dc01b05f53b0e00d93029d77006c9864e9980363a6275bc01b26093ace00d93e490f7006c43d4cdf8036337a3dec01b0f79247600d891c9d57006ca2c481b8036206a74bc01b278d11b600d846c9d27006c8894e5b803642f272bc01b1f9138b600d929c9c4b006c72b4e218036389270dc01b1d25385e00d8e1a9a5f006c6974d4980363522061c01b0185385600d90d281af006c06b44b5803612d201cc01b0071383e00d90609c1b180c744827b0ca636041b5837a9bfb1fd4a1b4df584f6116a6dec5570706318413880189aef07641e4491585c639f233ece21273202ba2a6c01b070e154c30185eb10be09c431c863d0ac639f42e993030a660c1c0f6945f12a650eca318624832f) (ReplayFast.packedGroup 6 0x3d5e35d8f370ba5271e33289c686870d0c1bb44d584d21752201c4d508052bc65788f569feb0d742694ce58cce19946724fd38c523caa613c5930b69308e61185010a16309a79ec5e50d3128b62f285e715d5109679e842503c228b27e0d3530be64d9441c4f57995e17a45894a058642326a4e2c5e50bce2b624ccc65b270910964cc8f3d14090eee1dd837481a3101c0688157084924fe4e2893e897b12f42c744d383ea163a232c1830aa6134c232853499b303541dd4cd799b2335c2f98cda9eab1a3c8a34c858d065032572cc850bca179c572440388ca100a7a4d4a90571321657b85e919093d163a08bf49997179c6654f3d83b6076463a4e0f8ca2530470749c5938a077c4cc4f338d1e4082795c65b261d1d0e9af8742987f1a1c3448c3297b3143c4ce48918d1230fa37fc0371fe91bee0e581cd0df6224437f4407880e2f647e04f119e1e094c78842e785ce512a78ad1f70e313b3e2a5935086874a5c1a14df18aaa42926ded03902be3f6236ec5d50bae025436b462da0aa1b743164b8385fe0f3c1418b829a0334047a48f3d04ae406a680d02d1a0240426bbc1f31d311d861d585f680f70be43b0807a9a5b03240fb46378c6e47a2670c03f007a00122dfcf451eae16fc7aa49c19382338c0ed8a22993303541de4c81a68a19ea4f0c9630a7a25a24c1c9e10a962b92272c55509e643ec272493b9276152c4c1416b899a05ac1f9853497a3198c5c342e985d21b0a5e7cbcf17a1281e50392bc867b19ec40b917b0fd20cf25eec6890e812dae344873e965b14043b64b218126023c15f49f18bde46c24f7c5e118a1268e2a1873e927b245c712948301ad1a5634b86948c9f1924a2a864f0d8524ee4f5853d13e123ae7218b6b0a0a2dba406d2a717b91b16342865926290c762f0831c82d71334670407180f201c40b5895c80e301c40b58509164118d6342873e82d705ac7db807082d705ac3628071143225b4334867b22f613f432c8fdd12c6101445a8ef312d105ae03884fd101a142447586690cf6205483488170d8a1a1432c8a19252a05ac6488ceb0f2a14f42af8cdc82d719a432c8fdd02d6101431a8ef316b641fc5bd48eb80e214245a44885881622123bcc93b0a0224f2362c77911d619a432c867b0d8a205a49cc5df0bc2268a475c07111d61424a4548eb80e214243bc84fd0cd21a145bf85df1fba101477989ef19022dea406d3d700e11de60388fb700e24f5c84c865f217231841db868f27ce020a0b5c67b102e1a1432c85951fba2034202877880e301e4038895d02d601c433f88170fd22934a2691e9164d05ae038816b0cfe205c32c89e529662c720b5c07102d62c9c33f8817163e148458e416b86ae01c447585ef071205ac85c8b25165a07843318b1d0a863aba475c07116351de626191ac8d8b24e4a59896288331d149fa8624832f095c855416b8352434c0b58ece80e319a432c9055102e01c48658071032e2dc43349055102a1f1c5bf8d2d12d9065e03888eb0cd241544108787102a1d9c40b876f22f6196452e8b7f217a426455a8a190da24fdc1ca8dbc82d7110c0c5407191d6106403885df0d0a27b495e40718cd2415440b87e911c610148f485df0d0a197c362856f0aaa065c9d09267257a14fc0b580710e2f250c112894880e319a482a88210f0e076403883c882d72abc83a8a5680e319a482a881f0e2e050c038816b024609646bc8a58832f19a482a88170fd2238c34285df09b210144108787103e1c5c40a87670ede196479592bd296614fc0cb8b37166a257c6bc814303b25122362c66920aa20843c3835703f23084803844d1e661b143bc4c258a8a4af23bcc96712d63d3449c46c598421b144f78a5704b235da362c143239a3f4a20cc8eb0cd2415440a8767102e1dbc6128c9908321de400c86c48ef3415440e8357071217bc86c87791be2318404d87af1ed137c6226818a883319a482a88171932177c3428517083225ac18e89649933430c5b5441986ae1062612c66920aa205c3f488e3080a23ac40a87670ede32646f88019184a1b167ff86c5154e41d45274df1871217bc8694c9991d619a482a88170fd247a44108787102a1d9c3b78c9900323094a4f8fff0d8a0784553908d149d32662ef8685257a19a482a855906ae0e2485c8f151be232644b5854312c537c640a9069252a2e1a64cc1431be21b6a475cb4f0cd2415440b90cf16921efc47589e912c232645a348eba1ae23ac5a450d7a19e280c2ef86852579433e3349055102e1fa486790d6a1b34abc7678c60a1af2d3c8f48a51044a2aa2867c669219e2d3c2f7838920aa205c3df87e911c610148698b49168a02e45a350d3835219348d650cf969e19a434285df219b417439f4f8d9f1a2e72865c9f529662d82861c52116b510668e6841898434cec61048eb86a623ac4b050bd92da1b1459d4dbd8cbe1a445d28dbd0abe22d45c54c258032309285cc68b0db53cae4f789e912721b144f34cc5805a3312013c691004d35161d28f2a908f1a44423462b8a1618aa4a9c38512a530060768c00925f199c497470f81b61c3a133c62704cd0ffe25083fe99e703ac6a245bb81c616ea4a0c03519e5193e1b6864e86730ce44a0413d80ce04f26d5c1d31b551876344861c9d1b1a14746433d8cb60cf22d7c0e10b5d35fe2458d7ea16b))) (q (ReplayFast.packedGroup 6 0xf5604285eb0c0619f43458ab516c227d404c897f03520fe45938a5d0c0608645cf907504760f547c1497f810a0fe49ed8b7f26e62dc42809055102e1efc78947198cbe2a0a388d19f0aba035a271cc170e7d085683690bd1e62007c0118d790172194c0c48ec0817301dc5ff8466810b021405c8ba514ca2da42718719173a18ac5bc85590cbe0e1418181c1106209c436d8027042a1264388471989c6275405c451f88162de2271c085174a2da405c89fd09c62e742a585e50e322d0c28f80790c562de40e0808104c22e4c22b8e350ffa45ec36a8b868e331a244988b8689c702145b489fd0a962e942f280b909c64aac28747119e2a1c7a271c9fd16d22e944ba84e316f2197c53c451f86064992287d1c30e7d132e1aa803a810b02e40428819102e1fa440e83850bde0c0c265807911c61c447b485f316e5132e05c80850a3e1c640c883bf0d1a1b6c2878b5916be132c5ad4863a3ae4cc47de450f8172021428f868d0db607041818719106217bc476916d0cc61264287862b14aa259428882690c4a111c680450f96de143c4b547198606441400347119032205c899881d070a17bc18181c101023da413085f31c6a2d8c22b8b8c8a3f1c449ba8f6b13d62d7c28f89628e230e142f78303038220c45dd88630cbe29e40d4807923721c7c38887190bbe094c52993df13a1218e4f68819102e1efc7b589eb16b2258c4318b5a810b02e45b08df10cbe25fc2ac8f6d00f217bc181883101021b6c24c8b8b1f6a115c042497f96c237c44fa897f172a147c4b6497f8cbe29e44bf80789be30efc5b88df103223b3c5ca84cb16fd3b3e4ea8df196c22dc42a38819102e1efc48590db16fd29e634685ed1be127568cf81f10bde12ec92088ed1a5e3a0205cd0e113aa2bc45328b6916ca02e45ce85430f8b099c7e9873e8173275487080b9227e43844ea8a6516ca099c5b48af10cb227f42a5909d1f8e2eaa05cca6516f22af45b4840b10b61fbc3e280b9170d27564ea90e120963b3c2f38819102e1a0c32c90e914f215641c3911c94f3206440b868314f13b3e4ea913f1d9d447632f8819102e1fa4a3f91289d9f43844ea904b1032205c3f486831d9e44c45294ecf9032205c3f486831d9e44c44e8504b903245ec34186591556179482591871565412e89f911c93ab438482589d517b7206440b8cab0d064d424ead04b17b627525b9cb6308162dca5edc819102e1fa4941868317b64d42870cba5156a44bc32f911f070e1564890913f16c243845ca511f956a198c341911f26e61cfa89fc1f112592a0e2ac827094f34dd49a84a3b96f22da43158b9c93ab206440b87e90f7e27541c385571476295452985210172529403c948d04e128ee53c8a830a8e28ea4eac9d5147544c642d8405226144de943893aa2631454779893b26a14476594911ca25f2d842f4814116c2151c5b8504b9652412a896c40b0b55412e8258140a1d343a452d512984e201e2890c2711431447e2f48b60a23b05044ed854b1555139677984e49ff30e1c5434ccb9ff22d842f38aaa87470e341d187ff1f9e1eba5dcc0330311255e4ab8ccb177144565168b94a2270e1c7aa511195ca3fe42858a2d19413fe62f28ff8a21b429c00d4f8986223e241bb51098be24e927b1c4571ec5441e40f87e3194a31547df8a10a20b0e349015063a6ea0502656c67707020ebc65693a6a07b1964831881720aa189c81e50638f7e418a881c55f0d2941be29785d299d3180c748464b8a2a33a21a4c6510c960d227f5d06f1db63bcc1f98feaa2034feca624241848235e287dc56b1bf231125ecc3a11c7d26e64dc93ee933b26745ec8501133d43e61d48677093943a69dc8a52a1c3150c0a050d9897a1cfa66fc27f19bd18d631a8078a1af4f6c39f4c258a163092869c35515f1433e1bf83a51eb5432e312858f218707cc134424184823faa85ed06d00b60b82831d0630f2942ae2a593289ec33d847e650a5a2725052680d1391a01143e287876c89c7138c28786290ed9290e5948a429477198c34188190e7e205c52193510bca28ea80ec50721e9290e52185e914f13d2e7a5901c90671a344195099814a4bba83fc4c101ad171613285c49867307422b8c32a05b126481650758d52340a816c3ef057927664ec8a7d01322922810c5631c293d3e3018fcf0c492a367a791e88c1f17bc3608cd08c1b183c30680d6927b17bc49e44bd897a2a323b4c7950ed2514a2e2c1710b89406e2f5913e9eb31a2c8948d28864f19a41868326958f18a43328bf11e5608945634c9f8bde032417e82e3197928a664f8a290a7a284a64fc54b0a7e327a6fec2251e551a4e0b884c90d2533be2ca93651bf933a625a858e99a733a466948a1881622825fccf590c062a061d586759f9e3a02339c67317c619c45fc46738ce619d46774a7595fe026464a44bd8a72150c53a424da40a12f48484219849a1ce410c803089ff29fc54c8a8b09fe2a1253bca9714ee1db45404d818c0617ac6c085d30c8a24523e7c5e30f9d404669683e0a00f278c2a28b0a922b08b448a8f9a9fff0bac1dc4ff58aaa3fd25dac65b17693e6e1da8e7c8807100c01c4f1795f6322404c8a1c8ec73e6c78b42e984a21d8c174422d8d0208b43614fd1882635e27d0c5d50bae16742334f31a0da015c17048a991523e8479881571fa1) (q (ReplayFast.packedGroup 6 0x4dd429e85e50abe091c7488a2713d219ec2f8859508ea398a526c97f06a528de2f28a3700f21a144fc4a378a1e0d4c444897f875e33a2287c50f12fe27b24f4ca27048e3f724bfc5e526ea24ec266894311ce23b24a1c4052359143e042851f0bca05044fe8b57067a101428786870c4e2e4c33d84cd1de6207c8d684fd0fc63efc5ce48899112250c51b88890bca0cf4202840b12fe27a434489f9a09e1cfa4f4c9e713f2189c4f449f98e7e199c59a497f96661a24823873e928717944a1897f0d12050428749e98cf6298440f84cd1de61f8c8d684fd1f7e2ce24bfc54b246e27f228fc5e513da050428f833c9287279c9ef8b42911302142f289e9165e152c344873f0cce2d2231ac60307331b7c444435386a6250c4bf8635010a01c44f6937512762c74334867b102a20843c383990abe2da21ccc399072a2cc49fb82151555250e4bf863506a602140388a4d163a19a433d881710421e1c4a1867d24ca0bbc30c89f9078519f65558b290cf9250e3b780851286157c4e34a4d8c6a2da44bf86351032290e40a9069252a2c724bfc635010a2d1231ac63512fe28de4ea937492ff18d42a58353146e021403889ed13ca27f440c8395102a20841cc878713ce4fdc10a89da8c6b17941a9833d08161f141128141010a01c41a88a430e8218d434482191ce208ec5b9897f156d18d62f2808500e218d45b2821516f1290e0428071289a2c7c10a8b190d12435a51bc085146e152c4f44a37946e19a41a9808500e2179404287c5067a1cfc112840b0d122aa45a38215165d28de0428b1a942f0984587435394a602141a9854b13a10d4e2f28a51067a10142058a4d14aa1d043438a59099a46b41a949f9871a3dca1a9c1f906a6308471549c7968a2c745af89eb0cd219ec40f87e31f7e260e2828b5a867b196419e86290c4e45aa4bfc2151679250e5a28b1d13d62cc44fc8b5c8c6b19645a192bb13fa18d433d423d847a261248dccbf16c124463448f2a91db2d8c2a589f68a93260c2a3854913bd22663048f088c9f086c327416b8aa205aa0b4d15102d10ffe32883fe911317bc66848778a763be2436c4a91e19214e3438dd29037196c436473b8cda3c9237fc0c520910dce89283728d03153c2c7462d87d635fa2cdc6091d5515e633b8f8a8a9b0e247e4416985ba05a219bc547066d0f567c3944285b303cc76c422f9236072210ec3870a990216042822f070e08747cb86df127a0214117821d1f2e4a141fc8f090be20ea416c868107aa47642bc8eab111201e443b862c8af3380450c859b273a4af439f8511138d0f561c385531d56462c44c421d810a08bc10e85ef060645b447687611ff10876042821d045e0b6430186d110ca18241c385791d31087616c822f043a1b441ea8e0114324b3486b459ba93e2c246508cf71a1a317480a43d5810a08bc16c821d07aa1b440b783870ac63b0c2bcce150a9b07b41aa83e487ab1b440b78a191ff21b0c33090211c020f5486c92cd1c02196403c859525fe2a9c5528aab155e2ac41868f6287ab28649c683d4843b0b64042822f10be15342f5857907560e947a78e150bd6116c250821c8af317ac2a683871ff21b0c7ad86451eae1bfc22d42d9810a08bc8cf82d907524a147cb8eaa85b30214117919f03e20e1c2b0829786aa206a117c22f010a20c414b83a91f2e1b7c7109240852f021411781c110620d9c2cd89d30e760a5c13085790be2180c16c8a6d14ce225453d457986ce45b474084ab14ce19ec540881f24821f8c0eb82f7010215e453f8a768e7729742cdc22f060620c45dd81c10e72434a1b3d16d06ce35dc72f436789763a0214bc3a504e64904710860909363a02117c08506ce08bc2cd83f914320a5c39d89d314da214c52f473b87f228649ba92b70cfa214c55b42978cee0dfc188873b052e4294488459b810a08bc2af92850be20d9c1fc897f143201e42ca859b0c5a499c1128a5314ae29645808a4e8c5b2a3431b82651662115c59b459b9556276c5578ab116022a9a117c08506ce166c11793750c5a290c5278bdd149918b62cd808526ea0d9c1178b290c5919f611287c4845f0dfc1d28f5b14320e941bf8f5b00f21a141178a5b13a23d3452b422f874a0dfc7ad8079104a05b49ed867d045e4bfc5598aaf17e62ac233ed2ff15662aac3158aac8c6b152c7b2462d8c6a189c3348ac68b3729942cd8a4f0cfa2934334838d14ae250c284862c8cfb0d9c532808514be164c52686690b36293c51b8a4302de285c53c867d00f217c482a82651f2529969ed8a6494f3158470a9075150d19f60b78fb70cfa35dc496467d8cfa15843548e15150d299604283671652166c4ea8634942f3bc425d901a8cfb1a2c33e49d58abe24ea31ac73f0f8a1a241128aa68b3725fc0424367810a0d9c2cd83f926f2286467286348b370d9c042859b26f22ad45b08b27167617a45ee459b874a0dfc9bc8f5b14322fc431a43d597e250e439f422f874a52dc1bf946f20420d54117436787aa02144bf8367250a157c2f8859a8b8b1324462459b956a2d844fa8079167617145c54367810a0f544bf8ab516c24dcc4fa8079164e2cec132830d0b362dfc1b38a171715166e04283d512fe2cec593830d00f22e7c2cb8bf11eea2dc45bf86590a02166a4bfc3a5296e3c1c77883550e6d19f60d48ef120e9) (ReplayFast.packedGroup 6 0x3b7c58342878da20a1a383c3831eb501de760865300ed18ce3198a170e0d0dee0c18f550c820dea587c29d04412c0606483b49123205c40a87d120d2224256bc48b08e220ba563c04300fa4ba40719002956f504c84d4aaf995e2f4c1ca8c5087fb0ff46984aa79f4a3cd40ab8fd4862b0c5486a49b98cee0ea44dc4aa58aa64f6254ac08728e9279632389e495274df42764a818ba2184253dc4fd03d6085a14dc2f1053529de71082c094db44e4683837494b7296c1ef47ff92f21ffc4d04a67a0e632f2325c5550c9529962cb88c494bf165c7464337898e0cda41fc65b20491ade13d8e85078e0e3441f86b68fbb1d643ee8ede94af17ac34685550cbe295a52dcd9907b9295e25d8515125a376c8654a518d061a2456b4a4d94b2089455849b58d060a4a0edc9b5199e076c50e4a35a1ea28d2516c2bd0582083c5ec4959961625640ed89e2944f3e5c2b24a1f825e104c2784a0da52e4f624f4c12f1fa1279632886551981100e6bc812f025a1b5c20144e1a8ae13824ebc65b0a8e22824eace210579271e1888e84897312e462249a98cee320c65c44d58bd613524c6d487018d251e13b947286531a34194467584d219d248acdc31a6e36ec41b8dbe9193024c4d4487b8c8e194448a471182fe42a2265c7a706cf00dc96d4201928e080210ec8c910f501a61a98069010a250c8ac83030bde0d9c7fc8f0307563d3c10e86bd150108762f783030bee121c1078d2880d30d4c265865f0ab202144a1915906061b6c9e98ff9043a193464c80691d0210f422384ea89971c44042821f099628ec40c8817130b1fa44c1d1e900f1132e4a1830309960d4a388c353070e250c4f88303010a3fe41c68711130626142f88811147526161c385ef06063a045d384b71cb62fea4c1c5ef143e09ec2434711a5021a341c389f10606155c0f88c61208a18f411884fb11fa00dc5d38279014a181c2c2871108cd250e1108084922b245401848ed8bce37f2464c27f1d9922f61aa818c915b1e249224891a3ae442446447dba38245b469690a31f9e184474044e58a2a13921d1c505133d0d8613d83c686a70e8c1a98361138d0e8e1a98361168a2c74334867b10421e1c40a9069103a1d1c0388207043e2d8c44885dd09763dc45298b6920ae0bbc80d436186a622f49ba8207043e099c58e86690cf6205c9a88aab070a1fa48f48079103a1f6c3b788ad06060e8c5b4901b15262e845348b3104c209d41868361071a3fda1d1cb5f13060c0c5b185ed115a2c7452984f9064a17c459883a31ee522f645e8353040e087c9a18b62917b0d4c58e8b63266a2ca440e87db0976294c74085f109f12246103821f268623b43e24785952a04c21a9c3530a96179428fc207043e1f121a9c35313fa279433485e5040e087c133851f0c6b4dd439f451f840e087c4ea87c486a7081c10f85e51032205c3f485ab080a1abc89d851f226e4dd2103c35316c202e6103808506a602e49bc8b95090a1b22103c35316fd02e61a9937306a602e40a08b7f0cce1cfc3438ba50abe2e2a0ecc65120dd02e61a980b9010a2d3c1a989f5040e18d205cc353123602e40ec8784878b141496740b98f0a02e41a98bf113ea081c1e2463596fe1b545ca43c5909e4152103c81f0fc62dfc5ca81dd8a0a3efa05cc5e90f0a17844488635010a0d4c03888bd174a07742af80b883bb2fc433d88210f0e20543b388170ede2c9c59d838f20be4dac1e283c3040e07744c2823b173d22f6042863500e222f41c082d8917b0d4c4c6920291230d4c4fa4785810a0d4c5a7477382823d1233ec68311210b6693280b9013635f205cc2d920da194c01180b883b30d4c4fa85e90c6a289c59d896d073207644cb8ba48c6b0d4c55a450f8c1a3a442b08ea089c3102c27043538cfa1dcc287863506a64dd45af814116d219dc1d78e7d00f21a1445e467d8c6a143c04285df0f0a19f43b985e70d2e02142878635042a27ac4e28a2d03be1b2457347738a1e18d43b98b3126ea2d7c34488bd92622d6a3b9c6350a1e02142ef87730f0b324c65286d50a0a441a3b9c8bd010a143c31a8353168a27ac5b48b5f0c06077c748838d078a1e148bd93368c6b19f42aa865f0a1e1dcc31a89d713d201e45b48685128527a69d08a1893af18d43b9850f146e275a31ac7730a1e0d4c31a897f16d118d628787730c6a275e5988b690d12250e2af8b5b123f24ec77346358c6a0d4a3b9c67d0ee628dc0a08663127601e426689431fb91dce33e850f010a27ac45e8215168a2aac40c88210f0e258c0ec908d14a519f6287867d0ee627ac5ac807916be1a142ef8c248ee71dcc33e850f06a602144f58b4514762d645af86770a16077c48f8e7c8ee719f4506850f06a6021440c81411042179c3c389e9103220843c389eb168a2d7c4b88b308cfb293433e910313ad19f633e850f16b201e434285df0ee5293633e89ed028228de2ef80788cfb27b433e4a2786220b6233ec50f06a6289c51b831105b219f452942d985c241b47608e8524ca0b6400f855d031128de31a8b5916621a243b9c77316b518d62f3863515550e66301885f073118d6456863516d1289e2878353010a050440c85e710421e1c45e89e986222d145558e85267e499245ec50f010a27ac5a28b3112c607644cb4889813222f2287c88906a6143c1d78a37149a)))) (q (q (ReplayFast.packedGroup 6 0x7947c180f12002059c04f90370ae6338456386eb0f522b5c137d403206907962598f4102f640e42d78481206209bc06280cb019207948008e93205612cc7a0809f206e23446cf86e10dd60a2c14a828f0f121ea48069029139a39ac81d85b70ba2235481a448184de031406580c903ca4004749902b09663d0439b8d2d1b3d09be06280cb019207948008e93205612cc7a0808700ca027c81b80d91cda11cc240848308fe40d481883f327f608d42db8fed04de40ec24782cb0e6e234437087a10fca17fc2fe81d3287d1cde25985cd9e8205ec2e5d0390b5f36f40b28cbe84df027c81b8473206a11fc81883f3046a3fb49fd85b7284e14bca6a80c5019603240f290011d2640ac2598f4102f639bc7398b990b9a172c8148657058a0a3c35d873704de1d3c3a591dd0b5e234457c8dbd2452381a39bce6f1ce60d6c1af902f079a3ffa0f2c4b31e8200f40bd9039013e40dc2b9952b02ce1b8c37386eb238e1cd43d487291fda1cdc81888ad08e60792456c09f206e0364918809d095a3ee42458d008e6f12cc7a0817b207200f4a9586eb0f521b8c8e3809f206e15cc23f8c6f15ae48c46834723999e3ee2259c17b2072027c81b80d901de03dc7c190010ae60024818847f096606440cd81951f723fb46678323206a146424588ad24dd12ce0778f83013e40dc004903108fe05ec81c80f7200215cc06c8c6f0dee1ea42594009801210b4819400981de3e0c07b900102f640e404f90370e6e40c40048473206a0fcca1382350a323fb40ca81cb0e4605e4082810b0f6748947ec47238e461ea443e4009813e40dc24680f7200203bc7c1817b207233cc3da87b3234e34ac8e392311f722384004841b19a313d407d48e181de3e0c07b900124623ee406c809d11c206440ca851906463fb239bc0f7200203bc7c1809f206e036423f804919e61ed43d991a70f1e471c9d580c71f2a02747ec84d91f720644847417b889a35947c1809f206e10d481980cb019203147a0817b20023a4c6688d7f2002027c81b848d01b2346406280cb01923a4c8158587007a0364400809d05160a3c0c8902903f2443c39b82089aff40ac8068d2922be48aa668cd651f06027c81b8473206a11fc81893fb018a032c0648435206605ec8008e930ae3406c104417b9f063d0401e809f206e123406c81d719a2040c3ba86f10e3a1ccc3d287b505de23443708d8b206205ec256872908e60e467f681e5a3f240d20bdc087013e40dc246806b01b239b42b78571214e14644708473090640d42998fed032a072c0f2817b0fca0e44a4048e181b248c404e88e11a0d359621a80ef01e21dd46708d55888240c2670c0ef1e8240cc06c804300fa1b8437591dd0f52027c81b80f1200203cc815848d00d603646e884b1206a15bc1b58fed0112072c859800f162240bc81d8ce120511dd680087751e8134b61458295051e4034814806124392e6623f8b9907e640c2668c07503ae47746684d299e822be4849900c9a1b05947dc4d079f723406667903499c317447bc4ccf83220654660409f813e185c81d41019b3e48ac145828f201a1be481440fba4523f6204fc0fb1e8203d47c1803d01fe400406c809f0eea01f204fcccf20661254080902b059603ec7a0806501ea3e0c04380ff20020364370809f0fca072c7f64ccf999e10bc81c4cd191a21dd63ba8161197d333e08080fb01ea3e0c07f90011e8200f4a9591dd00ca40ac04f8fed0396381424a8c99886240ca04fc6e3238e1b8464c9031020240ac16580fb1e82019407a8f83007a021c07f900101b2333c85987e5205e07347ec8117013e11e481a8533208244ac0c8870f06e240a204fc09f013a0a3c0c891172051333e24a84932066331649a9034998352147f64c99820240ac16580fb1e82019407a8f83007a021c07f900101b2109c8198495087640e4a9586e119321f9265fd2291f7132660e581cd1fda4a5c7ec4c838f624a823f5c7eb2505222e445928290a3060c4284a5b86aa296a504ce5b0036282262ec6fb0e1531261c48270988b05b47f14c2584e242043564c2184e60af23eeccc501ae062413994b4845b1b7c7cb8d29045a083c9208e211061141e28387dc97bb038c6084aef807e3652551c9c71675235e2f788d694db022c6b24569a4ee15a2359cd2f011e15a2039c6b3121e09f457685eb00e6174418883f929a249a470a907e8d67128403943438bb607b406b4073862253441d08073068618141348e1512510d0e1bf890f04fe0c4453683a1068617ac2e9864517b901ce1bf890f04fe0c4453683a10d6619145ee80728d670dfc487827f062229b4a47822107f217ac13e94d10742174c2f88605154651bc70a80d707c2430c07b8135010a2a6457789791b6e3ea47878fab04ae1aca551c3f906ba1814487827d18922bb254cca9914c50d0e1d0837f06220d0a54cd44f15751ace97d8a9915462a2c3598a7c90a713244294bdd86fe2f4a5ecc21f01092f4e18890a51f11084e2f5837f04f60c0c0e08ba117f64a041b38059042643042c28bff21c92dce1888c3496cb0ebc36146d9871a1b645fd4b578bc24cb259ac38104f6355258fcce100f92c6e920838514cd2c2e035808d092246aa129c2c704a6488a583c6f70e2b1ea438a41c9839207140889406950701a40384a1787062a0a4acc9591616) (q (ReplayFast.packedGroup 6 0x112c81b4115a40a4002063c1350262045427540bd8022111c81b4011818e004424c8f40802302f40b480c70022400400181f70b1640e46ae8d0c817b05a4063801120022eec7a0817b000605a4008900103ea055405980bd077e39cc73780c717760a2c92a82b3056240ac57c82f31a5105560b480c7002240045dd8f4102aa05ee6f3934b1f72007c0ab87b282ab39cc737800300224004063816917763d0407383bf02aa40cc246806b0566495480682ab056206520b4c0c70022400400181b503763ee40b48f4102ae3f640bd81fd244a473408d89b9141a159a0f4c3bf1e82039c0448e6f1ce607a41e68ddb205e40ac6f182c92052514490f8af883d3016c0018a33201a37fc83c82ab032b40ac57c940b205105ee0638011200206d47dc81691e8205942c3903882d312640634155818e12640638011200205540558fb882ab3d040b28435207104762228f40818f031c81884451e8204742e54151a2b2132a099c473091603e208ec0c71aa9044e18f8220820b4004001824a81f3038468c809c818f3e0c23f8011200239bc73980f9018e044c0668169020a3bba089c011200200e423f80e10226064468c8c6e822700448008e6f02d240bc01c8f4100ca11fc070933d095e1ec4089803901c2021c70a8eb720760b5c3f281d503a63f647f6855d25c9044e0088d99200104168178091012652dc7f6902906be23ca063c0f91e823e0c81581050f1e03e47a0902b1f06031c082c47f0de21e943da880124562404145828f201a40ec814820f0df20b9414190350b6e3eea063d02b1e82019423f8049010e469c8ee88cf15f209640898fb900ba04140639033245210d46de40c79f72004480083e9091a107406388d3081e19c426c8593026648a43c981a51fb21fd47f681d10eee309a082cfb900ca041408781111fb236f47f681d10eee10d481983e9091a107406388d3081e19c42cc8c270f261fd2089c15702263f6208cc4352065044e940922481f33e0c226843920723a748194039891e3adc81d4011800600447a080391fb205544a58fb8813f11fc389403980223d040018d852449005e24c8f828023075c03a8774801311fca358c6e8007000c04f903701b200448008211001240c42598f410b9a2b1c02186e10dc61b9c05d91c70e6a03e47f6801718de478c0f38f830ade03cc853902b0a320f040bc902f0216046200bc0391f06004480080f91fda064c7dc80570006044c00b813081f30024818809f002212cc2e68f41158e1b843c48017000640dc08e8189248605ea01cc0092062027c00884b30b9a3d0456386e10f12005c8008003206e06540a88fed206a04740c4851924dd005e0049031000600448008211013e40dc06c8191002e3fb401c80f901de40ac7c1804908fe31bc37986f70e6a1ea4480903b0ad240bc1f183c1059224140f488450ae6123481c821b886e40ca01cc0171fda06440049031000600448008211013e40dc06c8f410b9a2b1c0218da70dc21b9c8f18f8301761cd407981e7205615bc1e090a7205e146419c817902163f6200bc191001240c400180112002084432986490caa027c81b80d9019239bc00b8f410b9a01945638da723ba3e0c0798ce1014a40ac1b98935205240d42458b10802f064400490310022400404f903701b203e4077902b1f0611fc63780170dea1bdc3b287a9120240ec2b4902f07820922004c03900123d02108c1cf039a40bc08cc3391fb100e60089001013e40dc01c8fd9088240e408c81e5885640ca0a8c19b0e45046627a85ba8073000c08c92248023000c32986491cde39cc07b8f41002240c401c80d3088236f201cc0112062031406580c91d2640ac7108f8301ee3d0400186490caa027c81b8e6f1ce62344370874b02a211cc81a83f3046a50247f685b703ca204c0cc8fb90226017c01c87a704364034858902883cb000c06480c505160a54147900d205208440308e970501054646886e3238e000c32486551cde39cc6cf922b051640340308be88023031406580c91d2640ac7108f8301ee3d0400186490caa027c81b8e6f1ce611fc0088fed02a2369c6cf819905160a547dc900d00ba2fa20a8c0111fda03240658e211f06027c81b847f010e03dc7a08065018a3a4c81580030ca6192432a8e6f1ce6034c7ec8dbd02ae07442c38fb90eee429c089903b079640bc164815105160a54147900d205208443d3874d050211941434151813e40dc0328e73000619243298e6f01a63f6401e875502a209bc81940118192032c7108f83013e40dc23f80c51d2640ac07b8f410006005c4008d9f0dda00443c48587214e0dac0bdc51902f5004681c80111b79005e00186530c9219540648e6f05160a3c00b417ba4de40d200bc373205100460b290af1f720c447014003890240c40bd903909663d040f28f8301e240040b3809f206e15cc079902b00ca03640628e6f1ce6120c819848d073640ec1658c01002236543d88fd9000600fc02090b30fca47347dc900d205e072c087833f1fda0fd43d38531002d0e6e04f9037090640cc24681e51f0605ec81c84b31e8203c480080f32056032c2d7952b0006174481786c107361a042b545d180ca42cc64145af813e40dc2419033091a07947c1817b207212cc7a080f120021bac3d492a0890712042159030890305ec81c84b31e82) (ReplayFast.packedGroup 6 0x3e399800e80ab40e404a80091f72004404e8f4101b6234402a8fed03320e7409c8015017a40c202ac53305ee00540c88054813b112c0048fb9002a06440cc8fed00ab14cc92180351e6d005681b80e100123ee4022801102c640e402a903109b631bc04f86f1002a053202ad03700123ee40228055026640d202ac05502c640e481b80f9200215cc155809c81f301541f8809d012a0044468908b046a146409c8fec80ab058c81c903701c200247dc8045012e0044819848d01f211cc81a809507e6065480094d5046a14bca138fed09da146402a8f4102722c7a02ac3f300a9065624680091f72011407c8473206a00442b9887d0f6e1cd439482351fd9058e0b1821b206e00247dc8045091a0654818847f01f106562218163a06e03840048fb9008a00447a08da72062234415886e10dd611cc05d87a9206a02542149033091a12c42b7836b284e3fb428c8855200204e60048fb90332042437086e30176471c09c8178827f00247dc8fed03323d0406d80112062369c1ce8211206d04e60048fb90332000c0e9902f0942396c71681e4820300247dc81930212004481c8101181a04fc7a0400f80063b8c24b80091f721c74372800f205611b416e876a801f00247dc810903961c740bc851900063b8c088903b001e04768459032801f072c044806b092a003a088c01105be0bac8158057205d04060048fb90396058c81b80e3073a40c48428519093d02f628c908480bf10cc819405781d23872004c0bd2066002401cc431206d00261158f41001202f4819805f2062015c247929f2075002600481011fda00e40888f4100a204c2088d00100be40c40d79039001206b42b7801101f61b9c39a872904c63e0a01cc05f206200240d680030b1240dc14392051e8200e4124410180be06bc00481ad0e7a3bfc09a40fb808654aa05ec0fb020240d400180091aba3e0c0d79039002213d405e826e8203000c0048d5d1f06040481b81af207206b42b7801124523f6427a8589200233044be8728820306bc81c805f206200240d6856f0006123414380e100ae12b47a087b50fe6469c9d58fd880bf06bc0809037087e3d0400488811f0610ac819805f2072004446886e10dce1c343d1811d09b204e408781111fb23fb427a8724823b06bc81c81ad0ade0044a0e80fa820310ac0048003020200d41f990351c463e0c23980390239040681984451e8206bc81c81e7032a3e0a01cc01111a21bac3d486e70e6a1b8c8e380db001206b42b784ad091e122c81d9035248602540808fed20561ca401c900083d7188c81541e7800600246ae41af835a002428a813480af00240d6856f00220a1c974925b105d00267398e6f035a00247c1800300ae3672085c43f1e8102762168f40801306b40c8856f001240c40858f41035e400404e82ab206d027604e8fed035e40040858f41035a024406d81910ade004400188d10dc61b9c8e3873503ce073c817849b1cb635240f2d0290e1e40aa04ec1af2002042c7a081ad0ade004404e8728835f042c0049031032206b40d281f11fda03ec2c48f4101b601940439037035e045424681e4835f3d0400886e111a104560e880110e1a02ec3f2875f21ce0b0c1cb831b06b60ed4817410b822a06bc81b81ad001240c40858003088640e40c8856f002210b4819848d03d61fcc7ec41eb839a16e427a81470e5d06be004813f887e40c2085c0e1009310fc81b40098012036c06e81151e8100260c881ad0ade012481c92291fb2042c2248437206e40cc2468008821706442b780111e82369c81b858d200216e404ec73323ba2342024c0fb09fa01240c881ad0ade004409f84f52066042c0d290010b721cc48e3809d08f23312085cfed0216074425281ad03d601242ab81910ade00447378e6d1ce206bc04e86f10dda1bcc8c680bb0e6a1d7c0bc90e70b721464800908b0ada06dc81a94af131e146c2ee8976835f11fc25d9036827f06b4024819100220bcc3cd86f3056602748198479206a422c28c81af1fda074409f41afa62e422c0d68e6f035e35f2179c191035a15bc00890a10e6a1c942dc8fed034a4002159c3e9009215bc0088e6f2756106c87b9037017e125481a8589207640042dc8d390e66463430d872520563fb4147852d20510ac646880db1b4106d625480d6835b06d481c81ad042d051e8ab870d083600540a342ab81d6004446886e30dce471c39a90ed0e520e42143c00308fe09266ae8f82836b145c0d6c1ad2072092481b84d9055640c477990bb206633441438f83035a0aac77981b5217640ca0dac2ab206206b481c8249206e1364008841711a6113c3cd87a30a2615cc80081b528ed0aae0d69039049240dc0088411088a10ac7a09033032a3e0c05590010ae633444dd419599a2004446886e10e1a02f481a9229046a06547ec428791a6012423f898c84df252c7a041ad835a00444b341ad89d240c4124903709b2004421a903307d206b41158f41008609bc974422b8006252a0d6c4e9206210d4819800308f611fc238847d1f0602ac02b8d5d200206440d68fed045642447a0422b8396004473692e90dc202ec9148fd909ee08aca1e4283a5d211c41f5826fa33a1b8a124c43d088e3bcc84a4211888e40e20cac7251fd905ee27a80bd93162342008c0111e8202f42e541698c3640aa008c01102ab))) (q (ReplayFast.packedGroup 6 0x3fb40e8801301ce03b47a0902b08860a8415790392052403427a800104063102009c1d12066002c800800f206a004c8c68b0b05863884254903b05960b4481582a12051004e0e880091f72041c007903520661244035800b200202340088ef709ea40e42218f41007e01f40f481150dc1002e0079035001612442459033206e004c21390308027015400790350016122c81b8493207640e40048fb900263d0401f952b0dce1cd4371878d0dc21d2c05f84890006136c1f5840d08f2114c7c1808f0036035c0609029022240ac0c890b117d64032009c00f206a002c24890330916036a005c0132076027481781cf00aa40e40079035011a00247dc800300163d0401f80e300ae02ea005c0132076000c04e902f0092002c022805780360b3a005c0552072003c81a80091f72019c005806b1fb240cc02b9037085a40c426d84710179015e035805e809303ac0748048808b004c81d84a9013a40bc0e780552072003c81a808d00061c043f287650e5e01147c1808f009e015c0c880a90516035c16f826b2055015e0e7800f206a02343f2872f0022015c6238049a056186c81b4045839e00247dc80110336027c02b81688027027481781cf00aa40e40079035011a00247dc82d7002640c40248f83008a037404f810b0177019405d4049813a40bc16b81cf00aa40e40079035011a00247dc80491e82019401f80e30177446ca954049802640c404e902f05ae015481c842d206601ac02481cf001e40d40468011000603ac2b98c110322388a009c09d205e0b5c0e780552072003c81a808d00123ee426d80bb1e82004c033800b00d63f6481980bd08e2036e2199036817b003c81a83eb00123ee40258011081a1e2c3c887890bea117409485190322064c9728fec8027003c81a808d00aa40e404e902f039e0b5c05d8f41002603ac0aa4013801e40d404681cf05ae02ec7a083eb00123ee426d804b002246ac90c8e270e121e3c8db872f081a11e47c1804f17764b4c0c8828b00ae303481580132232344c81440bb80ca038c88d80fa813b015481c800f206a00247dc8003013a126c72d9029017640c402584db07d602f47a0806501c603ec37086e323ba1e243c6840d08f23e0c0478d2f207629b441581cb039a14647f68fd92256045c73b9208817b112c04e40bb813a042c0048fb9007e000c04e849b1cb640a402a90392a561b8c8e380bb1f06066c38781ea81771b8c51f86e10e9600247dc803f0006126c72d9029001e40d4008808f162a2204697828b032240ec6898013024d027602a903900123ee400890370ae602745778f40813b027c7c18055207240dc075800f206a00247dc80bb206611148188471013a11c47ca40bb8006023c697903b001e40d42528e5b205218b42169030816720b4859875c813f00247dc819b0029015622084472062003c81a80552066004481b80eb08e211347a092e90e2a1baa02ac00f206a00442149031085e40dc07584371e824ba400bc6eb0f523742007c00f1f06005c80080091f72066c02a8014801f128400b9001001e00247dc809f2066422c49a8519086e3fb424f8f40813f005c00780091cde027c7a08bbb25a60e24059857f048a0ca429993e68167027c7a092d31776005c004836b048a154c2b2409f802e40040048fb9013e15bc1b588231fd9027e0088055206e12340358017200202540048fb90006035c161809f1fda14cc11a856d23b200d401184010c1a43f474491d4813f02240e5819317b9025e5dd8c6125a5005e0078447001e40dc08c8011012e40c400b8f4125d247740738065013e3e0c007800301663f649129297239a007c7f680890176074c81784a104720ecc10440bb891a025400191ab0586035c251903b14da0b2c8149119205502ce246800f0022025c81880171e824ba48ee80e700ca000c2c3836b04723fb4161808903a246aa00bc017013f002400780971f72027c7f68199002a112409f409f82fa003a04bc00f00123ee404f8f8300aa00540cd8199200205f47f64055888e003e25080091f72025c7f6810900aa3e0c81c8011000602f4818800f015e4754969819100463d04606839d08ce1c1405985191a09003e0048fb9017a40c402580971fda042404480551f060044001828b001e008c027805928123d0480685b700ca08e416182752052080c136874f23ba1b3497483e9193240da007c0bd206214bc25080091f72025c7f6810900aa3e0c81c8011000639bc7398a390322303438280bb001e40040dd80db23b225049f6851902f207440e98fd9205e34d4904400f80123ee481c80971fda04240088c0d0e12072c1cf800f206d036e1c48e6f065102f602a8f83013f000c7378dff29aa4fec6248e22812f01547c18003012e06447049242812f025c81b9039094214cc782903100123ee4008809f1fb2041c606870522ae4eac08e409f8a66128404a8003022e44ac9048e7727dd02763c787b519e5025e02a8f83000639bc73980950a6608d447a88bf006a008c2ce81b121fa47542f68e890b0218344374055a07200247dc8003012e011402a900101ba066c00a809d1fda14cc8428ee32062136c04f8fd91ede15bc1b5409f8a66125c820912b23b20e0c13e8e1108b649a204ec055200200247dc819b002a40e408481cb001e1c2428e810120621cc484291611aa1) (q (ReplayFast.packedGroup 6 0x2dbc33d88170fd22d7c3a88b94829b17843ca41498bc245e20a3cb9b0cca02e485c8b950b262d7c103821f24a102e65cd8ab301722e5c0a48b94817317a45af403996be2e6c461814d00f200e41d492850be22e5c0a3840508162dbc2cd80b9043e2a3431b826108ae243c1208b8880732d7c0a680790b2a17945cd8039173905362f28b9b0d1a0fe42f58b9d172e4f7c0a389f3081614945b74149a93e4d0a0a3c1470bca2d7a0a3c8e7173504fe20c800082730e0417e8c208267505c7c441299ea63fc47ce412794ea288a08ec97906a6242a08dc9d9013d042e5c8810b1709045e00b8515022e2e4408d8027187e2e6c5c2853903c21e545aa87c927c2289c595411b822e2e4428a8027187e13f4a1a8b9a822f2e4428a80170236045c27e8b9b170a27ec89184c91dbe141c30e84510fbe05b45a080770fa2042e0858b66822f075c21281171cbd046e5c88515002e046c2128b9b19f613f434382928237145467d801709fa046c8678825277a05b43ca88270fbe437408e8b91170a1d64264934d194d046e28a8cfb002e13f461f8795104e1f243ef90dd0f9a25645d4811b023a0fe43398b91170a049c2648c3b19762164687411b802e145408d85f1250a2e445c28b9b024f4f843ac89ff02e22efa08eca351a2d046e2cb85c30b8209946194119999a174a08bc38522da43e433b83a917a6002a02fc683009720fc40b401792e625b400ac017002900e65ec92c6802f005c08b89751292179c01c80c10f89005e00b804b12ea157c4b589630072259c70685e51196257a00bc9690d0e258c4f085e5002d012e0258069022a002c4ba805f023225a202fc069022a002c4ba895f0d12017c0348115001625d440c881f0fc6441474084ab174e0c0c1c285ed109249040eb80ff25322fec4b582751f950466040896512c6151c7b5405f9032205c42485f110220e3492090c312d620fc4b140179dce259a00ac96f00f216542ef8973150604644b09335102e20548999069002e25d408b85f30029005e03c85950bbe199483b821f00be005c4b18207081642e44b2411992e6199403c85950bbe2a0c83b9335043e205c899811912ea4a142f885c304c2243c4af8f530382252208cc973266a205c89980790b2a177c3329077043e045c2f98f670b85045e4b789731032205c33189490bce1a0c39f939f080a258c41f854713c225ac9438964809725840259202822b01cc0344111870229ca085c92700f1042631182d2820f48441aa410586223d82080d2ad256a189207dc0790be62ec207cc6df096903a6335867119e9039e2a580e38bd21dea070c71b11f903765ba8ba481b72a6472440c18e2e25b205fc6a50c8242a205ecb7d1add02ee2f781830aa64e849d486410136158c9d68c0b176e426431240a9843e2a3204fc97920cd027696981c880fb078c9da857c80cf131c448405f9fba01e202bc5f11519015633f89cf103d013e11d800080970e341ca839312ba271c4af403992c627842a1855f12d5005e33d8817226601e42ca85df1fba01c433b868512924d4401c85f1002e171c1328b6512bd005e03c8fdd0cf6205c4a48685002e4d4201cc5950bbe170400bc47512c5005635a88df0b860e344af826116e5004e3328c810b69004605382bc801f0ebc7c4400b860617bc1c283a91f2e19dc36f83f9248208b44ea40098aa62142001c557040d00060059001002a004c8188001084e40dc007903508e63e0c40183f100b600440018f4100123ee401f80e700fa1b8c51f81910f823fb4084812909b2105200ac01100063d040048fb9007e00040099031084e40dc073807d0dd61ea400793f12069004e009903900123ee40018f41007e000400790350022136c14180388027000c7a08001001e40d4008842f085240dc0099030800710e4000c00b2002000c00a81f7002e00540008e6f1ce647344f280091b1e40e40059001001e3ee4008800303ea473494b8aed1fda53144bc877906de05c44c04017802a002c0824015801640040008015244a4a5c08d91cd0b0e002c8008003009e07f200ac0011b9e00540008e6f1ce6005c02591cd252e2794027c9b9154a159a025c015002e002c800800303f9005e0059001000200247378e730aae16248e69225089e279401a8a93082900560059001029e0006819800b2002000c7ec8017000213d481c824b032212647c184490029012625486c1153d01161b88e3e8003003c81a90331fb2000487b80091f72003c81a83ed092200440018e6f0f2e1e6c69590a108be052439293c50b6e0c6c7f6902f012234bc43482f51c5e0dc435f8f58802f3f64819800f206a00247dc80111e8200fc00b804921ed005e7a080011fb240cc27a903900123ee401f800f206a40cc2488011088e40dc07390c700f9004e97480e7002d00060048fb91fb2003c81a9033092200440009037002640c423c8f83008a3d0402584f50421012e0258d4100931e6c3cf90a10dd622bc77b404580123ee4083800f206a124400590010022013c5dd87c1089206447f6903903a213d460681470e09004e7ec8001206e40cc0098f830216003c81a8011087605ec81c40139fb2000481b800b200239bc73981b9110100060048fb9020e003c81a903307da01ac0059001011a0044001847308e23e0c818805b100637fc3e081910376) (ReplayFast.packedGroup 6 0x94c56d8c65189617942a181d118c600246028689031d0746343807d00d2319462585430bca2f0c0c7c9910a224e1a05bc3831bb2078a03ec0b700fa050e1a983830ab2197c1388a82816f01f4541868d06a6094c0a1818f016e2b320c7c143031e1a240e88bdf107e25ec40b85110cfd0746344818f0bca19a44d181548287063c2f281430d12449c0aa414396322ce40c785430bca01a459c8357002e47340a18def1261063e03e823d067a2cc499a88150ece205c2c9866515061a342db83530322094c0c780b71581063e3b78659071e417c1b1936b0e420c9c5de84c9031e074211ec23d067b323c5e68c13071e24944cf423d98322f546518f19002d08063338b2c80fb32ac541835304a601f42f2833d081608f43438201155a00245b642018bca0cf42058200847b32ac3a08a0684034f6c5b58b3280fb2a0c2db8253040219fc40b8815103e20843b387e30f0e08f40aa93db16b22c74598807d16c508f611e825315563834541423d96d20804521867e80ef05b4228807680cf17b41c48009189a019c329887680fb1dbc1c7936b28a6417c03e823d0785094e129837d06e627f4129839106fa0e6c1ce8cb10a860e7c40b8f8f004e310a0f1c9e908ca060c0f18e9721510e7e36a8cf0873b0e6c129837d1a290e6e129839106fa179c32c839b16d24cd440b917b1f1e2d0c1cb88b517250e6e129837d1fbd094e129808505160882129c2530cc61a0c2f390cc84a7198c33d881520d2179c341873f04a605542a191d11661094e33186830bce18d42f3839102aa094c1be83971fc9094e1298140872f1334a21439186fa2f6c51d437d82aa179c9eb867f102e20843f4876f22661e1c1cb839b1956150c1be802716622d8c7e38d3d163a005c33b9405124a0e347488e7d0be20e421bec37d20b90e6e9eb867f102e3e3c1cb85e7257a1a1c313868500f20e6c59b838316ba1db438c8b6c8737179c9eb92bd0d0a01e4313833d080a19fc40b8f8f072e0df41cd88a5165e2d142328e510eda2d1c32f84cd1af227a40968e9710650e6e2f3815527ae19fc1cb88171f1e4af434280790f8a08944108787103e1f8c2ba84ab20360bbc1e18a4f071a1c1a1cbc5e726ea147a1c8c07918b6260a1bec069250a17c41d4837307f201e41be867f102e44cc9ab8f5304c2243c4f3889f0b350df61fc801486e70dcc10f8191040d0dce2f387c50a8a05521b7c3a701ad0d7e72388568693284c62b81df194d0cfe169823086731d8c55343298bde0c0c53391c0862f087c5da42f7a44e0b0217ac48b09610a7614e8e3f20220a22179c883009e23ba16fc35117523c2c53e804f17ad0b4e01b85ed0b3e09e416942dd8bde0c0c58d42d78d4e08c459042d38baa26b42ec42d18dfa005a167c425127d0ade1248a62847f08fc4fb805516a10ace4a386d085630184029844e855f164c47642ab8192031418382939f9e406a143d20f07c90a0e6e28dc70d5909be4e5892f19e909b609a8499240a0722135ccab1e55098e24c8bc7058109161608053100908a60278a8884374a048754121849e1d141ee41099c5a11aa023c6a90d3e37a41c281f90b0e011c354869f1bd20e1421081f90d56197c084821b0452363c323865509a209ac2698ff5048a4894062812104c6183c91d42639b1e13449128385069e098a135c3851ac1086e02386a90d3e37a440541098d521a7c6f483811fd5011e354869f1bd20e140fc8515021209ac02386a90d3e37a41c2842103f20e0435584d3043603f401082d2821309ac02386a90d3e37a41c2842103f21aac2c6821b00420e04084426b8d521a7c6f4838503f2162402383810d521a7c6f48385084207e435582450a2a104c26980fd056e0a24019922502620d64131c227002d09160fc86ab08860912023c6a90d3e37a41c284211522388200ac263008e09b4342801504d509b649c85e10a123242135cce50e7d011e023826384c601e2132c67707020ebc9d3910d0d85098e2ef8685002a27e2023cce70a12272200ac015133a26f413182650abe2d4c40c88172266198c0238fdd08ea2d5c4d84015a0fa13f41328ef3080a098c2af869711ce00546768bd11fb90056284801484cb09ac29e826516b509ae5bd82658a12005a131c15504a714442a183a2849b242425484cd0ad909266d78f1104b2095c7d4424581ee134a11ccffd1e5a05947cf423599561df2116c2f1044a222a115c7eb27ed086e06384f2842314e435c420394aa04944e841f58cce415440f87e30aee2f943bf85fb0bf241ac2ba41eb8d1a1b6a008c389002106b632281ac83d3530426a41e7871242620f2c5e9215503a633280e883a30744a1e41e38126337a0e6c65b1141072e34287ce8383014412641b9870e2cfa0d8c67706f906be0f8886c835b18f41a4419b871224f20ccc5930816206a0cac50d264e102c927417d80823564129417b862e2fea0bcd281031105a64d58bee82ab053c5cd803900d22e5201cc039029d00ae2cb802a807300e45ca414f972e051e5a68147173a2e6c499881520d2053c94a8b24829f05540a78163a64201e20a7c147173624cc40a9069029e2e720aac0b9028e2e6c499881520d2205c8998b9d169a055403c814f829e43c20aac5970be6170c46f881104c22ce41c68b72829f02e41c689c71f19051e5cd8665028e))))) (q (q (q (ReplayFast.packedGroup 6 0x250a034c22f0389003e0348133001e4252034c133001e033c03493f882271f842bb4069819e01a40898299070e2a1c1efc3db01710aa625486c2819f0a641d2811300d207b406788651d85033e034829903da033c1ef429980d20aa414c80cb07bf3a6474043cba502021216bc387045e50ea154c387012200bc00e808f05ae071214cc2fb079601a2099c069070e003c8cf81f11286158417d88ff123a0f82089c29900d30df4103800f00d245645fc406982260f7c00786af00260aa40348bf1002a41540aa88170fa227d40998b3a8227003c3578013002a0aa40348bf1040e044c034811d20aa205c3df918f16e10aa61ef82a9040d0f7e4a1800f07be0e94a5b8e81248218246bb856487bf0e941bf849b097e067a1e6c3a51d6504ce7ed8b7e801f04cc1e68081001e1aec1eec79d040d003e1e6918b2042003c27e80151de610f480d400f8abe055494280690266157c9bc928500d22fc482a881f0fc6003c1e6918b204215d4255901b0c4a3dd478f43cd801e157c6558943001601a45f8899b02aa3abc82a81d7103e49043f186c127350f2e1c38f2682670e1c09983cb03da3c8449443cb82660e1c42185631d86035c36f8ff882670e1c4219020801f0e946a6837f04520f2c361835500e6243c188800f026609dc2de43cb84521272092c01713d604945ac43c1a6ea4af42f08b4500aa27aa1d4ce250c490cf619e8a62874f32f4a2a802114720bda1d1c2e525b22a021cfc6871ae508761c1821c873b1b7c06b85f71f2e1c6a16fc07105bd0e6e1c888170cb21e540a0868717250e46827867a871f19dc2b084fd002a180c1cc85eb10be39f428784c11c5a0884001914a86fb08841034087810e35b20fac08703e902ce04380b286e7021c862413d810e04f205ac08701690d96043917c86c712a4360856a86bf26fc3684357871217b47aa863d0c250a5e1c68ff8852347041818e5b0bde299a009cb931722004c14b8291171601a433b83a90dbe0d5c1c28303001604142f7900a86af094c558429185220a6694288990552021214bc299070e07c48cf8ebb0ac24a1414b4299840e2e2c14c80690553002c11041138d16197c2aa811285330a64148c0691715004e009804f97162cdc3448b5d0bca091c33d873f102e3e8c49d87e921720aa2009c357002601c42f5822106a20864103804f149a01f47249052809f2f9c67e804f151d004e1d794c312fe1b7c7488a190c12004c64d943919fa199439f8543182e282c1488cf680270ebc74885f112fe4f7403c8b8d0b2a1994009873f046e15e449d435786ae0d6465643579bea01c2148ce1b0c950a3e1478291052a3a2a147ce41051e3912114c67706aa02e605c822907b902be0578221010a2ea454c823b13b23e02193c5631d2508a633b94b9204102e633b83dd29723bc405c41219a162a5c11d8bec81730c9c53186770242000419383df03ae063411480b9067b08ec595432787be075c33b8121031a08a405c8001064e08ec0aa8bcf0d910c9e33b83df03ae08a40aa84bd0d9102e65d480b91f222e32114c12117020c9c0348228864f2f8c0278a8a845308a45f0429b8936035a14cd28507523e5c33b837f121e01cc18889a700361bfc3a9419fa79a1f720c7c583063d039e2f0840b1dc24ffa04cc91902910236341829a81172d9c4fd8099157502262f186ee810f236404388170cf6199c45b4087810e022419387d10e4e023407383bf11b2022c0a7835f001222dc03b88ba81170e0404685ed0d1a06a2044c76f011a039c044808b113a3b4c1b1836511ba225c1c68ce8811b01e446c808d0ffa45ec19e408d833e2334046808b0b2e4b540c785c6833f236407383bf00e20224046808b06ae205c3b79133119a067c1c683af00f2165c2e385e106f9067e4668357102e44cc46c80e7077e01c403c89c3011a022c0cf40e781ce236414c8819071e237214cc8d906e619a414c437381ce0dca1c7c8d901ce228c1fc801521e623321b9c67b11b10a6645188d900d223a2073c8a3102e039c1938081010f231c3ab80870116221c2f3887505310c9e46388b10f5622ac04680870bca3b5a073c81706e6205c3e8913301ce0c9c044808b124624ac48690710c620522193c38f043e2612073c65f102e1f44044808d0d1a17ac292839100e60fe446383270352039c47b929b16710e4646c8069118d0dce3e88372864f23641c288870bce23741938140871f021446c419f8b2e1722073c8d9102e1dbc01c88c10d121f44393917b0cb20224046808701164a6c45d911310ae15140cf836503ae0e34920888701ce22aa1bec36511e10dce044808d116238cc45d435791b20cf600a867e864f22ec29f8856847b14a49d441e38abe05520e8c65b1e7902ae0558f1a831f178448940b796622aac0048b5c80fb01f405b818f00d22d140348201168d02de0c7807d00d202dc2828509132902de034807d27862054834818f06a6094c05b8c4f15b22f040f18c03126e42e462c40b780d201f49e18155102a1f1c1a9818f00fa2a0c034825303a202dc0f18abf15ba4f844a641e386a601a454180b7102e1f4440a818f00fa01dc5e281e3132501de5f9807720b5078e1a98069150602dc3e3818f00fa4f845a541d18bca063c03e8069224e1a245d9801706ae4734959418f80d201f45e18a8306a6) (q (ReplayFast.packedGroup 6 0x1a8c352865f0d4204d40f241f59aae056c71441ef97522a644bc8fb083cf2a646da41e5823a0a0a0e5caf10f2900360068eb8836b0cd46ee40998132203a046c225011903e632e84c7216903d605280a7138e0c4473b8ec117fe05fc36b40f3802a0062034c50503e901560e780b4809f03e403c8069009e0e4440b8cab0d89013e07c8391102e013c0348cab0cb203d407c804f00d201540aa850b01e5015600780f900d22dbc5a3801500a903e6007804f00d2000c0aa8e7d10be0e3411f86650cf620843c380f906a63f8480d82ef0786072a07cc15516e212149bf40f594621a1498f879481e7003c0d78039017727d402a8b4e809f003c034804f00fa06bc0018e7d01762fc433d881f0fc6432480d84ab1956266c07940bb8006013c0d7885f1c6e0e0c05d85530306158c06b80f92036385c07a81c481f3154c1938c7a8177013c0d780af001e01a403e81af000639f41c68cab0cb22fc407c867b103e45ec3f181550a1615d4255901b05de49245708c5118d21a1c07140af801237d2027c00300d202ec05781b51cfa0e3442f86df072220843c3800f009e2d1c1e182ef052506d62f5885f0c061b7c2a9856306ae035c0f383a8809f01a472180bb015e0e4440f87e300d232ac02784ab01e715d40aa404f801e116c02780030c0639f41c6885f0bd60e4440b87bf00d232ac80d83a905de0a842509249101a137423b8b44809f180c4bf885f0bd60e4440f87e3102e01a465586590f2a06d43438b390a1615d425583a90ac6013a057c0bb0c0625fc2f5885f0dbe0e4440f87e3102e1efc0348cab0cb23fbc25080d703ca02bc3ca85330d12189c3178b391666308c75784df0aea075c09184ab037e03cc80d41e580d202ec0018e7d071a0e4440f87e319562b9400791150a1615d4255901b05de49244e28b4e836b1a241c8881719564faa0cccf750f29063e0c7891b0f29063e1c888170cb228dc3ca40bb831e0e244f8800f00d202ec2f786df000606640cd80cb0ac60aa42fb838d05de055432c8cab0722205c41087871c0206d400a924903972d1c3158b44836b1e541e189ef18ed0666007818f071227c403480bb002a17bc36f8391103e1f8c65580030d16456c0aa819901364a041b38f55156e135c11887a71fce15320ccc5ef071218542fb40bb871202ec132418f8cb201a46558391102e1b447e1811995a6094c7ba40f98cb219ec08c8816815f0e44082881680d302bc00180f90722205c03486df0ac2155c3458389033631844f8809b1c36035c82280a50b6503e62b085570abe003c0d786031cfa17ac7d090ad141207bc58084c1070631ea034c55f0cb2063c0348907298623e4446879480d31b7c2b080af0aae157c70d80d7071e03e40348a191f4619643ca903d2872102ca0d406992fe406c4d480f30d4a01a20c7c55f0cb204663578ae51f461e543438012815f081c0578220820b19645308794815f02bc1c888170abe19641cc810510ba530c8dd8118820b17bc05786df000615841cc8391102e157c32c8e2501ae130410391810d82041434a8e01023303843ca40e793062d3a070c207043e0e4440b87e91306246a057c55f00063d740d740038c72191433b80ad0232039c0578003024e20241a9800f169e2c9c5bf8b3b0a0234ec4304003815e003c07380ad0abe191431c8603006217ac2e984bb203608840708003040e119c13880370e0504fe5a78b2710c22cea057c0e7023202b42af86770cc22ea4664813f015e063c5b38ba30bca157c5c8868716561d440cc87f1061a1d245a088ff05de0cf45318a9904b504fe5d180ad0cee2ea409f8abb16aa0cf41168a62831f12ec31c868b070a3a0418186bd031e0f82073c1e50cee06bc5d48185015a157c6648119259619843248b2b11b62e8c5c8807909764a945b38219036a039c1c28e81060617c46778a6281cf2d9c22b853b1576022c0e580e7168205b43fc41b580f2115c5d18b850a762cac0c285ef036908660f886bf0ac2176a0f2c677035e2ea40c280ad0abe332408c92cb0cc23b945958b8517462e44952807916ce115c09f81b59576072c5a080171b0e140c3e180190f5a07944fd413f89762ea42f78351067a04fa0d7c00f00e104665bb8b71015a19dc007807106a6155c31c8c4915ca157c33086af00261a1c7d1873e815b19dc056807d042e4b2c08c8677001e01c4330864502aa00c41308b8b164e2d3c82a8861103e2cec3f18e511f7e27d208cc677001e01c4330864520aa205c8bd87d1035e17ac3228b7f0c0604620d7c519001e01c46508bed18e222d4018911504c237d44308b38824f19143248126833f027c97a41858b26165c68f40ad842e2ddc5c28ba916ce2e8c2c980ac824f3a1435e8e88813f0e94a5b837f030a157c0f881f3013e1b0c43f81b4813f06140f8800f0abe02bc95c83a503e6005c1bf86470c921fe41918189003e00d451c8409035e25e404f8127033e126c20a840716cd049e00793bd14523c5c09385030e8506be2af83230496363a0c2c3a506fe02bc0d7867717a606120d7c3a506fe08640d786c307be3fe210cc3a506fe296a05cc5b1000102be114800f07f20aac10c822f031a02e40008387015e2caa117c5eb10be0fe41d28fe90ec102e605c8e7c84530f441eb82291cf904ce34393e2819f46641c8400f801e) (ReplayFast.packedGroup 6 0x124403f86e10f120d7428c846080d7023c014801d1d5a39fc72c8d9b058e010414a91a880b7007421e901b00661a84312801b08821a8c02d87c10b1e503a01fc033012201ec351863d0d42358c6b3849107da00fc2db85d304d2036425f8d6b1c1611cc2388d331abe016c3e084410b1e02f201fc08f04c2007432f86a1007e101421e86250be212a4958804f00aa52540144055954220a454d403f80f6023c6b3865f1abe00fc01480c11ae212a430b92b11ad6013c2388a7c807f01ec6b1801d1aa61a9490f82211a6616cc14580df1c2611e402e86f1160e34dc3c78d6b1f2a111c6b7403380f618f4047801d0d46190435286a10c7e176409e85f100920dd401f8d531ac6352c6b38d5b00d60b1c24880430c2e088494080331ad60af412181871abe04dc0d3847100aa350a021c01d0d4a1a846a382b901b900fe35286410c7a1a842ec813d00920dd402180b5012212fc14d82c30d9e10ec25d808f003a1a9432f86a100662fec014803f162a03f48d48a41147a29242858eb4816b010c352863d0d42176409e80490be2007401982b9016a037472240b58d4a19041ba803f028a02d201fc03f007a01046c1813b1b69051600e86a50d420ae4047802908821a8c32f819701fa016c61c858f01ba298c53f8e60816b023c0148e751cca0b2471e8041051a46a2021c0650d4a190403d863d011e1a842ec813d00920dd42f8801d00860514a50816502ea39ec73c8e831cea39fc24682c908e202d40ea92971bc905d612b82c7032e0cec14586e904421d9417c83bf01ba4bca0b2c07b0c7a023c35085d9027a012400e8eb11d523a9c7518e8b1d5a39a424682cd08e202d40ea92971bd5051609e8091097e12ec74c8df8808700fc021803d1b9a04ec6cb413d812201ec047801d0cbe1a84312843d097e0a6c176813d009e05141d58d2529c20d4402180db1d3e00041458196827b0074350815f0c49023e32f813d003a18e435286a1011e059402782e90e72008410682b914d603f455d4165827a057e25d8df8811f04f425d84bf003a1a943509139011e0ae4970839d1bf104f603d801d0d4a197c35086250c7617c42de841922720ae4010803703fe03746a38e5d1c8a395480c8e411c92019424682c5066a0cbc6f08e4f03aa2c448d391dd082a00b4729926b11a60fa409e40dd8cbe037203dc01d0d4a197c350807b086218942f8815f0c7644e46a382b901bb2a6402780dc82bf01ec21a8d6f086235ac00e86a30d4a197c0af8d430b1e15cc0b283e11d7a317a0b2c4350862057c351858f003a1a841b1862482bf057c03d94d907a2355a0afc01d0d4210c431286390c82057c1a6834b29c5057e03d801d0d4a2a1ca70407b886201ea06ec62101b9057600e815d1d4e065c73c415d803a52840ae81971cfe3744741407b803a10ac21a94a10d4218940b2865f1a62377ca018367005a00a403f86eb0f5205d427f801d294200b4014807f0dd61ea40ba86a30ade452c0eb819300f60bd4774407b803a5284014807f0dd61ea4370916302ba37447418e5d1bf60b1c0cb927302fa057c03d828b26162a620c9cdf702be005a0baceeb1e02374477d4165869634c2072c65f026901ee072807a82bb00747588d5302ea3ab209bc01d294203b46a94029826e00a46a382571c7900a612c8028826f00746a98e4504aa39a2047c01d0d4a1a84106808e81fb00741478d8d1b060a346c440cd81fe396a060cd5f1ac6351c85f8d4a805b00b46af804d1a8d023e5fd82208067018432f9492805f0d64785402d80860104729401d80661a94320903f019a0314047802d003a024c01780910cbe438c809816f063603041ed83cf116642dc91281371b9236c469b8da9000a36ac6d640c1803a024c017808f21c6404c8ac808501b5026e4cd8cd280671a8c31c86410d4a197c3508033013604d499e83db07a60794141834712f20f2c912409b8066030404d80fd29b207f41ac85871d96005c35186a50d42057c0b2822f1bd9030632f83db0459026e35186a50cbe0fbc222844d0872112c9028499038e4a5c6bd809b01820f6c53d8eca81830d6477e8d9129363b2a019c6a30d4a197c01980c1020f12640e440c18066041c0608d4702af005c08ec2191c3d03060198229020e03040428358818307d4724809b81360302083c6a30d4a197ca4e909e806700cc0ab865f026a18e43208075023a0c6c1ac83bf079e0d3494b815d12f2041c6a18d5b1a7e064c5e58d4f161e351c04d926682bb1a8c32f8d37089a112c63f8dd482af197c09a8075023a0cd40ab801712f236c469b8da9089a05746ea4157846e197c09a82ef072220743a3825f002e080c0838d36823b197c09a86a30d4a1a841418d5712f2041e1f7820680eb0d540f240338066005c32f81350d461a9435080751b620a0c0ad8355066a36a203ac65f023a055c0b081b51c5100ce00b80750cbe04d408380330a2e085c71c81611ba9041e31c86410dfa041c1ac40338d46197c09a86230b1e10d491281f50066007c118835903de12a417d808512f2079a0f7c65f026a026c04281ee83eb38a435186a50d42355c0fa8161045f48a4141422d83e229ec718422981362a6210cc21902c248a46da421b86b238a4a6c816103ea48a4a6f42198cbe05840ad8da9043637820fac1f51bd9036e11080da83cb))) (q (ReplayFast.packedGroup 6 0xa40198be7006e30b467e8325151d00de006805b0066010c5c8802900e231a45f383950bd6414c67b883b19b900ce0068b9100b600a4038868d008601f46308ab11722016c0148b23169629641788225006d00a65c880430722205c40a913320d200a401985e300be2cdc1c18311212e2e32019c033007e30b402fcb9107222054834805b23a22d2a01fc02917220e4440b87e90d5e016c4718405002e00fc5ae8b4b294a04345b684e5029d00fe59b8033807e00a45c8805f0d2e177c019405f801a0c445c88391102a41a440b913300860e2401490970bde414c3579391073500fe00680290b6e2e441c8881520d2205c8998043007e2b3c1c1831126aa177484b8b02807f016c56e9237172100a65c88391102a41a402d803f0052017c56e91d1159d017e5c883911716017c40b86831f464d42014c00d00be00fc5c886af008600a466393550bba31cc1cd4029801a010c02f803f17220e4440b86830cb217ac8298cab00521e5202fc03f1716019402f800d1722010c00a835e80cb016c5a58b910722205483491d1166d017e0068a17008500fe0068043071201942ac803f04e233fa01fc00d008617bc5c8839100ce00fc829806b102e1a0c64e883f19f100fe03380651722010c2ac838900be00fc4cb81d71259017e0338b9100be016c0a7405f87222054834805f182a1b2c646405f80be0e42033c00d00ca010c2ac838900b609c46364065801a2e441c8805b0086019444d8c6100ea31a46368c07168e319c315806680eb019459b807900d70b4c02183890bde2e44331827b0db2271a032c5ef17220e4440a9069102e1dbc3f4805b17162d2c03c8b6d072618cc9938b5c80b7016c5c58b8d0b262e440078b930cc6021416d947880b72e445c58b8d12860e4440b87e900861a3436d8b6d0ea22d7202ac00d04264f4a024c40509c9010e5c58b910026091c341893b112a2d72020c00d274100fe0068271186100f62ef8110806f2064410878714964afc63540338282178464d402d865a32bc8f48cb48053281419085e715d1007600e82070dbe25fc8c081b0803b081c038804f044200a4706401b86360d4c5a7801d009e0df418d8071040e00a4706801b06a6051c5bf8485078a2cea014c6030bda1a342af8ff3055a0a9425c8fa0803b492c18d83531749006e18d8353173d0036006844b0036007435086248037003435286a10036014c1108231041e40b200dc00d089a00a40198123005a006c32f8979042e003424c916706b100ce016800d003a1a943508e61153212641604029801a1a8c352865f04da1a8400e86a500520b040f3802d8036003401680f7003a1a94350826312860d62016c65f009e17c40198621005a2682019c033005a03946ea865f009e17c400686a30c42112c2c789b680671134006402d8cbe003435186a5020d00a624c800c8037364c30b800d089a0034351858f01ee12a400d8e8f005a3afc014814b000100b621c800c8053003407b801d1d3e3b1c076856f091a12c43dc8765178e190c724400d8c720034014802d0c2e1b0a016c15f001900a600684bb25c212fc24d802d003a1a8c31e86a50cbe1a8431f856b1fc21d8472d856503d2013c29a931b006e0d445fd80da801b00b400e86a30d4218fc312800d0a6a00a436092ac805300a4006801d0d4a0f840478eed29b20d640328ec71d3e3ae40008e290916095c05940298d4618fc016800d0a6a007435086250952023c03d865f0aca15b42c3860b0d82113c74a8e1b1aee00f2006c01d0d421894254802d011e01ec32f80950066003430586c10abe035c06c80291c42085c28b8f011ade3a1c75a8ef51dba368c70c8257058e12340e98a948053007400686a10c4a025425480330c16035c2af807b0cbe040c6d28517089d003604a801d0d4218942f8802d011e1a8c32086a50cbe0e8c05f800d071a0bac02483631a5e49b44d2831b077e430c63f80290572254c40589150cbe1ffa014c01d0d4218942f8822101ba055c021400d801a007435090fa801b00b400e86a10c4a01ec04783a3017e0254254865f0052032400685871c3607cc227803d80ea054c4a8400d811e007431c86410d4a0f841ac821b068a0032014c033003a1a84312807b011e0e8c04a84a9005a1a8c352865f0c7e09a48808469089e00dc01a802306ce08245fd942b00524754103811a806700743508625255a114400e86a10c4a12a42f8802d011e1904352865f009e406c360867906ee0d9c973802905722a6c5508a990c6d00b6016853309420074350836b020212ec80d91d8805b01ec00e86a1006600f402a8625089e006c01681030b0e35a2016c03f0066010401e802d00aa1a8400e86250be2023c01494a100fe1bac3d4815d09520b94710828b002e037408e4055806618e402a4041806600f431c804100ab126c25f84bb0c2e396c3618df88083487c03d801d0d42189422784a90036040c2b89281244a007435086250952487c1078639011e190402492b128aa0d3404f82de807b197ca4a808f005210140198261003a197c350843d0c4a17c4254803d00aa013c958403d803a1a8421e86250be200fc047802900f600f47548e7b1caa0b1c02091a90516037201ec01d087a406c2db80330d42189400d803f2942016c047802900d600f41f68090807b00f40208d828123) (q (ReplayFast.packedGroup 6 0x206440f87e3102a41a440b91330fa21fa41c68fe302da044c8f4803d043e081c0c18b8100264e44a674113992632943ac80131f7e45dc50840f380961abc901838d24d23f8a063c0b70096050c88289c6816f012c05b800d950601f40068352816f0e4440b87e9024a087c02580b7018e00344c140c7818e049410f8b5904ce0e4440b86590bca07d2063c0b70722205c3f48125043e47a4027804b038203cc0638b6881e7003403c40c78722205c0798125043e1fa48f480b703822d1402585ef00f2044c59884bb018d044e02585ef07020c44760811d02f102de1c888170fd2049410f80f3022607045a28125043e0e4440b87e9022607040278b69024a044c05b8125043e0e4440b87e9022607048f4804b0bde20840958311007201e41b089ea82570e44410878702aa2cc44b889ea816f0e4440b87e9043e070405b81550a16414459840b780960e241c888170fd207048f4828b06b60c4403c8877016d044e1c88817024a087c08941258096081c1c480f30bde049407e8359031612648fa90b7058104a63658b5a824b0494027804b040e245c1c8917b0cb2004c095806d02522da432c839122f601b459880f316b200e45a2850b20a104a62ef804b040e0e241c8804f062200a465a8877190d0496025820702330e240d640f3810a012c1c285ef01e62d642f28119023a04aa08cc391102e087c079811396b2099c41f8b6e81e7087c0258391102e03cc2058b63009e2da40898593002e04943c98b5a82270c0c1c285ef07222054834811b0076004c01c88eb10c503ce3f485a70b56164c2f28b62818f0e444108787148e4da446f404d83d6012e4a1804b0722031c40b804d0d1220fc089404d80960e44063856f04a603cc56489dd03be151440f87e31d922b32025c203009a0e4440a906903fe04a40258209023104a6099804d84060e448bd81ff0cb228641028689009a20fc45a81e30025013610282031432013c26c82010cee07fc899876f0fd22d8c8f09343155601e4453804d044604a47a1830f07d60dca102c203072245ec0ff80f31662286432c8119116a05f208cc0f304a6046410742038406217c10242038406094c0ff80f314a20834107cb39107e2b2a106c20300960e4440a90690413094c8e88abc840b080c12985eb0d1a08040ff87e901e6013c30186770dbe052c2668fef01b6500c01885910b3e100c20292531555080e10080f30266157c33b8136840303cc541807d03de04ca0ffc817072106de2ab868d0bd601d42728515125a06dc76d8d8f284e194495685d283df013c2af8d8110f605062508f052359012e079825315be0e44528804b15b104ce5948659026607fc0a08aa9168a07bc5a841ff8cb22da455e8bab03df4cd49cf917b04050506079814109ca24b420281d72632265c59e414181e648dc5984133965203cc0998b4516622da41c981ef14a504ce0a08133168e102c98c8b5082832de41008b86826703cc1c88141102a151c83491d11665031e06381548227081c10f8391102e1fa45948fc716c503ce079807d04a6044c0aa8cab0a8614e42a2801313be3e1c1cb411382661794079825315d604cc4ab8133138a14440f08112826703cc03e8391102e094c32c81410f2a1f14343821f0026081c7c38d7512b62c347a88ae281e7031c1c1855701be03ca063c1ff018e133410393710f0a2422063c013018e0e4440b865913b62ca409940c783fe0e4440b85e70fd2081c10f85ab080a155428a9089018e30ba101c405116a4a1c00941ff83fe179c103821f0722205c133865903e907fe103821f04ce0e4440b82330a9207fc290894f13be081457341ff95ca4af20fac9ed0f2907be40c88210f0e4fdc55541c18bca44b20a8c0130d0e138a095c04f1f460e6a041ce2d14ed011615e8045037d0146041869b070e0c0c160849900a1020e028869d0d1e1a4422a849905ad01460c58051234a020a028c69d0d1e1a441e882d7079e31740f7403b8aae00ec24c8a2522ce070402886b08077155c18181510076001c0f8870b0df604ac0f7c71f014a1acc36341e9843e02149528ba283cf155c06f41e589da3b6c2618647038e004a0eac31100123b0407a801302da2e8487787830f021f4483493010fed074e263854107cd07261c380de838f1b0c5d485f114c906d61d2809f248106c655c81ad8bde046a0cbc5eb0179064e16582d504b5061e79f8f3b0b620972033c2a3053e019a0bec55f00250036006880882eb00342d04097801a025a0b7c00d1849059600690d082bf003455b415d801a0ff20abc00d0629054e006830082a3003418f414b801a26a20a3c00d02a105160069112827b0034273413b801a35f209bc00d197104760068f32823700347aa4111801a0b9a087c00d2085041e006884681a700340694101801a26fa07ec00d18c103de006884a81cb003418940df801a09c206ec00d08b1036e006943081b300341fb40c1801a4d5205fc00d279102f60069052816b00343e540b3801a50ba04ac00d1d3502460068eee811f00346d9407f801a239203dc00d056901d600686ac80d7003432b4067801a52ba032c6dd0baa043c1ac81ac80bf53440b7405b829e20ec5bf404396264fdc54e403f9d4a3b4201bc65916c2246c45a4033801a0e1c18185ef10c63d54009402981ea0b82009c0131722) (ReplayFast.packedGroup 6 0x741a88f4b12662abc0138107104205443c38af10bd22d3c95f8ac4806f00b457a801500360e0c2f583750ca63e6201ac02d00360e0c00a827b006a0bf418183bb0ca61864744403584f617b4932801100120cfa016c01b070600540f380150bd6003400a801b0722205c3e8803d006a00dc89c8073275e0e444108787001a00b201ac39110421e1c006801500e6006c1c194cd003e00d410e838d005b480c0164037872220843c388170fa2003400a80730622006c1c1801d21520dd40b6817f03060e3400980370be217542eb86dd0ca2114450f8e3315ee4fdc5a3403d87065334188800904f603d47608013174205b471286050bae11449c68522806f0e444108787001a2044016c04318f1006e0068b7f001a00541be801b005a27d49b98ba50722207c3f18037002600f42a78041001a0df400a801b13ea00b45d2803700260e4440f87e326e600f409d8385169e48dc59d403d801a05545f2883b0a0a3b242f8838d0af6121201bc391102e1f44006853f2406533c1c68171154500b61be800f00360e4440f87e3002a00344fa8b4f16fe0e640ee8154803700340168b27174a003c00d402d802a081c8ac837d003a00345cf8b2700360c9402a8b3a802b00b400a837c805b00f4016800d174900b603c8037005a17bc00a803d001a3ddc0368207007e0ab4940836700964c742669060807f206440b800d007e26bc0708ee680db17bc016811d006e0054025c819102e00345058077020900de01685ef103245ec0068381023a00dc009403f801a012c510402d801a00540168a2b1032205c32c94b3194100b601f802c8097003432c94b3192100fe40c881f0fc6003400b901d16fd00b600a931f20c60056006801512360034009839122f600fa00ac02d0d1e03f41c888210f0e005401e801d001a250c026804b174901360068b3a8097003401c8047a02e2ad201cc00d169d005601c8013002a20648bd802d0aae010406085dd001a00fe32c88b516c100e600a8819102a41a401685570082250c0438070802b00b42ab8041007a00740068b130072004c00a8ceb0cce41544108787009a00346ba9497071a4fdc63c4039805a003401e8caf0aae010406085dd1eee196429e80ce805b00f40068f77009600fc016807100fa0c0c01c8bf51a4232bc66a8669063900e60388297240500b601e804b005a00fc00683910622205401c906900da011c00980879aea0e34878406d801a00e41c888171eee1964690814d195d011e8bd8389001a05dc9b78c9108ae339a01fc03d005a058c0068d111032205c7bb86590f2a00e66558397271900b60aa802d007a02141c8881520d200cc1c88817001a3ddc32c818e80670034023402d809600f40198039007a012c00e8033007e17bc016806d002501de006891a80db0e2408d402d8722207c3f1881520d220743a38817043e14e43f4800d0cb2066400a800d005a475c76f92031f7a064c0e780eb00da30f447d85e1010d01b682880e6807f0e4440a90690bde003403e8303028a00e4009899b10c62e92019c00d00e201f404d807100fa32ac10f800d1eee00fc40b88150fd241a43b9802d0066058a034c00d00d2344480b8b0880d3003408681e1211a2c4a026c94300e1012e36889430722205c0aa881520d200f40068f770cb228643ca80478a864ddc61b91d118a100f601e8155009e011c85c839122f619642af8013143222d40068b60808f013c345804b040e08847f980471259012e01e8039035d00f6027803d002a003c00690b9017500f601e856f0da20e4440b800d0cb228644268198807b06bc1c8917b0cee196401e801314320e7a01ec3dd009d007652e800d8cb200741c8917b016e0034266806c801b012c0068391102e1fa405b8069040e013401e80771efd00f60348207009600f434880fd00d2081c01e839122f6007432c83d500db01b4009403d816e01a410380c7025a2bcc0268391102e007495b803c818f013405b8069040e0e4440b87e909e201de20288e300f101360348207009a02da034c391102e1fa400e85e500d202da01ed1ad007901a610f85ab080a46b4133803d907e055200ec0b70096007401e80770d220e040348353040e0e4410f88170fd247a47f980c718b2312c62a8c4f1f0a271a063c0b7009601dc1c0869100d20d4c103821f0722205c3f491e91fe6020408a8aed0026324c6918ca480d302dc0258077007a00742f780bd00fa2d2462c8c53072e01a203bc01d016e012c03b807d168901a66278905271201a203ec0510db501de05b804b003a2d140408b3100260e4440b87d116b627ac49d932a807b00740078b44803b02dc1df803d003a031c01e80f3016e012c60990b90cce0d4c103838f0732087c68e8c1a803b012c85c801c807b03cc01e80b70096307c2f78691070206a405b804b192e32a4282807d0622199c33d88170fa21fa48bd882100ee004c1cb8207142a28bc10f83c7227a09ec01640778096196403b8945073d03ce01e83bf016e012c079801502261a2403c8b6902aa42e41e04113816e012c0798689007a01e45b48b5b0bbe157c85c891e81e700f406380b700962da41cc90b906a5031e01e80b700960e4440f87e316d205545ad81dd217227aa01ec819102a41a40948b31016e012c34883811fe6031c90180b700960efc03880f3002a)))) (q (q (ReplayFast.packedGroup 6 0x14602784bb00a217bc4d285ef0d821892028c5830081013e027807900a2016413a806a80fb0dbc1aa406ba2da19d2030c5e501810166028804f00f20e1418185ef14d20aec02c8cbd02320cfa028c04f00f20aac0288303070a29a405185ef090e0ca416e82bb01be1a348b6821317f60d9c19f92812216167c072852b0b090146064804f00f20aac13d8051077a22f2028c5ef06060e14027807901be45b403a9139097e18942e7827900a201ac418810303da202c02780790bde0c0c1c280df22da01d425f82ab04f218942e7913900a201ac08181ed10624a0427d806103ae0d9c1d185f1019601f40408115080e030203ec061002e053400980e9244a082c06882b1016e015427e906480d71a341c280a501e2028c43983e106660cac03580f71c1e156a03ac0ef0489014618185ef0c4a0e1406f916d027a15548618115026a01445dd824480a3040c1538168809f01d40278e81089612fc25b8385060617bc0c691c10522062c06680d90579013e03a85ef0606340c74084b7097e0d548b6928506de490400b81f72482053400685950b6e0e1418185ef00fa046402880d9002605bca368261030217cc094804f032a015203ac5b7070a0c0c1df85ef051617c40a7816b05d602a4439900b002e1dc44aa861104c61224253835506360cc451683a11e460e9c03e805100ea06f40d98339115203b40c082c506ca2eb441b8bae8303003454681e9105102a60b583d10bde0c0c2db85f1001a0e148b681811d32098c0c580750b061f6c06c946d10620984054418185d60e1406581f312aa07b40788083013e299c17b829c82d716dc920818d02d6255404f800b06a905ae0c692410bde0c0c2db838502d6035496c914300ea160c0fb838500ea03640d5946d05ee3b14144416ba4820e148b683030bde05ac08c8051068603640b782e528d905ae1c283a7197a027c958414f870a45b418185ef096e12fc83d9241029e299c1d38273079a4ac20a7c38500a201d40dd8ed528d9038e2ca82610291033e085807925f6033c04080b7002611bc071410b877e053c03c92fb001a177c036868526ea1a64396818102d6042a0c0c4fd2842005a0b5cedb1de6048c0b5816d258a00da085c0790d0a4dd43cc87d70215036e0c0801280db01f403c800d0bbe4bec0d68027018206bc02d806d019e036c5a485430e7506be0d780e0835b4bec03c800d0bbe01f407081ad010e06be0218155010a03043368543252106b603c800d0bbe1654070838906220e5c00980790216010c06087d50fae19b422b87ed107a437c84385c6801b00345d14199801a07920c9c00d038d063e00681b0830b00340c24189801a0cf2045c00d011505fe006826e82ef00341a44171801a0bca0b4c00d056d042e006810a82c700340b44117801a045a0a8c00d059d03ee00680fa829b00345d44145801a2a620a1c00d13b104fe0068e3a826700340ed412f801a4a92096c00d200d04ae0068cc88253003466b4125801a2702090c00d17ed04560068978822700345fe410d801a2c5a083c00d15f9041600688da81e7003449040eb801a330a073c00d1855038e0068ce281c300345c240db801a303a067c00d18e9031e0068c88818300345b340bf801a325205dc00d18ad02de0068ca6814f0034509409b801a278a043c00d16a902160068b4080ef00345954071801a2dda036c00d179101a60068afa80cb0034449405b801a31f202ac00d196d013e0068d1a809b003466d404b801a3072023c00d15a9010e0068bb0807f003453e403d801a2bfa01cc00d157500de00689fa806b00345314033801a29c2016c00d150900960068a1c803b003495c401b8cee0ebc188868b07023f34020873d047a055c0c44015899a004a007c5ed04ea181c7d0400d803600741c480150bda0094006916d0606051404283cb05a60cfc5fd80a700ba09d40dc81ed0ce90036006800f174a006c00e80150d1a03f4012800d005a30dc012800d1812007400a868d003603f40128b39001a30a436481e1130d00b600d801d002a1a3407e800d169e00341c9805a803b003c012800d0cfa00b41c8917b0cb22d8400e8ad1141e038a00ec00f0722205c0168025001a19f44a18033003a00e2019c00d0cb2322c0e5401d872220843c3801d001a011a016c01b0ab200540e480150036003c00680250cfa0e444108787102a41a440b801d0cb206dc0aa80330f2a255c02680690071003e012801b002a003c027802d006a00dc33b85590d1a17ac30186df1fde14bc54980db00c900de01a802d0036013c2ac8025002a008409785eb0c061b7c549828107fe3fba01ac02d009e003c012801b002a00d443d8a1e806b013c0078025005a006c2ac8015001a00d4354860310f607bc549812d0dba0984427813e806b013c00d855901be0052016c01b2172013a012c01b002a0e0c0128719009d009601a802d00360e0c00a868d003a00342f580b5004a250c1108351006e44e40008af9024211344d98505173e08ec5f04037806a00944a1802d002a006c1a88221001a0e0c34685eb016a2fc400e80370caa192432980bf0baa2be4226844502ca3dfc4d985532222054201bc38306ea0eec8548cd905d6060c7d04025806a250c00a801b004a00b401a8af5006e09f438d950704421d14177800d07061a342f580b517e2) (q (ReplayFast.packedGroup 6 0x6e00580091c1a003a008c677024e003a005c00b0c9219dc0078001029a013c61a87390101002e005800f1c6e004402083810bde002400d855b0ac606d401780330d86186429480d71f9a01d418c9209069e018c00b403380160004007402f8016003c00085ef0016003c1c080410012006c2ad8563002204245338261036a1b0c30b8f290582087c02b401b8bde002c007838128de010429b800900021b0c30c8033214e098465e400b8012006c03c8685029a00342ef800b26ea00bc120812f133100be202899880170024006807927164c4410f814d0dbe00bc202800b0c4623247e7402fa716177c3428998801700240098079001a177c97d86850036002c01780c1008a113c27e81170256064c43c838d00d5011600d814d001a01e4004868b0bde03049c59311006e041410f8013030a34c40ae843500460fec211864f07523d242f886ab008a1a4c44284eb01d500be9f3801b00162eec01780c0808b039c2e2804a806717c40a6807925f6061400e8e8c806305149884011870227c2007c0c1029a003497d85e500220514027800f006a01dc04280870d121da2008c00d0bca05342c9800902aa02142a18910801f00243458cab0db64dd2004c0c10abe003c0018561002217ac301800903b239f47d0804f074a0372008c55f002601e4007800d14de01c2007c55f002600343458555001e17c430586090c06053403c8593125a145436086bb118a17140cc84c301e605d47e28e1b0261003e00780110bd6157c9f3801300f2115c2f78221028a0d648114011801e17bc35480110ac21b0c6a280c50ee2286a008d285001e17bc324805f0d7e29e2007c00f00f2217c52b8008801f0044027800e8023157c00984570b6e00440a686770c8e1a2c0d4855f097624b468191ad27ce088420c814507b210ac1ac8d09201d0046361892d1b96340a007c00f0d860044496400f8cee053425d8d030ac210641a881711c4900260188009001e145400140318c06157c345814b0062000c361813708b60ec41b6827f04a205740a68221028a0d4469340318c0617ac2af868b035200c43618369026d00c62f5855f0c06076432281410ba5003e2af85eb0c0607640048645000600c42e985551dfe019c7a340098abe37d41cc8f9b0ac2003a000c011009e17bc1c080330012000403c8045075e42e402882b9057e3d245dd904d003e0d4490482d080a30e042f7946f008214dc34890b9001a177c32d821f00a21954324831900b2101408b814709dd01461c08090808b00240008051071a013c00e800d0cb6033c085806d00b62804014d3071691000602880331c1a00a40a683810bde0004a658311215205b40068593008a2e8417083051c4a087c13485d708a2118c00992cd0a46399c3e9404580120e042f7946f00a2002470680330002532c07a821507020eb40279382805301441c6804f0bde0004a658311001a179405d80b700aa02fc35b81d5014d00060a6804f06a2093c000400980a201740068e0d00c20324028804f006601740a68045070217bc15c82ef259632ac1c680a500a600240144053801a4b2c65581cd00d500a6019805d029a01140068593070217bc15c82fd16420e34027802900a60eea02ec0790d0a007402783810bde00cc02282b905de01440414053a5960c2c188809300850116019805100220e34027821f01520ebc0568e0d00f20074342804507021a4402785ef01460dec904815f04620d4402e805305a102a602880c9001a018405440c98d06010a054c14d001a087c2c9826a814b420c05d40a386321c42022c00d259632ac022887100d5024e009810702fe42d2041d2cb1956020a048c179215101ae0358b6e806700cc150827b00f20dc41c08011001a02440e281bf0ab2154c091801301820cdc038409184f600740289375009e09ec97d803305de01e43428083871a420c043406b968e4c8c01240598b2a177c3428bb4808b05dc52280ba806709ec13b8381002217bc0198059054e08c402e804480b300cc13d83810bde0b04052805900d502061a8800183120002035c381001a028c03c4033a272053413d92fb001a0b8c049826100a20e0402785ef26ea01ac0208fcf0c4a015c74c821f00ea00ca035c0790bbe03ec52f403380f200342ef92fb0d0a0e341d78351006e000457c8163264600ca028c3810d223fcc0068051025e01aa028c0510bde0e0402082b901024a044204081870205ea035c0510bde02f41c08c9f001a098413d836d00f21ef43d7882880a301ac2f78381017a327c2f78381023a004c34380bd127600343488ff3009e014403c801d0b2a04bc7af406b870215844f88e248023004417e804f22a20242028c5ef0702047405e8b3525020b62008c5ef009e0204008805100d63cbc1a08ac307721b041d4406b80d6013c0088051217232ca035c051009e0044659800d0bde013c040801100d6014480d83b30c4a01e495b801d0c12020c10f819b03f1020e2ca826a80d70edc1da860b0c4900460408051009e17bc1c091af00223cbc0fd8ac30105015e03c85ef00ad00461c085ef01520b8c09c88d7002201aa054c381235e0204028804f0bde07f47be808381e2020c15e8ba1043e098403c80578c4a015c00640a38bde05347e080428103014402780ff03f901ae0d38dc080b346bc2f783b10bed) (ReplayFast.packedGroup 6 0x18c00d801f01c2131400680110181006e00180870036011400c8003000200e402192cb005e32ac34187950f06015c042404582aa32ac965802f006e077c013401b80e2021c00d92cb000600bc021804d010a0e4c02280c080af405c01a404580c2000c02185470089013600180010072018400680190012009601b877d0da60174060401b810e01c4001802500320484965802f010a010c00d8393007203042a3936d00690096012800d08160302012c00b005a000c026800d2596031c0348b47011a0092009d409002501563438121009601fa029c5f302190116006802f0efa1f6443386290b45009e0218155042e26d200cc0450032009a022c019001a015c655821701c204bc03891bf0f861f6442d803480473fec79c815b1fad006602d81970aae00340058383003213f4022805300b2015432a80132812008c97b8b0480ab014c2ab8383207e0ddc854938f05c6008458280ab038a015470d40458182038403c84570a7a00342ca865b0706011482c830b0faa1fb40a4826102e5016600a80131dfe01549d94057801600e2019c90f00e600ca01dc19100121fbc395808b034100ce0718078803f007c0198114803f048c0f88557070e070c01d916700d6001c036807b0aae0e1c091916703e2070c03583e5000e467c2d684fd003e0164050800d0202015c02a807c80b30e1c0919167007607c42ab81c323aa032c03a803b0442016203ac0030c0101661c3812322ce00ec0f88557038601ac1f2800700da475406581c91432025c001910b050e0ccc195800d028a00d400b8309029a02cc4aa8161030d007e09181f10aae0e1c0e191670076000c00f80db23aa032c02c406d8d3643fc8928835003e21ac4818a6b24ee1892035c2ff03e2155c1c381c3018616b427e919f1c2a0154183803b22ce475400f805702020032019d13f0246005c0198c2f0a2a24242689225088a089a019c017009e000c0918555185e104c2088515125a242401983d107ae191c3268651002a1cf4297880701be034c02c8079088a03541428df30b7e056478e406781160012031c00102890076006801d025d0186341868702fa010a02fc00b018200e400480370006010c006868303a21d6c02ec8890069016e001804280b314642b640578a3243f2009c535002501562ae801280a7060c00940518aa6004a025c5510025011633688528083000c0db403380060932018c00309c900462a384e08017000c000c00b0be2006c00880011ee5006e00d81550062150c060403180864bec0278087010a01041c9802f10cd006e070808525f6010c341804f005e006c34680fd0012021c3ca88390d95006e042801b005e010c02792fb010e0e4c98380e08037006c34780490025002e027808725f6010c017800b002600cc0aa8045010a00c4024c53d018100c61c98030808b17bc00680430d0600bc34883810022025405e8ff3029a14dc16c812f0b260c5a019c00b002614e4027808725f6010c341802f0422209c1c683950726511c03b8c450109002e019815500160302019c03300f20104347804f010e4bec021802f027603f41c08009010a0e4c7bd400b8a8600cc03c8041009e021c97d800d00861a0c017883f00150106968804280671a3c027808725f6010c01785b7002202141c9801b00634b447bd401b8516002407e801b1955002e0058f7a805f0184006401d8006012200dc039000603f4036400b9072002a008c0790d0a003497d85df0b2a0044004877d0fda006c130801d00260524060401d809e00440018009001a01e497d85df0d0a1df43ec80870bde0e0408e80c102165294038401b8006013c97d8685001a177c00487951072021c021800107020dd4188929500ed004602780870006010c2f7800107021a4405a8155021601c400884cf0026006c1bc837502da0c4445c80768037000400884cf0026000c027808707021a442f780b5021601c4159815500f200342ca804304c24f4400d80770cde0e5407c87fb061605b4a97401b8002004426780130006013c04383810d2217bc05a810b00e201e400685951fc605b404c80c0802301e400685df0006010c22891350299002e1c6839325e202144e38076801303042a580368007000c0058ccb0182002434480848013002c0a68009001f00342c981451e56150c0aa400b801642e40388003001606440c78a61001a05344eb80c08007002c0c880090706009c001800f0bde063c00080af001a4f743618079003a17c430c8f69259608d2007c00b0012009c1c1814d0da217ac006811b018201c4009868713ad002e008800b001e00246658221029a4dd4006814506a2164c7258f2a801f0044007800b00121a2c86783a5104a006c04f88ff0c32187c04786c30a5219245dc8b82803700440cf800e802300440058009029a01e4006814500363a449429311071a04b4501822b13a5006e0058145001a004403c801b0dbe19dc34585f102ca2a34130802f07160ebc9b3873d02ae054c4a8402f802201e4005800d028a17c4546801b0d1605941bf813e80370044005853700f200c4006401180161b7c33b85eb0c0625fc1fc8fef0716037c29381368017002c00d80111cfa217c30185ef005e158c7f083a8805f002c00d83f90dbe180c42f85ef0012429c2b285f703f61294a53814d02a20d6480480b92009))) (q (ReplayFast.packedGroup 4 0x13c50c8145001a01e40278003029a164c2d287e70f9a03040088149005600cc02940118fce1f340028079009600540098a9302da048c01d8043007200dc04480190225001e0048f2a800b000c002800700320484965802f00e2055410b801103a60302008c01b000a001c65592cb0006010c017928b0fb201c40278051039201e400681450b520302003c135000a001c08a8cab005e145c10b8fa71bae04cc0378124800f075c0028cab2596000c0178026800b006c027801f000e0064002841f003900160038019026a006c0038019009e08840a2800d003e0044016803f0286102c002888f1f5d004600d804f003e001c00c80670036013c0088221003e008c003837f00322e3c05883e1049200848b840238036007c00386910032013c04b801d826a019a003c0450036155c0f88387009e00441108145003e00746dc91670386043c96980350c3e001c124811f02210076022801b0aae07c41c3804f0442051400b92f7013a395c914801d0045011609a80450036007c02781450442005c0338fb325a6107c78781670471011600d801f009e05141108441003a3eba008c01b009e088400d804f000600d40088cab008600e4341800d055e0532008c00300c6393400d801f1f5a003400880790bd6043c4c4812f1cae407a008c0710006) (q (ReplayFast.packedGroup 3 0x1cb40088515121246b44968fc50246104400781d7071a0e4c1e482ef002642340a181a3006d004e002892d03ae016c006865b0d06002434c872d007a019404d80470cda067474b8c8502da17c483a83768023016c006865b0d0600243ca87df006e0554070901d002d001e0038086801f332c0038009001a196c02f8028800f001c0278cca800f003c002804f028a000c0a6800d0b26004434685eb0a4a01540034011801a164c2d287e70f7600d407d84f900ed003e0a6800f009e05140068593000a013c665868d0bd61494004800300e60484795800c801f001400880032556013c50c814d082200c400780c08023) (ReplayFast.packedGroup 2 0x2012402d80e1000600640178007001a196c81380848007002c01c800d0cb60024017805b000e1a0c0124001805e000c0008005001e004400c80070006003432d81ae802300540258515121224b402081a500b1003e00280150096001c02d8683001a196c00486990f0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40585 : (runProg 6 (evenMask 217) (s40585,get4 s40585 0) p40585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h79 h84 h90 h100 h102 h107 h111 h116 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R Z7413 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4980 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5508 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2850 u56 56),Z6240,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4176 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1070,(R Z5150 u84 84),Z1070,Z1070⟩,⟨Z1939,(R Z5709 u102 102),Z1939,Z1939⟩,⟨Z3124,Z6428,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z370 71),Z4405,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z5286 u114 114),Z1222,Z1222⟩,⟨Z2245,(R Z5827 u114 114),Z2245,Z2245⟩,⟨Z3388,Z6674,Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4816 u76 76),Z632,Z632⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5385 u26 26) u90 90) u107 107) u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u111 Z2482 111),Z6044,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3614,(R Z6949 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7524 u28 28),(R u65 Z22 65)⟩,⟨Z868,(R (R Z5023 u107 107) u114 114),Z868,Z868⟩,⟨Z1791,(R Z5542 u107 107),Z1791,Z1791⟩,⟨(R u120 Z2920 120),Z6296,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z284,(R (R Z4262 u26 26) u90 90),Z284,Z284⟩,⟨Z1105,(R (R Z5188 u84 84) u124 124),Z1105,Z1105⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5732 u102 102) u114 114),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 Z3204 126),(R Z6496 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R Z4616 u107 107) u124 124),Z436,Z436⟩,⟨Z1358,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨(R Z2318 u47 47),(R Z5859 u114 114),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3447,(R Z6754 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4852 u76 76) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1580,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1580,Z1580⟩,⟨(R (R Z2556 u114 114) u115 115),Z6084,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3661,Z7071,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3903 u84 84),(R Z7691 u28 28),(R u1 Z38 1)⟩,⟨Z938,(R Z5066 u84 84),Z938,Z938⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5577 u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4287 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z5211 u102 102),Z1128,Z1128⟩,⟨(R u120 Z2076 120),(R Z5757 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u111 Z3257 111),(R Z6544 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z500,(R (R Z4751 u76 76) u84 84),Z500,Z500⟩,⟨Z1387,(R (R (R Z5338 u26 26) u90 90) u124 124),Z1387,Z1387⟩,⟨(R u62 Z2360 62),Z5968,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,(R Z6808 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z700,(R (R (R Z4874 u76 76) u107 107) u124 124),Z700,Z700⟩,⟨Z1614,(R Z5432 u102 102),Z1614,Z1614⟩,⟨Z2740,Z6124,Z2740,Z2740⟩,⟨Z3710,Z7146,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R Z5084 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨Z1897,(R Z5615 u124 124),Z1897,Z1897⟩,⟨Z3018,Z6386,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4328 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5241 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R (R Z5796 u107 107) u114 114),Z2161,Z2161⟩,⟨Z3351,Z6600,Z3351,Z3351⟩⟩,⟨⟨Z557,(R (R (R Z4786 u26 26) u76 76) u90 90),Z557,Z557⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2435 111),Z6000,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3547,Z6888,Z3547,Z3547⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨(R Z1656 u128 128),(R (R Z5475 u107 107) u114 114),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 Z2780 62),Z6178,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3760,Z7266,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7452 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R (R Z5003 u102 102) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1720,(R Z5515 u114 114),Z1720,Z1720⟩,⟨(R u120 Z2859 120),Z6252,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4192 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1075,Z1075⟩,⟨Z1977,(R (R Z5715 u102 102) u124 124),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6448,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4524 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z5292 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2252,Z5834,Z2252,Z2252⟩,⟨Z3415,Z6723,Z3415,Z3415⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4821 u76 76) u115 115),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 Z1546 126),(R (R Z5390 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 Z2489 111),Z6054,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3620,(R Z6995 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨Z887,(R Z5034 u124 124),Z887,Z887⟩,⟨(R u100 Z1846 100),(R (R Z5553 u107 107) u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2939 57),(R Z6310 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R (R Z4270 u26 26) u90 90) u102 102),Z294,Z294⟩,⟨Z1109,(R (R Z5195 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5737 u102 102),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3208 126),Z6506,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,(R Z4652 u114 114),Z462,Z462⟩,⟨(R Z1365 u28 28),(R (R Z5323 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2325 111),Z5878,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3454,Z6763,Z3454,Z3454⟩⟩,⟨⟨Z681,(R (R Z4859 u76 76) u107 107),Z681,Z681⟩,⟨Z1586,(R (R (R (R Z5410 u26 26) u90 90) u115 115) u124 124),Z1586,Z1586⟩,⟨Z2585,Z6102,Z2585,Z2585⟩,⟨Z3670,Z7082,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7743 u28 28),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z5071 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1862 100),(R Z5586 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5222,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5766 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6552 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z517,(R (R (R Z4768 u26 26) u76 76) u90 90),Z517,Z517⟩,⟨Z1391,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨(R u62 Z2367 62),Z5976,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,Z6835,Z3515,Z3515⟩⟩,⟨⟨Z704,(R (R Z4890 u76 76) u114 114),Z704,Z704⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5441 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2745,Z6134,Z2745,Z2745⟩,⟨Z3718,Z7169,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5107 u84 84),Z1041,Z1041⟩,⟨(R Z1920 u102 102),(R Z5626 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3022 57),Z6406,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4347 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5260 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R (R (R Z5805 u107 107) u114 114) u124 124),Z2177,Z2177⟩,⟨Z3357,Z6610,Z3357,Z3357⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1475,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1475,Z1475⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6008,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3574,Z6892,Z3574,Z3574⟩⟩,⟨⟨Z782,(R (R Z4939 u26 26) u90 90),Z782,Z782⟩,⟨(R u1 Z1663 1),(R Z5483 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2792 62),Z6188,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3776,Z7289,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7497,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5008 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1740 100),Z5520,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2877 u115 115),Z6264,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5167 u84 84) u115 115),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4540 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R (R Z5301 u114 114) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z5842 u114 114),Z2261,Z2261⟩,⟨Z3425,Z6735,Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z4829 u76 76) u107 107),Z652,Z652⟩,⟨Z1555,(R (R (R Z5395 u26 26) u90 90) u124 124),Z1555,Z1555⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3637,Z7022,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7589 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5043 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5562,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2945 57),Z6318,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4275 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1118,(R (R Z5200 u26 26) u90 90),Z1118,Z1118⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5746 u102 102) u115 115),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3229,Z6514,Z3229,Z3229⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4714 u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1373,Z1373⟩,⟨(R u111 Z2334 111),Z5930,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3470,Z6782,Z3470,Z3470⟩⟩,⟨⟨Z686,(R (R Z4863 u76 76) u115 115),Z686,Z686⟩,⟨Z1594,(R (R (R Z5417 u26 26) u90 90) u124 124),Z1594,Z1594⟩,⟨Z2632,Z6110,Z2632,Z2632⟩,⟨Z3689,Z7088,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u76 76) u124 124),(R Z7759 u28 28),(R u65 Z63 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1871,(R (R Z5602 u102 102) u114 114),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6368,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4298 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5229 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z6566 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4774 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5347 u26 26) u90 90) u115 115),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z6858,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5457 u102 102),Z1638,Z1638⟩,⟨Z2761,Z6150,Z2761,Z2761⟩,⟨Z3735,Z7191,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z5125 u84 84) u124 124),Z1049,Z1049⟩,⟨Z1925,(R Z5632 u114 114),Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z6411 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4379 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R Z5267 u102 102),Z1193,Z1193⟩,⟨Z2187,(R (R Z5810 u107 107) u115 115),Z2187,Z2187⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R (R Z4795 u26 26) u76 76) u90 90),Z609,Z609⟩,⟨Z1487,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1487,Z1487⟩,⟨Z2469,Z6026,Z2469,Z2469⟩,⟨Z3595,Z6896,Z3595,Z3595⟩⟩,⟨⟨Z800,(R (R Z4944 u26 26) u90 90),Z800,Z800⟩,⟨(R u65 Z1689 65),(R (R Z5494 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R Z6196 u28 28),Z2825,Z2825⟩,⟨Z3783,(R Z7356 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7517,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5014,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R Z5537 u102 102) u115 115),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6278,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z267,(R (R Z4256 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1101 u30 30),(R (R Z5176 u84 84) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5725 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6472,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5313 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z5849,Z2295,Z2295⟩,⟨Z3441,Z6748,Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R Z4836 u76 76) u124 124),Z657,Z657⟩,⟨Z1566,(R (R Z5399 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z6076,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,Z7047,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7593 u28 28),(R u65 Z34 65)⟩,⟨Z921,(R Z5059 u84 84),Z921,Z921⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5568,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2949 121),Z6334,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4282 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1124,(R (R Z5204 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u120 Z2064 120),(R Z5753 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6534 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R (R Z5333 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u62 Z2351 62),Z5960,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨Z692,(R (R Z4868 u76 76) u107 107),Z692,Z692⟩,⟨(R Z1603 u79 79),(R Z5425 u114 114),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2722,Z6116,Z2722,Z2722⟩,⟨Z3694,(R Z7097 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4060 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R (R Z5080 u26 26) u84 84) u90 90),Z982,Z982⟩,⟨Z1885,(R Z5607 u102 102),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6378,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R (R (R Z4307 u26 26) u90 90) u124 124),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5236 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5784 u124 124),Z2136,Z2136⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨Z550,(R (R Z4782 u76 76) u124 124),Z550,Z550⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5363 u26 26) u90 90) u102 102),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2393 126),(R Z5992 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,Z6884,Z3531,Z3531⟩⟩,⟨⟨Z770,(R (R Z4919 u84 84) u124 124),Z770,Z770⟩,⟨Z1646,(R Z5463 u102 102),Z1646,Z1646⟩,⟨Z2770,Z6168,Z2770,Z2770⟩,⟨Z3742,(R Z7217 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z158,(R Z4131 u84 84),Z158,Z158⟩,⟨Z1056,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1056,Z1056⟩,⟨Z1931,(R Z5642 u114 114),Z1931,Z1931⟩,⟨(R (R Z3092 u52 52) u64 64),Z6418,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),Z5273,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2210 u47 47),Z5819,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z4800 u76 76),Z621,Z621⟩,⟨Z1497,(R (R Z5381 u26 26) u90 90),Z1497,Z1497⟩,⟨(R (R Z2478 u47 47) u64 64),Z6032,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3609,Z6909,Z3609,Z3609⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4948 u26 26) u90 90),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5501 u115 115) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2842,Z6212,Z2842,Z2842⟩,⟨Z3801,Z7400,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7418,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4984,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5510 u102 102),Z1706,Z1706⟩,⟨(R u120 Z2853 120),Z6244,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4184 u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R (R Z5151 u84 84) u114 114),Z1072,Z1072⟩,⟨Z1940,(R Z5710 u102 102),Z1940,Z1940⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6430,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z386,Z4408,Z386,Z386⟩,⟨(R u120 Z1223 120),(R Z5287 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2246,(R Z5828 u115 115),Z2246,Z2246⟩,⟨Z3390,Z6688,Z3390,Z3390⟩⟩,⟨⟨Z635,(R (R Z4817 u76 76) u107 107),Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u111 Z2484 111),Z6046,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7525 u28 28),(R u65 Z23 65)⟩,⟨Z871,(R (R Z5027 u107 107) u124 124),Z871,Z871⟩,⟨(R u100 Z1792 100),Z5544,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6300,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z285,(R (R Z4263 u26 26) u90 90),Z285,Z285⟩,⟨Z1106,(R (R Z5192 u84 84) u124 124),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R (R Z5733 u102 102) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),Z6498,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4627 u114 114),Z440,Z440⟩,⟨Z1359,(R (R Z5319 u26 26) u90 90),Z1359,Z1359⟩,⟨(R Z2319 u47 47),(R (R Z5862 u114 114) u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3449,Z6757,Z3449,Z3449⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1581,(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),Z1581,Z1581⟩,⟨(R Z2581 u52 52),Z6086,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,(R Z7072 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u76 76),(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5067 u84 84) u114 114),Z940,Z940⟩,⟨(R u100 Z1859 100),(R Z5580 u115 115),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4288 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨Z2083,(R (R Z5759 u107 107) u124 124),Z2083,Z2083⟩,⟨(R Z3259 u128 128),(R Z6546 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z503,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z503,Z503⟩,⟨Z1388,(R (R Z5339 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u62 Z2362 62),Z5970,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3506,Z6814,Z3506,Z3506⟩⟩,⟨⟨Z701,(R (R Z4883 u76 76) u114 114),Z701,Z701⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5434 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z6126,Z2741,Z2741⟩,⟨Z3712,Z7147,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z87,Z4096,Z87,Z87⟩,⟨Z1027,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z1027,Z1027⟩,⟨Z1911,(R Z5617 u107 107),Z1911,Z1911⟩,⟨(R u57 Z3019 57),Z6400,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4332,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5246,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R (R Z5800 u107 107) u124 124),Z2162,Z2162⟩,⟨Z3352,Z6602,Z3352,Z3352⟩⟩,⟨⟨Z559,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z559,Z559⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5368 u26 26) u90 90) u102 102) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2441 111),Z6002,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3548,Z6889,Z3548,Z3548⟩⟩,⟨⟨Z778,(R Z4935 u124 124),Z778,Z778⟩,⟨(R Z1657 u128 128),(R (R Z5479 u107 107) u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 Z2781 62),Z6180,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,Z7479,(R u1 Z9 1)⟩,⟨(R u1 Z830 1),(R Z5004 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1729,(R Z5516 u115 115),Z1729,Z1729⟩,⟨(R u120 Z2860 120),(R Z6254 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z5716 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6450,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4528 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5296 u124 124),Z1235,Z1235⟩,⟨Z2254,(R (R Z5838 u114 114) u115 115),Z2254,Z2254⟩,⟨Z3417,Z6725,Z3417,Z3417⟩⟩,⟨⟨(R Z649 u79 79),(R Z4822 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1547 u90 90),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2493,Z6056,Z2493,Z2493⟩,⟨Z3632,(R Z6996 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5036 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5557 u107 107) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2940 57),(R Z6311 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4271 u26 26) u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1112,(R (R (R Z5197 u26 26) u90 90) u102 102),Z1112,Z1112⟩,⟨Z2030,(R (R Z5739 u102 102) u114 114),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6508,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4679 u114 114),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1368,(R (R (R Z5325 u26 26) u90 90) u124 124),Z1368,Z1368⟩,⟨Z2326,Z5898,Z2326,Z2326⟩,⟨Z3456,Z6764,Z3456,Z3456⟩⟩,⟨⟨Z682,(R Z4860 u76 76),Z682,Z682⟩,⟨Z1588,(R (R (R Z5411 u26 26) u90 90) u115 115),Z1588,Z1588⟩,⟨(R Z2586 u52 52),Z6104,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3672,Z7084,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u76 76),(R Z7744 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5072 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5599 u102 102) u107 107),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2958 121),(R Z6363 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4294 u26 26) u90 90) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5224 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z5768 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,(R Z6554 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4770 u76 76),Z519,Z519⟩,⟨Z1392,(R (R Z5344 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u62 Z2368 62),Z5978,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,(R Z6839 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4899 u76 76) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,(R Z5454 u102 102),Z1633,Z1633⟩,⟨Z2748,Z6136,Z2748,Z2748⟩,⟨Z3722,Z7175,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4121 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5110 u84 84) u115 115),Z1044,Z1044⟩,⟨(R Z1921 u102 102),(R Z5627 u115 115),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4348 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5261 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R (R Z5806 u107 107) u114 114),Z2183,Z2183⟩,⟨Z3359,Z6614,Z3359,Z3359⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1476,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1476,Z1476⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),Z6010,(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩,⟨⟨Z783,(R (R (R Z4941 u26 26) u90 90) u102 102),Z783,Z783⟩,⟨(R u1 Z1666 1),Z5487,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6190,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3778,Z7294,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7502 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z5010 u102 102) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1753 100),(R (R Z5533 u102 102) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6268,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R Z5168 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R (R Z5721 u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),Z6460,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4551 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5302 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u36 36),(R (R Z5845 u115 115) u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,Z6737,Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4830 u76 76),Z653,Z653⟩,⟨Z1557,(R (R Z5396 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7041,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5047 u115 115),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u100 Z1851 100),(R Z5564 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2946 57),Z6324,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4276 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R (R Z5201 u26 26) u90 90),Z1119,Z1119⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z5748 u102 102) u124 124),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6516,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4716 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,(R (R Z5330 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u111 Z2336 111),Z5954,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3471,(R Z6783 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z687,(R Z4864 u76 76),Z687,Z687⟩,⟨Z1597,Z5418,Z1597,Z1597⟩,⟨Z2633,Z6112,Z2633,Z2633⟩,⟨Z3690,Z7091,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4046 u76 76),(R Z7765 u28 28),(R u65 Z64 65)⟩,⟨Z971,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z971,Z971⟩,⟨Z1874,(R (R Z5603 u102 102) u115 115),Z1874,Z1874⟩,⟨(R u121 Z2962 121),Z6370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4299 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5231,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z5777 u114 114) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z6568 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z4775 u76 76) u107 107),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5348 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u126 Z2384 126),Z5986,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,Z6869,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4910 u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R (R Z5458 u102 102) u114 114),Z1640,Z1640⟩,⟨Z2766,Z6152,Z2766,Z2766⟩,⟨Z3737,(R Z7192 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z5138 u84 84) u102 102),Z1051,Z1051⟩,⟨Z1928,Z5634,Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z6412 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4380 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5268 u107 107),Z1203,Z1203⟩,⟨Z2188,(R (R Z5812 u107 107) u124 124),Z2188,Z2188⟩,⟨Z3376,Z6636,Z3376,Z3376⟩⟩,⟨⟨Z612,(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),Z612,Z612⟩,⟨Z1490,(R (R (R Z5377 u26 26) u90 90) u115 115),Z1490,Z1490⟩,⟨Z2472,Z6028,Z2472,Z2472⟩,⟨Z3596,Z6897,Z3596,Z3596⟩⟩,⟨⟨Z804,(R (R Z4945 u26 26) u90 90),Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5495 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z6200,Z2836,Z2836⟩,⟨Z3784,(R Z7357 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7518,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5015 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R Z5538 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2914 120),Z6280,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z268,(R (R Z4258 u26 26) u90 90),Z268,Z268⟩,⟨(R Z1102 u30 30),(R (R (R Z5181 u84 84) u114 114) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5726 u102 102) u114 114),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 Z3197 126),Z6476,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4568 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z5314 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2304,(R Z5852 u124 124),Z2304,Z2304⟩,⟨Z3443,Z6749,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4837 u76 76),Z663,Z663⟩,⟨Z1574,(R (R (R Z5401 u26 26) u90 90) u124 124),Z1574,Z1574⟩,⟨(R u57 Z2522 57),Z6078,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z7048,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7596 u28 28),Z35⟩,⟨Z926,(R (R Z5062 u84 84) u102 102),Z926,Z926⟩,⟨(R u100 Z1855 100),(R Z5570 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4283 u26 26) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1125,(R (R (R Z5206 u26 26) u90 90) u124 124),Z1125,Z1125⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5754 u107 107),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u111 Z3254 111),(R Z6536 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4741 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1381,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1381,Z1381⟩,⟨(R u62 Z2354 62),Z5962,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,Z6799,Z3500,Z3500⟩⟩,⟨⟨Z693,(R (R Z4869 u76 76) u107 107),Z693,Z693⟩,⟨(R Z1604 u79 79),(R Z5426 u115 115),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2723,Z6118,Z2723,Z2723⟩,⟨Z3696,(R Z7108 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1888,(R Z5608 u107 107),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6380,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4308 u26 26) u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5238 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5788 u124 124),Z2151,Z2151⟩,⟨Z3337,Z6584,Z3337,Z3337⟩⟩,⟨⟨Z551,(R Z4783 u76 76),Z551,Z551⟩,⟨Z1447,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1447,Z1447⟩,⟨(R Z2396 u102 102),Z5994,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3534,Z6885,Z3534,Z3534⟩⟩,⟨⟨Z771,(R (R Z4921 u26 26) u90 90),Z771,Z771⟩,⟨Z1649,(R Z5464 u107 107),Z1649,Z1649⟩,⟨Z2771,Z6172,Z2771,Z2771⟩,⟨Z3756,Z7220,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z162,(R Z4136 u84 84),Z162,Z162⟩,⟨Z1058,(R (R Z5144 u84 84) u102 102),Z1058,Z1058⟩,⟨Z1935,Z5649,Z1935,Z1935⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6422,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4397 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R Z5275 u124 124),Z1210,Z1210⟩,⟨(R Z2212 u47 47),(R Z5821 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3384,Z6658,Z3384,Z3384⟩⟩,⟨⟨Z623,(R (R Z4804 u76 76) u107 107),Z623,Z623⟩,⟨Z1498,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1498,Z1498⟩,⟨(R (R Z2479 u47 47) u64 64),Z6038,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3610,Z6911,Z3610,Z3610⟩⟩,⟨⟨(R Z808 u79 79),(R (R (R Z4950 u26 26) u90 90) u124 124),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5502 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2843,Z6214,Z2843,Z2843⟩,⟨Z3803,Z7403,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R Z7446 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R Z4989 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,(R Z5512 u107 107),Z1712,Z1712⟩,⟨(R u120 Z2854 120),Z6245,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z194,(R (R Z4190 u26 26) u90 90),Z194,Z194⟩,⟨Z1073,(R (R Z5155 u84 84) u124 124),Z1073,Z1073⟩,⟨Z1943,(R (R Z5711 u102 102) u114 114),Z1943,Z1943⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6432,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,(R Z4425 u102 102),Z387,Z387⟩,⟨(R u120 Z1224 120),Z5288,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,(R Z5831 u115 115),Z2248,Z2248⟩,⟨Z3412,Z6700,Z3412,Z3412⟩⟩,⟨⟨Z644,(R Z4818 u76 76),Z644,Z644⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2485 111),Z6048,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3616,(R Z6972 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7527 u28 28),(R u65 Z24 65)⟩,⟨Z877,(R Z5030 u114 114),Z877,Z877⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5545 u114 114),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6304,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z287,(R (R Z4264 u26 26) u90 90),Z287,Z287⟩,⟨Z1107,(R (R Z5193 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5734 u102 102),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3206 126),Z6500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z453,Z4636,Z453,Z453⟩,⟨(R Z1363 u28 28),(R (R Z5320 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R (R Z5864 u115 115) u124 124),Z2320,Z2320⟩,⟨Z3451,Z6758,Z3451,Z3451⟩⟩,⟨⟨Z679,(R (R (R Z4857 u76 76) u102 102) u124 124),Z679,Z679⟩,⟨Z1583,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1583,Z1583⟩,⟨(R Z2582 u52 52),Z6098,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,Z7077,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3979 u76 76) u84 84),(R Z7737 u28 28),(R u1 Z40 1)⟩,⟨Z942,(R (R Z5068 u84 84) u115 115),Z942,Z942⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5582 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5216 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5762 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z6548 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z514,(R (R Z4764 u76 76) u84 84),Z514,Z514⟩,⟨Z1389,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1389,Z1389⟩,⟨(R u62 Z2364 62),Z5972,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3509,Z6825,Z3509,Z3509⟩⟩,⟨⟨Z702,(R (R Z4887 u76 76) u124 124),Z702,Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2743,(R Z6130 u28 28),Z2743,Z2743⟩,⟨Z3713,Z7158,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4100 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1032,Z1032⟩,⟨Z1914,(R Z5618 u107 107),Z1914,Z1914⟩,⟨(R u57 Z3020 57),Z6402,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4336 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5258 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R (R (R Z5802 u107 107) u114 114) u115 115),Z2166,Z2166⟩,⟨Z3353,Z6604,Z3353,Z3353⟩⟩,⟨⟨Z561,(R (R (R Z4789 u26 26) u76 76) u90 90),Z561,Z561⟩,⟨(R Z1471 u30 30),(R (R (R Z5369 u26 26) u90 90) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z6004,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3550,Z6890,Z3550,Z3550⟩⟩,⟨⟨Z779,(R (R Z4937 u26 26) u90 90),Z779,Z779⟩,⟨(R Z1658 u128 128),Z5481,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 Z2789 62),Z6182,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5005 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),Z5517,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2865,(R Z6256 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4212 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6452,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4531 u102 102) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z5297,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z5839 u114 114),Z2255,Z2255⟩,⟨Z3422,Z6726,Z3422,Z3422⟩⟩,⟨⟨Z650,(R Z4825 u76 76),Z650,Z650⟩,⟨Z1553,(R (R (R Z5392 u26 26) u90 90) u115 115),Z1553,Z1553⟩,⟨Z2498,Z6058,Z2498,Z2498⟩,⟨Z3633,(R Z6997 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7584,(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5040 u124 124),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1848 100),(R Z5560 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2942 57),(R Z6312 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4272 u26 26) u90 90) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,(R (R Z5198 u26 26) u90 90),Z1113,Z1113⟩,⟨(R Z2052 u36 36),(R (R (R Z5741 u102 102) u114 114) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6510,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z473,(R Z4680 u114 114),Z473,Z473⟩,⟨Z1369,(R (R Z5326 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2330,Z5902,Z2330,Z2330⟩,⟨Z3458,Z6779,Z3458,Z3458⟩⟩,⟨⟨Z683,(R Z4861 u76 76),Z683,Z683⟩,⟨Z1590,(R (R (R Z5413 u26 26) u90 90) u124 124),Z1590,Z1590⟩,⟨Z2625,Z6106,Z2625,Z2625⟩,⟨Z3675,(R Z7085 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u76 76),(R Z7754 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5600 u102 102),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2959 121),(R Z6364 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4295 u26 26) u90 90) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5226 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5769 u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z6555 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4771 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1393,(R (R Z5345 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2370,Z5980,Z2370,Z2370⟩,⟨Z3519,(R Z6844 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4900 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,(R (R Z5455 u102 102) u107 107),Z1635,Z1635⟩,⟨Z2757,Z6138,Z2757,Z2757⟩,⟨Z3729,(R Z7178 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4122 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5111 u84 84),Z1046,Z1046⟩,⟨(R Z1922 u102 102),Z5628,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3030 57),(R Z6409 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4356,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R Z5264 u102 102),Z1177,Z1177⟩,⟨Z2185,(R (R Z5807 u107 107) u115 115),Z2185,Z2185⟩,⟨Z3372,Z6626,Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),Z599,Z599⟩,⟨Z1484,(R (R Z5374 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),Z6012,(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩,⟨⟨Z798,(R (R Z4942 u26 26) u90 90),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5488 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2807 126),(R Z6194 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3780,(R Z7322 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7506,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5011 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5534 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u120 Z2907 120),Z6272,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5171 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),Z6462,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4556 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5308 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2279 100),(R Z5846 u115 115),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3428,(R Z6738 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4831 u76 76),Z654,Z654⟩,⟨Z1560,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7042,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5052 u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5565,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u57 Z2947 57),Z6328,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1121,Z1121⟩,⟨(R u100 Z2061 100),(R Z5749 u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3233 u64 64),Z6518,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4720,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1375,Z1375⟩,⟨Z2346,Z5956,Z2346,Z2346⟩,⟨Z3472,Z6788,Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z4866 u76 76) u124 124),Z689,Z689⟩,⟨(R Z1600 u79 79),(R Z5420 u102 102),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2635 u52 52),Z6114,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3691,Z7094,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4058 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R (R (R Z5078 u26 26) u84 84) u90 90),Z973,Z973⟩,⟨Z1876,(R Z5604 u102 102),Z1876,Z1876⟩,⟨(R u121 Z2963 121),Z6374,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4300 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5233 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5778 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4776 u76 76),Z547,Z547⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5350 u26 26) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z6870,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R Z4911 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R (R Z5459 u102 102) u115 115),Z1643,Z1643⟩,⟨Z2767,Z6154,Z2767,Z2767⟩,⟨Z3738,Z7197,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4127 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1053,(R (R Z5140 u84 84) u102 102),Z1053,Z1053⟩,⟨Z1929,(R Z5636 u124 124),Z1929,Z1929⟩,⟨(R u57 Z3034 57),Z6414,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4390,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),Z5269,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R (R Z5816 u107 107) u124 124),Z2198,Z2198⟩,⟨Z3378,Z6638,Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R (R Z4798 u26 26) u76 76) u90 90),Z615,Z615⟩,⟨Z1495,(R (R Z5378 u26 26) u90 90),Z1495,Z1495⟩,⟨(R (R Z2475 u47 47) u64 64),Z6029,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3606,Z6900,Z3606,Z3606⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4946 u26 26) u90 90) u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5498 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,Z6208,Z2837,Z2837⟩,⟨Z3786,(R Z7358 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7522 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5019 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R (R Z5540 u102 102) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6292,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z269,(R (R Z4259 u26 26) u90 90),Z269,Z269⟩,⟨Z1103,(R (R Z5182 u84 84) u114 114),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z5728 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),Z6492,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4588,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1352,Z1352⟩,⟨Z2313,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2313,Z2313⟩,⟨Z3445,Z6752,Z3445,Z3445⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4849 u76 76) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1578,(R (R Z5402 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z6080,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,Z7052,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨Z932,(R Z5063 u84 84),Z932,Z932⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5573 u114 114),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4284 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,(R (R Z5207 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u100 Z2074 100),(R (R Z5755 u107 107) u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3255,(R Z6538 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z497,(R (R Z4742 u76 76) u107 107),Z497,Z497⟩,⟨Z1384,(R (R (R Z5335 u26 26) u90 90) u115 115),Z1384,Z1384⟩,⟨(R u62 Z2356 62),Z5964,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,Z6802,Z3501,Z3501⟩⟩,⟨⟨Z696,(R (R (R Z4870 u76 76) u107 107) u114 114),Z696,Z696⟩,⟨(R Z1605 u79 79),Z5427,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2731,Z6120,Z2731,Z2731⟩,⟨Z3707,Z7114,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4080 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6382,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4311 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5239,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,(R (R Z5790 u107 107) u114 114),Z2157,Z2157⟩,⟨Z3339,Z6586,Z3339,Z3339⟩⟩,⟨⟨Z553,(R (R (R Z4784 u26 26) u76 76) u90 90),Z553,Z553⟩,⟨Z1459,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1459,Z1459⟩,⟨(R u111 Z2429 111),Z5996,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3545,Z6886,Z3545,Z3545⟩⟩,⟨⟨Z772,Z4923,Z772,Z772⟩,⟨(R Z1654 u128 128),Z5466,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2772,Z6174,Z2772,Z2772⟩,⟨Z3758,Z7234,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4151 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1064,(R (R (R Z5146 u84 84) u102 102) u124 124),Z1064,Z1064⟩,⟨Z1936,(R Z5652 u124 124),Z1936,Z1936⟩,⟨(R (R Z3094 u28 28) u64 64),Z6424,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4402 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),(R (R Z5279 u107 107) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,(R (R Z5823 u114 114) u115 115),Z2242,Z2242⟩,⟨Z3385,Z6670,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4812 u76 76),Z625,Z625⟩,⟨Z1499,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1499,Z1499⟩,⟨(R Z2480 u64 64),Z6040,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3611,Z6912,Z3611,Z3611⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4951 u26 26) u90 90),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5504 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),Z6232,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3805,Z7407,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7449 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5002 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z5513,Z1718,Z1718⟩,⟨(R u120 Z2855 120),Z6248,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R (R Z5158 u84 84) u107 107),Z1074,Z1074⟩,⟨Z1949,(R Z5713 u102 102),Z1949,Z1949⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6434,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4516 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5290 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2249,(R Z5833 u124 124),Z2249,Z2249⟩,⟨Z3413,Z6713,Z3413,Z3413⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4820 u76 76) u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u126 Z1542 126),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u111 Z2487 111),Z6052,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3619,(R Z6993 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7530 u28 28),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z5032,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1845 100),(R Z5552 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2938 57),Z6308,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,(R (R (R Z4269 u26 26) u90 90) u102 102),Z290,Z290⟩,⟨Z1108,(R (R Z5194 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R (R Z5736 u102 102) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z6502,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u26 26),Z4648,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1364 u28 28),(R (R (R Z5321 u26 26) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2323 111),(R Z5871 u124 124),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3452,Z6759,Z3452,Z3452⟩⟩,⟨⟨Z680,(R (R Z4858 u76 76) u102 102),Z680,Z680⟩,⟨Z1584,(R (R (R Z5408 u26 26) u90 90) u115 115),Z1584,Z1584⟩,⟨(R Z2584 u52 52),Z6100,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3668,Z7078,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7742 u28 28),(R u1 Z41 1)⟩,⟨Z943,(R Z5069 u84 84),Z943,Z943⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5583,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5217 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R Z6550 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z515,(R (R Z4767 u76 76) u84 84),Z515,Z515⟩,⟨Z1390,(R (R Z5342 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u62 Z2365 62),Z5974,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3512,(R Z6829 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z703,(R (R (R Z4889 u76 76) u114 114) u115 115),Z703,Z703⟩,⟨(R (R Z1630 u30 30) u64 64),Z5439,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2744,(R Z6132 u28 28),Z2744,Z2744⟩,⟨Z3716,Z7159,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4105,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R (R Z5097 u84 84) u115 115),Z1038,Z1038⟩,⟨(R Z1919 u102 102),Z5625,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R Z5259 u102 102) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R (R Z5803 u107 107) u114 114),Z2171,Z2171⟩,⟨Z3355,Z6606,Z3355,Z3355⟩⟩,⟨⟨Z564,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z564,Z564⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5371 u26 26) u90 90) u102 102) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),Z6006,(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨Z3572,(R Z6891 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z780,(R (R Z4938 u26 26) u90 90),Z780,Z780⟩,⟨Z1659,(R Z5482 u114 114),Z1659,Z1659⟩,⟨(R u62 Z2790 62),Z6184,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7495,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5006 u102 102) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),(R Z5519 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2866,Z6260,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5166 u84 84) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5718 u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4532 u102 102) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5299 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2258,(R (R Z5841 u114 114) u124 124),Z2258,Z2258⟩,⟨Z3424,Z6734,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4827 u76 76) u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1554,(R (R Z5393 u26 26) u90 90),Z1554,Z1554⟩,⟨(R Z2506 u128 128),Z6060,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3635,Z7017,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5041,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u100 Z1849 100),(R Z5561 u115 115),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2943 57),Z6316,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4274 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1114,Z1114⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5742 u102 102) u114 114),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3211,Z6512,Z3211,Z3211⟩⟩,⟨⟨Z484,(R Z4692 u114 114),Z484,Z484⟩,⟨Z1372,(R (R Z5327 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u111 Z2332 111),Z5906,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3469,Z6780,Z3469,Z3469⟩⟩,⟨⟨Z684,(R (R Z4862 u76 76) u114 114),Z684,Z684⟩,⟨Z1592,(R (R Z5414 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2630,Z6108,Z2630,Z2630⟩,⟨Z3677,Z7087,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4036 u76 76),(R Z7755 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u100 Z1866 100),(R Z5601 u102 102),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2960 121),Z6366,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4297 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5227,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5772 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z6556 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4773 u76 76) u102 102),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5346 u26 26) u90 90) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z5982,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5456 u102 102),Z1637,Z1637⟩,⟨Z2758,Z6148,Z2758,Z2758⟩,⟨Z3733,Z7189,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5114 u84 84),Z1047,Z1047⟩,⟨Z1923,Z5631,Z1923,Z1923⟩,⟨(R u57 Z3031 57),(R Z6410 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5266 u102 102) u124 124),Z1182,Z1182⟩,⟨Z2186,(R (R (R Z5809 u107 107) u115 115) u124 124),Z2186,Z2186⟩,⟨Z3373,Z6628,Z3373,Z3373⟩⟩,⟨⟨Z606,(R (R (R (R Z4794 u26 26) u76 76) u90 90) u115 115),Z606,Z606⟩,⟨Z1485,(R (R Z5375 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2454,Z6014,Z2454,Z2454⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩,⟨⟨Z799,(R (R (R Z4943 u26 26) u90 90) u107 107),Z799,Z799⟩,⟨(R u1 Z1674 1),(R Z5492 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6195 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3782,(R Z7333 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5013,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5536 u102 102) u114 114),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6276,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4255 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1100 u30 30),(R (R Z5172 u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z5724 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3191 62),Z6468,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5312 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z5848 u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3437,Z6743,Z3437,Z3437⟩⟩,⟨⟨Z656,(R Z4834 u76 76),Z656,Z656⟩,⟨Z1564,(R (R (R Z5398 u26 26) u90 90) u115 115),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6070,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7043 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7592 u28 28),(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z5057 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨(R u100 Z1853 100),(R Z5566 u114 114),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2948 57),Z6332,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,(R (R (R Z5203 u26 26) u90 90) u115 115),Z1123,Z1123⟩,⟨(R u120 (R u100 Z2062 100) 120),(R (R Z5752 u102 102) u124 124),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6532,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4734 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5332 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2348,Z5958,Z2348,Z2348⟩,⟨Z3489,(R Z6796 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z690,(R Z4867 u76 76),Z690,Z690⟩,⟨(R Z1602 u79 79),Z5423,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2719,Z6115,Z2719,Z2719⟩,⟨Z3692,Z7096,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4059 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z976,Z976⟩,⟨Z1879,(R (R Z5606 u102 102) u124 124),Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z6376,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4306 u26 26) u90 90) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1149 7),Z5234,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R (R Z5781 u115 115) u124 124),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3328,Z6576,Z3328,Z3328⟩⟩,⟨⟨Z548,(R (R Z4778 u76 76) u114 114),Z548,Z548⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5351 u26 26) u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u126 Z2390 126),(R Z5990 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,Z6880,Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4914 u84 84),Z758,Z758⟩,⟨Z1644,(R (R Z5462 u102 102) u124 124),Z1644,Z1644⟩,⟨Z2769,Z6155,Z2769,Z2769⟩,⟨Z3739,Z7207,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z4128 u26 26) u84 84) u90 90),Z155,Z155⟩,⟨Z1054,(R (R Z5141 u84 84) u102 102),Z1054,Z1054⟩,⟨Z1930,(R Z5639 u114 114),Z1930,Z1930⟩,⟨(R u121 Z3057 121),Z6416,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4391,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5271 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2204,(R Z5817 u114 114),Z2204,Z2204⟩,⟨Z3380,Z6652,Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z4799 u76 76),Z620,Z620⟩,⟨Z1496,(R (R (R Z5380 u26 26) u90 90) u124 124),Z1496,Z1496⟩,⟨(R (R Z2477 u47 47) u64 64),Z6030,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3608,(R Z6907 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4947 u26 26) u90 90) u115 115),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5499 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2839,Z6210,Z2839,Z2839⟩,⟨Z3789,Z7398,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7523 u28 28),(R u65 Z21 65)⟩,⟨Z864,Z5020,Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5541 u102 102),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6294,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z270,(R (R Z4260 u26 26) u90 90),Z270,Z270⟩,⟨Z1104,(R (R Z5183 u84 84) u115 115),Z1104,Z1104⟩,⟨(R u71 Z2016 71),(R (R Z5730 u102 102) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z6494 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4600 u107 107) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1353,(R (R Z5317 u26 26) u90 90),Z1353,Z1353⟩,⟨(R Z2316 u47 47),(R (R Z5858 u114 114) u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3446,Z6753,Z3446,Z3446⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1579,(R (R (R (R Z5403 u26 26) u90 90) u114 114) u115 115),Z1579,Z1579⟩,⟨(R u121 Z2551 121),Z6082,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z7068,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7648 u28 28),(R u1 Z37 1)⟩,⟨Z935,(R Z5065 u84 84),Z935,Z935⟩,⟨(R u100 Z1857 100),(R Z5576 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4286 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,Z5209,Z1127,Z1127⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z5756 u107 107) u115 115),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u111 Z3256 111),(R Z6542 u28 28),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z499,(R (R Z4749 u76 76) u124 124),Z499,Z499⟩,⟨Z1386,(R (R Z5336 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u62 Z2358 62),Z5966,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,Z6805,Z3503,Z3503⟩⟩,⟨⟨Z699,(R (R (R Z4871 u76 76) u107 107) u115 115),Z699,Z699⟩,⟨Z1606,(R Z5429 u124 124),Z1606,Z1606⟩,⟨Z2735,Z6122,Z2735,Z2735⟩,⟨Z3708,(R Z7133 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R (R Z5083 u26 26) u84 84) u90 90) u115 115),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1894,Z5610,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6384,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5240,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,(R (R Z5794 u107 107) u124 124),Z2159,Z2159⟩,⟨Z3341,Z6588,Z3341,Z3341⟩⟩,⟨⟨Z555,(R (R (R Z4785 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨Z1461,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1461,Z1461⟩,⟨(R u111 Z2430 111),Z5998,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3546,Z6887,Z3546,Z3546⟩⟩,⟨⟨Z774,(R Z4926 u102 102),Z774,Z774⟩,⟨(R Z1655 u128 128),(R Z5474 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u62 Z2777 62),Z6176,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3759,(R Z7253 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4171 u84 84) u115 115),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1067,(R (R Z5148 u84 84) u107 107),Z1067,Z1067⟩,⟨Z1937,(R (R Z5708 u102 102) u107 107),Z1937,Z1937⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6426,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4404 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),(R (R Z5283 u107 107) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2243,(R Z5824 u114 114),Z2243,Z2243⟩,⟨Z3386,Z6672,Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z4813 u76 76),Z631,Z631⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2481 111),Z6042,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3613,(R Z6922 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4964 u124 124),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5505,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2849 u56 56),Z6236,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3806,Z7412,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40585 ok40585)
