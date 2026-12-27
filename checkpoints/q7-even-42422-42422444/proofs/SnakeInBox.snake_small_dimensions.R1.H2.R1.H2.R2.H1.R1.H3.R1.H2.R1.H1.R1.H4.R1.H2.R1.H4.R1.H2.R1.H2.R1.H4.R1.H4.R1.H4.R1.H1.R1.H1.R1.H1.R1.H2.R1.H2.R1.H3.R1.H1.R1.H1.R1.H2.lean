import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1116992771199516700) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 7822320312737077985344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 666609712141336588) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7379382255801213173892) (lf 13690830855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 12214255668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1035944470984310868) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 828759098391920660) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 136355146301546) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 1103509462792863776) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 8560081971703559094304) (lf 3293455) (lf 3293455))) (node (node (lf 12550627475) (lf 8633895965198249279512) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545776) (lf 1035940071326974004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134550210374361710628) (lf 630578716099051528) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 8781695107665167712298) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 83572212072472) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1026926274868150300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8634112159970596012096) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 8781316788803793485836) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 15704612970) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 1103469878763061256) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284712) (lf 87966836064278) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004497941) (lf 1053965465221333003) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844221082) (lf 7084387488397454164012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576312652513787934) (lf 1103490771497566246) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277083) (lf 7010528450110397169700) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 954846692342661144) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 936823494652641288) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 1044931877553242160) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1138716) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1053954470104891420) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 1008916276150272072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110621361574202983892762670) (lf 765688908372852748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385031) (lf 112155286732811) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1103475376589717516) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 891817184522125334) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632912558071889926) (lf 1026904284635299864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216672799) (lf 1008900882987483180) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288929) (lf 134701986283568) (lf 6510288929) (lf 6510288929)) (node (lf 3260711) (lf 7305766427282834440228) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732825) (lf 15301640220) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747322053) (lf 8412634131997808754742) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 7674593206973476683784) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342687) (lf 1044957171689521246) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 116553869918219) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1117019159478976540) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 8634085144969901506636) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1044912086343942156) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 16376307908) (lf 1103492969312894996) (lf 16376307908) (lf 16376307908)) (node (lf 3383707) (lf 7305658335394219212826) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 136349643374616) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222913568) (lf 900825483422728244) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 1103496271203270726) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 101166210547750) (lf 3424565) (lf 3424565))) (node (node (lf 864779649745617040) (lf 109955995041820) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 1044936277747367944) (lf 8121032777) (lf 8121032777)) (node (lf 3162479) (lf 8560199086184591867974) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 918836583665713180) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150485886046581620800) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 6124985642184786214924) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1138699) (lf 14228185172) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 13690830900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1035951068054077536) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 8560081965106489327636) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 1026932874287022156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371814563866) (lf 864785690750517292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1818826) (lf 134702523777060) (lf 1818826) (lf 1818826)) (node (lf 3227925) (lf 101165807894560) (lf 3227925) (lf 3227925))) (node (node (lf 2214830107) (lf 8265006119719660945432) (lf 2214830107) (lf 2214830107)) (node (lf 9445602263833815416992) (lf 1035944469373550644) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474179749) (lf 828739306377019400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 909828291610361904) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 83571943833624) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 105561572507676) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 8633995070778330677320) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 7305604284502109274124) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552868493) (lf 1106046) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 105565599039546) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 134702523547656) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 891802890870751254) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 1053967664244621323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559227) (lf 7822284272944942678060) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1103509463195516966) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 765702102512386084) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 8486529178191163850776) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 8265006136212335362102) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 7305604282303086018568) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 1071961177267748926) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 9060122652) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1026937269984591900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175328513094792527882) (lf 1026930674659786824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407344877774) (lf 792710506137124876) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81605370723245044590002182) (lf 125353386082356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 29140480991253) (lf 123158724870216) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 1103496267310956556) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162371) (lf 114355115524118) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 94568200896536) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 864791188308672564) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345490641) (lf 134703329247300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 891802892078989348) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293649) (lf 1032220) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853765) (lf 8486457137089800208438) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076843046387410583718) (lf 765686709349597192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 7674737351848366751806) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 136348502523932) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 11543150636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 8634103159368411021388) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 81369766215700) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 864793387331960843) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287311026) (lf 136353669906516) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16510599366) (lf 1103509461987557396) (lf 16510599366) (lf 16510599366)) (node (lf 3260681) (lf 7305703371390492999706) (lf 3260681) (lf 3260681))) (node (node (lf 101165808427156) (lf 8264916047727113371672) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115691389089) (lf 1035933474257109044) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 1103496271471706186) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 7674737338654227218470) (lf 3424567) (lf 3424567))) (node (node (lf 8265006124671624741008) (lf 125351036878876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736542807803314182) (lf 9150485882748046737466) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835899593) (lf 7674728314962298044424) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441009) (lf 1044943972181147718) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 1035930175722176540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 8634031095177303195712) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690250) (lf 7010429357724455305228) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 15435874356) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1053967665586847844) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7674737328758622568468) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1117004865827602443) (lf 5570207763) (lf 5570207763)) (node (lf 105016045559963) (lf 94566456131628) (lf 105016045559963) (lf 105016045559963)) (node (lf 14899822746) (lf 1103496268921569316) (lf 14899822746) (lf 14899822746)) (node (lf 3211543) (lf 8560181050895361425440) (lf 3211543) (lf 3211543))) (node (node (lf 2214830101) (lf 8265042148516679974936) (lf 2214830101) (lf 2214830101)) (node (lf 5570601027) (lf 1035951066443415604) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 5903624711100845686792) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 7305766433879904206896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 954846692946640920) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 1026930672914726940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035269) (lf 8486457146985404858440) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735143) (lf 7305631306099873546252) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046280383705464964) (lf 954857684640038923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1103492968507588616) (lf 5436448841) (lf 5436448841)) (node (lf 2007229) (lf 891809487940616214) (lf 2007229) (lf 2007229))) (node (node (lf 83572884127876) (lf 128651317035019) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1103490771766001706) (lf 1827023) (lf 1827023)) (node (lf 3326241) (lf 7305703376888051138596) (lf 3326241) (lf 3326241))) (node (node (lf 12819112095) (lf 426012) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 7822320307239519846454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 720650713075810312) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 108863999901766) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 100064886702108) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1026943867054456860) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 9150639012831959007304) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449944145) (lf 1044936278015803404) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695889) (lf 136348770959412) (lf 1695889) (lf 1695889)) (node (lf 169328347742228) (lf 136352864600136) (lf 169328347742228) (lf 169328347742228)) (node (lf 1522262859110170642) (lf 1103472078591655956) (lf 1522262859110170642) (lf 1522262859110170642)) (node (lf 3252619) (lf 6272613645666841002010) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 105563317338136) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935583414) (lf 1008906378532012084) (lf 105565935583414) (lf 105565935583414)) (node (lf 140752589668560) (lf 1103496270666399806) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 828759099599880230) (lf 3391789) (lf 3391789))) (node (node (lf 87046201075363972919787536) (lf 900814488306286620) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 9150593966940080570422) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 792708307113869320) (lf 7047274597) (lf 7047274597)) (node (lf 3359079) (lf 8560226103384309628990) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9739988966106397196292) (lf 9329164316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 8412724220483030745172) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7305631310497920057364) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 900825483422728199) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 128657893703776) (lf 136902151184567) (lf 136902151184567)) (node (lf 16510599366) (lf 134704133701654) (lf 16510599366) (lf 16510599366)) (node (lf 3195149) (lf 1044936278955327514) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1026904284635496472) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1008916274136809524) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1103509466014089296) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 8560226090190170095654) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 837769590141796380) (lf 2885984291) (lf 2885984291)) (node (lf 13893181639) (lf 8486457139288823463994) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129425608) (lf 891787498916200456) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391859) (lf 1044949469739286608) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 900825483422728220) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 8634085138372831739968) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 15436144742) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 1117021358905032810) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161192) (lf 891797393312530454) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 7822239236948668891180) (lf 105015911276699) (lf 105015911276699)) (node (lf 696397) (lf 1103475378334548006) (lf 696397) (lf 696397)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 8412634115505134338072) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 125352782102580) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 792708304429301768) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 8560181059691454447664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 109959619084316) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044949476249747652) (lf 8412724213885960978504) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735087) (lf 738667310608580620) (lf 8523735087) (lf 8523735087))) (node (node (lf 385041) (lf 100059182432267) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 116561118134336) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 1103509461182251016) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640414) (lf 108863999754262) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 116558434312324) (lf 837753097467166744) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356211743) (lf 8265096202707324796972) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 1103489672657010736) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 855785095276511268) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 13422362652) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 9150485880549023481910) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7010501413119470108680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162463) (lf 1044946176573243466) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074183301) (lf 109955994845195) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204810) (lf 1035953265466703900) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317522337872) (lf 7674737324360576057356) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1695879) (lf 900819985864507403) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 125358016593996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385285) (lf 134702523645972) (lf 5973385285) (lf 5973385285)) (node (lf 3350935) (lf 7305649328194964455450) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 900822184887795764) (lf 1581121) (lf 1581121)) (node (lf 140752589553824) (lf 1103496271069052996) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337))) (node (node (lf 106113677861009) (lf 94566456066076) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412634141899923931268) (lf 8634112154473037873206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 882806691161735176) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 8560181070686570725444) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205143287027277830) (lf 1138740) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 9150611997831264501844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1053947873035026443) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 128658162139236) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 1103509462390210586) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 1044919782925336602) (lf 3162383) (lf 3162383))) (node (node (lf 10404224882845128286218) (lf 7527091320773662916632) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 141300197695665) (lf 109959619084340) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 134706147213400) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 1044936280029069354) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 954863182198259740) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8486511182484352008250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 936823495189987336) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 100064014286876) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245347) (lf 5682263784414951669772) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 900799099506311300) (lf 13691314252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 12482723892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 1053958869493825620) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7231916391796985692180) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 1117002667811340360) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 15704506474) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210304249880) (lf 1103473179177041956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 8264979098121896673304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9445602264933595545760) (lf 112158642372660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1603338648727093284) (lf 6051162634893771505672) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473729) (lf 855785096081817648) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 1035933474257109020) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745161) (lf 7822338331533634011208) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 891789696731103244) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 125356540198966) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 1103472077786349576) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284664) (lf 1044923081459761174) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 1117015861950873696) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295844155546) (lf 7822257251347178405932) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913288357932668928030) (lf 1103492970520854566) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326235) (lf 7305676355290286866468) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 8412724187497681911832) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 9150422830154240180278) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798886) (lf 74772696449032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8781695110963702595632) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 94567060045852) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 1117004865827602460) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 828759097855049740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385055) (lf 116557292929076) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 12885934144) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 1103478675124649996) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 936857579513495574) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856673923078) (lf 1053925882802176024) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510223393) (lf 1103509463866605616) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 855774095059959844) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 15435874332) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 8633995060882726027318) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 747672310840082440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 1071984267011932264) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 116557561364508) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 126452293746716) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 9150593979034708475980) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 720657306387398676) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1053942375476805643) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (node (lf 16376307860) (lf 1103496267847827476) (lf 16376307860) (lf 16376307860)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 10201579544) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421881) (lf 954868679756480564) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 134703462678598) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 999900283486847014) (lf 3473717) (lf 3473717))) (node (node (lf 1008894837821472912) (lf 112155286732828) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630151028807) (lf 9150449853951027707962) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 7305766411889671651336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3285391) (lf 936857580050448454) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 954865381221548060) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745223) (lf 7822338327135587500096) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1117015861346893920) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 1044936278552674324) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 900814488306352172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1818778) (lf 1103489671851704356) (lf 1818778) (lf 1818778)) (node (lf 3277077) (lf 1044936279357980704) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 864774699795087384) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1117009263874179124) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 7305541231908302716936) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 83572212269080) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 918844280247222300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035271) (lf 9150503904843137646664) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735147) (lf 7453178237092054122508) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835717) (lf 1032203) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352044) (lf 112162668904506) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125297862) (lf 1103486371437723656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105581) (lf 792724797103849494) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840614172431630340) (lf 125352782102539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107373) (lf 8486367059599694495788) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 1103512761730449446) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 8634112137980363456536) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 9150449851752004452406) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 7453178234893030866952) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 107764488273988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 3489890315) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1053958868151468060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893214411) (lf 8634112164368642523208) (lf 13893214411) (lf 13893214411)) (node (lf 16040935630) (lf 891813890684928012) (lf 16040935630) (lf 16040935630))) (node (node (lf 1187979) (lf 125351036878859) (lf 1187979) (lf 1187979)) (node (lf 169328347856932) (lf 125357748158536) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322190992) (lf 134699570364428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 1044949469739221014) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 10200973336) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 900819985864507444) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 134703463465030) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 936838888352776228) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 94561490010140) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571875973) (lf 8634031089679745056822) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 828759097586614280) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 891817185730150462) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 136347495137291) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 100067101294636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 828747003763834900) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 954865381221548043) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685277862) (lf 14228111444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1818822) (lf 1103512760522489876) (lf 1818822) (lf 1818822)) (node (lf 3293449) (lf 7453277323980437848090) (lf 3293449) (lf 3293449))) (node (node (lf 101165338624136) (lf 9150359763266782461976) (lf 101165338624136) (lf 101165338624136)) (node (lf 141300197744825) (lf 105561572507700) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 1103509465611436106) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 891803991590617126) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453030032) (lf 126450682724380) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736546106405347334) (lf 8265060181606887161914) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117020816129425608) (lf 882780299661443080) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457393) (lf 8560289158177139441734) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1053944574500093980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 954868682575216704) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458690218) (lf 7231790286609372577804) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 15301640199) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 15704342580) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 7674755343157132083220) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 112158642372619) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 6863008545114027376684) (lf 103916399648923) (lf 103916399648923)) (node (lf 794709) (lf 134701180977188) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 8560226086891635212320) (lf 3227927) (lf 3227927))) (node (node (lf 2214830093) (lf 8412616101106624823320) (lf 2214830093) (lf 2214830093)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 6051198663690790535176) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7305793455477668479024) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 954846693215076376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1035937872303685660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 8634031099575349706824) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 6272631652368769122316) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891648401546) (lf 1026915279751708679) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691421747) (lf 12483280954) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1103496267042521096) (lf 6510223433) (lf 6510223433)) (node (lf 1941693) (lf 96762929217558) (lf 1941693) (lf 1941693))) (node (node (lf 116558434312338) (lf 136348502573176) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244535) (lf 8265042159511796252716) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 134701583630378) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 7674638258362913259556) (lf 3178789) (lf 3178789))) (node (node (lf 14966595743) (lf 12214255644) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943859833552900) (lf 8412616117599299239990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 8560009900915381501960) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 1044943977549987910) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 102258473926663) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 1053965465221333020) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772262603) (lf 1053952272424058952) (lf 15772262603) (lf 15772262603)) (node (lf 7449944113) (lf 7305766414088694906892) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302667) (lf 8456142859) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 13422805064) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1103473178103300116) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 109961363914776) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935583390) (lf 1035927976698888244) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709957996704) (lf 134702925807678) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457325) (lf 7305703377987562766374) (lf 3457325) (lf 3457325))) (node (node (lf 106113677910169) (lf 1008900880973791260) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 1008906380545622070) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 8560081958509419560968) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424615) (lf 7674737355146901635140) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9150593983432754987092) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 720657310145576980) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 918839882200645643) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332425) (lf 16442392598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 1116976278525083672) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557171361) (lf 1026930672914726964) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 999890383050309670) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 864791188308672540) (lf 2886000675) (lf 2886000675)) (node (lf 15503794375) (lf 8634031091878768312378) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 8560181037701221892104) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 1044957166320730200) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 918839882200645660) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 9150593972437638709312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 666609716570521612) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 1103458883646619656) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 909811792090447894) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 97866870849683) (lf 1117009263874179083) (lf 97866870849683) (lf 97866870849683)) (node (lf 105015911211163) (lf 8486322023603420708908) (lf 105015911211163) (lf 105015911211163)) (node (lf 696349) (lf 1103478676869480486) (lf 696349) (lf 696349)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 8412670144302153367576) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 7084387493895012302902) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 101164196741128) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 936845485422542896) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 229383) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 954875276826345500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 8486511190180933402696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 828753600296828940) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 102258474123275) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 123158187999296) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1103512759717183496) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640382) (lf 114361557975062) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238650343447) (lf 864774695634042904) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 8486457131592242069548) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 1103490772168654896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 909828290805055524) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619609754) (lf 13690830876) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747289283) (lf 900819989488533558) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 6494001586253917896712) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244383) (lf 114361558040656) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221666949) (lf 112155286536203) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 1053967664244621340) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 202317522337840) (lf 891789697939456012) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1695903) (lf 900819990360948790) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 128656551526476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385237) (lf 1103486372243030036) (lf 5973385237) (lf 5973385237)) (node (lf 3449251) (lf 7453223280784909303834) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 125354526933016) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 1008908577555300404) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 134703328460868) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 891813892429758502) (lf 3309873) (lf 3309873))) (node (node (lf 123705863905425) (lf 100059182432284) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670170696942895236) (lf 1035927978309894198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032805) (lf 891813890416492552) (lf 8121032805) (lf 8121032805)) (node (lf 3441003) (lf 936856480538820676) (lf 3441003) (lf 3441003)))) (node (node (node (lf 84122371432581) (lf 12214255627) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511117) (lf 128654404042796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 1026937271729553492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 738671708655091732) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 918844280247222279) (lf 14026940557) (lf 14026940557)) (node (lf 136351858475160) (lf 136354743648356) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426865689) (lf 1103472079396962336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845061103626) (lf 7822239225953552613400) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197695649) (lf 954875276826345524) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139018789) (lf 1103509466953613406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1008906378532012060) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8634085135074296856634) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 8560226073697495678984) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 864793387331960860) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8412616123096857378880) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 5903624713299868942348) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 900803497552822404) (lf 13690830859) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 12885426228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1026943868799320160) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 7305703368091958116372) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 954875276826345483) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 819749693805723692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900403601361141784) (lf 1103475378200330276) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178773) (lf 909828290536620064) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 7527136356769936703512) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595480224) (lf 1008922871206674484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 6272523563778688778248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 882806693846089776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 10200743947) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1053947873035026460) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8265060189303468556360) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 6272586616372495335436) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 16643981323) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215908654132681342992) (lf 128655075131446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1103473177297993736) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521933496) (lf 765702099425329174) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801155093) (lf 1117015860944044043) (lf 46732801155093) (lf 46732801155093)) (node (lf 846779546229620890) (lf 8633913990591875072044) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576329145188204574) (lf 1103496269055787046) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3440925) (lf 7453250307880231714852) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 9150593950447406153752) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 837769594705231926) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 1044909887320145928) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 909831590682116158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 94560953008139) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 112158642372636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 8634103157169387765832) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407344877774) (lf 7010555458514021908492) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 112163608428616) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 1103490769752735756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17248821441) (lf 108857557303318) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 1116976278524887064) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 1035922480751755308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287299617) (lf 1103512762401538096) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 8560145024297365651492) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 15704342556) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 8265096208204882935862) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394278) (lf 6494019600652427411464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 123154362794012) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 128651317035036) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1008918475173527628) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 738671705165316116) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 126458065109076) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154714382484) (lf 134700107235348) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635262088) (lf 7379472332187444281368) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691421857) (lf 1008911876090232884) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 1103509465343000646) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 1044936279760633894) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453079192) (lf 116553870114844) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027628456416746422278) (lf 7822320309438543102010) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608659657) (lf 855758701897170952) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375473) (lf 8560226107782356140102) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 29140078338053) (lf 1008908577555300380) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 8265096213702441074752) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 14228217940) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 15033172020) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7674728321559367811092) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1053954470104891403) (lf 1543675923) (lf 1543675923)) (node (lf 11584834533905444192282) (lf 918828887084269612) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14899822746) (lf 1103490771363348516) (lf 14899822746) (lf 14899822746)) (node (lf 3326229) (lf 7674701306558673305632) (lf 3326229) (lf 3326229))) (node (node (lf 1946378261) (lf 7527172385566955733016) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 116556688949300) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 630578720528236552) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 101166881636400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 864774695634010119) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 954873077803057180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 8265096218100487585864) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 693631314334793740) (lf 7449960527) (lf 7449960527))) (node (node (lf 774698310208405636) (lf 94561490010123) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879678096) (lf 116560715481146) (lf 11879678096) (lf 11879678096)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 101166210138134) (lf 2105533) (lf 2105533))) (node (node (lf 117108257235091) (lf 1117019160485757030) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 864785694911365164) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 1103478677137915946) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 1035911485635477528) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 864791192469504054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 693629115311538184) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 1044942878038360132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 9328558108) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1117009263874179100) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 9150620998433449492552) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040902862) (lf 936849886958714892) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 126452897726516) (lf 1187975) (lf 1187975)) (node (lf 169328347856916) (lf 126457259802696) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322158224) (lf 1103509461450686476) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 122052099637270) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309471) (lf 918834384642424884) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 134704134553680) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 999889283538681892) (lf 3309867) (lf 3309867))) (node (node (lf 87046200935750735069642768) (lf 819749693805658140) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 954863185017077814) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 8560181067388035842110) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 136348770959388) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 9150621000632472748108) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 7453178241490100633620) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1026922976333217803) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 125359358771296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2015454) (lf 134700912082966) (lf 2015454) (lf 2015454)) (node (lf 3326217) (lf 891813891624452122) (lf 3326217) (lf 3326217))) (node (node (lf 101165808427144) (lf 774702707247513624) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115691323553) (lf 918844280247222324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 1103512764146368586) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 8560181054193896308774) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 136347495333916) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 8412634134196832010298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093924) (lf 7453376393276635529224) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 999910174259609674) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943604235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1116994970222805020) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8412724209487914467392) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 7305577262904345001996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 15301640203) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 16643981364) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1053968765098475622) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 8560226080294565445652) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 7084369473998944649260) (lf 103916399583387) (lf 103916399583387)) (node (lf 794701) (lf 1103509463061299236) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 1044923081460219936) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 8633977029991542095896) (lf 1946329101) (lf 1946329101)) (node (lf 13356277955) (lf 123153758814260) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 666607517547266056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 7674737344151785357360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 1008889888475185176) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1053952271081603100) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 9150539933640156676168) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 7010501415318493364236) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 1026915279751708683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 109964048269376) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 134699301928968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753864851644) (lf 1044931877552914454) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 954846693886673028) (lf 10200776728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 8633977040986658373676) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1103509463463952426) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 792723700276658212) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 12482723868) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 8486403093894271664182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 6272631650169745866760) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277145) (lf 1071965575314260038) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 102258473926667) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 1117015860944044060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 1117002667207360584) (lf 15772278987) (lf 15772278987)) (node (lf 7449747505) (lf 7305793435686459179020) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695883) (lf 837769590141796363) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 116561923440716) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933445) (lf 1103475377126588436) (lf 5704933445) (lf 5704933445)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 112160387203096) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550622) (lf 100064014286900) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589668512) (lf 1103509464806129726) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178801) (lf 8781442903887011250214) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954585) (lf 1035922479140667420) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 8634103147273783115830) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032807) (lf 8781442887394336833544) (lf 8121032807) (lf 8121032807)) (node (lf 3457383) (lf 891820484265033796) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205138888510980100) (lf 11543863340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 123156845821996) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1008922873220038740) (lf 130305886822541) (lf 130305886822541)) (node (lf 135256306630834) (lf 6493992585651732906004) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 9731940489) (lf 1008911876090232839) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184537) (lf 15033417824) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769429) (lf 134705744510998) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 7453376403172240179226) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 83571339853848) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557105825) (lf 1035937872303685684) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442787) (lf 134705073340504) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 7305703380186586021930) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 900819985864507420) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 954865384040333370) (lf 15503777987) (lf 15503777987)) (node (lf 136355080077512) (lf 8781541966586139164680) (lf 136355080077512) (lf 136355080077512)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 954868679756480540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1008911878103760960) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726093) (lf 8191020978444014092300) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 15436177510) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 1103463281693196296) (lf 16040730831) (lf 16040730831)) (node (lf 206716307046488) (lf 101165807435798) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1220629) (lf 1117009265149542484) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 8633895976193365557292) (lf 102816351084699) (lf 102816351084699)) (node (lf 630813) (lf 134702523793446) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 7305658340891777351716) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 8634031073187070640152) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7379535399074901999670) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 882780298318888968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 8560226095687728234544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1105948) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 1008918473160097820) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560226109437932765320) (lf 8634085142770878251080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438324303) (lf 7305658327697637818380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 105557411659787) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 125357211287616) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1103463281961631756) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563509310) (lf 12348751894) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84022336846697872777953286) (lf 900803493189877784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 9150539918246993887276) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 1103492971191943216) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 101166076330020) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 14227767324) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 7822338321638029361206) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 1044949475108126800) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 116553869918215) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 125352782102556) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 954875279644983372) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317119488048) (lf 8191246158425383026700) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 927828394321723526) (lf 918834384642424843) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957927) (lf 136353133035596) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 1103489670777962516) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 126454038577176) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 1035930175722176564) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103509465208782916) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 909828290939273254) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454617) (lf 102258474123292) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 1053942376819408950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258185) (lf 936849886690279432) (lf 7047258185) (lf 7047258185)) (node (lf 3457387) (lf 999906875724726340) (lf 3457387) (lf 3457387)))) (node (node (node (lf 110511187435657) (lf 12482723851) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 136350985551916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8634112170965712289876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 918844284206678088) (lf 10805715081) (lf 10805715081)) (node (lf 1116998273120780440) (lf 15301853284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769417) (lf 1103478676466827296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303))) (node (node (lf 10671579283) (lf 8264961083723387158552) (lf 10671579283) (lf 10671579283)) (node (lf 141300197630113) (lf 1008918473160097844) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603338648727339076) (lf 1103512766159634536) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375425) (lf 7674737340853250474026) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 1026920777309929500) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 9150593969139103825978) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 8781587002582412951560) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 900822184887795740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 8633977051981774651456) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900334283) (lf 6051198665889813790732) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 900803498022609030) (lf 14227767303) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 13422362676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 7674638249566820237332) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 1008918473160097803) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 837764092583641132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14966939803) (lf 1103478676735262756) (lf 14966939803) (lf 14966939803)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 7822284261949826400280) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933327044768) (lf 1026937269984591924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 125909316706469) (lf 6493884492663606050824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 891813893100847152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 10201686040) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 1116998268757737500) (lf 30239724199971) (lf 30239724199971)) (node (lf 128106595147973) (lf 8412634141893413404744) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 828747003226963980) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 16644137080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106114751766673) (lf 12214845494) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1103478674856214536) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410180968632) (lf 792723697592205334) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46732801187861) (lf 123153758814219) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 837764097147093036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 134701315194918) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7674611236765148987428) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 1008889887871205400) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 7822284278442500816950) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 6272586614173472079880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 936853188446388286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 3489890311) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1008922871206674460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 9150611991234194735176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040935654) (lf 7305703363693911605260) (lf 16040935654) (lf 16040935654))) (node (node (lf 647215) (lf 116557561364532) (lf 647215) (lf 647215)) (node (lf 837769598262853778) (lf 116561655005256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265082710607389065360) (lf 1103492968776024076) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303889002688) (lf 1044943972181000214) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1253401) (lf 83571339657240) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 837769590141796404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738332016672) (lf 134702926594110) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162411) (lf 7674737337554715590692) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 16643981340) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 8412670160794827784246) (lf 125908377215173) (lf 125908377215173)) (node (lf 8781695141208057757862) (lf 7305676339897124077576) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 7453376422963449479230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 128649974218763) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 136347898544156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 8486529206778466173004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 792714901499068436) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 100064014286859) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1103503964429336596) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913))) (node (node (lf 87971199090824) (lf 7822194189957278826520) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691389105) (lf 1026926274868150324) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 1103512763877933126) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079184) (lf 123151745187868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 8265042167208377647162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 7305793433487435923464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408241) (lf 999907975236354118) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1026922976333217820) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 8412670166292385923136) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 828743704692031500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 15301640244) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1035953267077333092) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 882786896731209748) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 1117004866834595916) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 1116987273641361452) (lf 105016045559979) (lf 105016045559979)) (node (lf 1654938) (lf 1103492970386636836) (lf 1654938) (lf 1654938)) (node (lf 3162391) (lf 8781505950983259668512) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 7822320290746845429784) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1026943867054456884) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 666607513118081032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 1044936280431722544) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 918817891967762443) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1008916274136809500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 8412670170690432434248) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 828750301761896460) (lf 7449960495) (lf 7449960495))) (node (node (lf 918813498284261508) (lf 819749693805658123) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352016) (lf 123157785346106) (lf 12886352016) (lf 12886352016)) (node (lf 5436465225) (lf 1103490769484300296) (lf 5436465225) (lf 5436465225)) (node (lf 2007277) (lf 882802288551657494) (lf 2007277) (lf 2007277))) (node (node (lf 117108257235077) (lf 126453166358630) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 7527172396562072010796) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321375) (lf 1103489672254357546) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089))) (node (node (lf 10805829787) (lf 11543085084) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 828750301493461000) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342675) (lf 936857586492899398) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074084997) (lf 100059182235655) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 116556688949276) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758980291) (lf 1035937873914544200) (lf 13758980291) (lf 13758980291)) (node (lf 131407344877774) (lf 101164465717260) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302673) (lf 136348502523956) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 128656283091016) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 1103512759985618956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227907) (lf 127550328864790) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 102264782405656) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299327646) (lf 954863182198259764) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345375905) (lf 134705745166440) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326251) (lf 828755801064947750) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972919820304) (lf 864785690750451740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 7674638242969750470664) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 936853182003937342) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 8455946251) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1117004866230616140) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 828750302298767380) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 102263037575179) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719513) (lf 126458870415456) (lf 106115288719513) (lf 106115288719513)) (node (lf 2015430) (lf 134701180551190) (lf 2015430) (lf 2015430)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635262088) (lf 819738698689445912) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 141300197744801) (lf 954873077803057204) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007363) (lf 134704133767248) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 936839987864404006) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 8456142876) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 8265096210403906191418) (lf 13490512067) (lf 13490512067)) (node (lf 128108541542600) (lf 7674737322161552801800) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359091) (lf 999913472794493008) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 9328361479) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 102263037575196) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 8486511185782886891584) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 15301959780) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1032244) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1117019159881777254) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264484952) (lf 765696601867108374) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 1053958868151468043) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 7379517379178834346028) (lf 105015911276715) (lf 105015911276715)) (node (lf 794653) (lf 1103512761596231716) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 6272640672762163413028) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 8265060162915189489688) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 1035953265466703924) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 720650709317632008) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 891809489148756016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 1117002666804314140) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107132035209) (lf 954873080621727816) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735119) (lf 7674584201973245181964) (lf 8523735119) (lf 8523735119))) (node (node (lf 253969) (lf 1053936877918584843) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 112163071557696) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 1103503963624030216) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438225983) (lf 1071953475719790614) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 819738698689249304) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 900814491930394668) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338137) (lf 134702523875376) (lf 6510338137) (lf 6510338137)) (node (lf 3227941) (lf 8560081973902582349860) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 12885426204) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 8633977046484216512566) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342681) (lf 111063023157322) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221601413) (lf 105557411463179) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 123153758814236) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246211) (lf 8265096220299510841420) (lf 15772246211) (lf 15772246211)) (node (lf 7047094321) (lf 7453376395475658784780) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302663) (lf 900819985864507399) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933397) (lf 1103478675661520916) (lf 5704933397) (lf 5704933397)) (node (lf 3326211) (lf 7453205266386399789082) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015844192414) (lf 864793387331960884) (lf 105015844192414) (lf 105015844192414)) (node (lf 1153045214564843680) (lf 1103490773510832196) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211569) (lf 855785095410728998) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 1116987273641295900) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 1026920779055136822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274569) (lf 855785093397463048) (lf 7047274569) (lf 7047274569)) (node (lf 3359083) (lf 8191246189211708604484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205143286557491204) (lf 425995) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 8486529211176512684116) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 7231862348601457147924) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 1008911876090232843) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897432) (lf 126459138850916) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426865737) (lf 1103490770692259866) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 7674737332057157451802) (lf 3326221) (lf 3326221))) (node (node (lf 10404098780955983101962) (lf 7379517368183718068248) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288670369) (lf 1117002666804314164) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 134705744511064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 792726998811541546) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 918834384642424860) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8412724206189379584058) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 909801897425715208) (lf 1925227) (lf 1925227)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 83571943637016) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 1008911876090232860) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 8634103152771341254720) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 8559955859918876213260) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 15704342539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 134699301388296) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 891800691847462934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139004465171) (lf 116556688949259) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221098) (lf 819749698637578284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 1103489671985922086) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 9150539907251877609496) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 7822257256844736544822) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 891787497707847688) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 999895880608448560) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 229387) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1026932871938015260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 9150593976835685220424) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324271) (lf 7453232280287582666764) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385035) (lf 109960223064116) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 126456722931776) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 1103472078054785036) (lf 114912724066449) (lf 114912724066449)) (node (lf 1720444884026638398) (lf 127555697704982) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256524826167014998022) (lf 1008889885857382424) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705591) (lf 954857687458938924) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1103496269726875696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 1044936279626416164) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749213) (lf 15033171996) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 8265060179407863906358) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 127555697705048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 116557292929052) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1053968763756265500) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8412724216084984234060) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 999876089399148556) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026920779659116598) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 13691240524) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 1103490770289606676) (lf 5704818709) (lf 5704818709)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349909) (lf 128653061865496) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028256) (lf 102263037575220) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1103512763743715396) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 936849888703545382) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454609) (lf 105557411659804) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 7822284280641524072506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 101164197281800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 909835982286176326) (lf 3539307) (lf 3539307)))) (node (node (node (lf 684626317392527492) (lf 12885426187) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 11543756844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 9150621005030519259220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523817079) (lf 7453250299084138692628) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 136354877866086) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769369) (lf 134700912541728) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 7010555469509138186272) (lf 3260687) (lf 3260687))) (node (node (lf 12550660251) (lf 8412535036313332006936) (lf 12550660251) (lf 12550660251)) (node (lf 7121298999747529801888) (lf 1026932871938015284) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603338648727339044) (lf 5460866824533992112136) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408193) (lf 8781559999676346351658) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 1053942375476805660) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 1008908579568877626) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 1044909887320686600) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p34198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b606486f90dfa200c3f986e30f2e01cc00383e4a2d7032437c86fd10061fcc371879707ca001c03a516980d603728b3c4150969459603c90efa1de07428afc1a5011a457a8b1c0d10559458616a8742a2bf044c16a90bca2bb00dc051515b81a20aba8acc6e70e95455e075848b2285454e24180610726454a8aac06122a710241f3514ba29603228a8c4a709e1453e030840907d5423e84780c8a29b03dc06e514b8dfa1b9c03a47038e060322292c6b70a4904fe030814f027d452606782aca28f17e422451458dce1eaa8a1c40f0da3018436847138fe61c4a8a0c6f90191088e111822c8fe3201c3f88666a27f0cd454c513b80c244ea89ec6e70eb144ee01d8070a273053c074828d0e8544de030803d083601ca1a2c199019e1adc1a2909b86b20aba3a1c061219a1efc3a1822b001e001484d50cd80c21bac38b90cca26b01840a78142a147032485181d0a267430c38f50a9802a032485486cc8e9b1efc3a6478d8fe61e32898c1f705091e763bd879ca25f0d9c15750b7a16e0322896c05504e644ae0fb82188df71bec0645129a1de072a893c2df070944960fa90b0a247057c17f512180c2038404f8073223f1b9c379511d822604f2122c303048942060359080a237023c122475f900e1d7a88cc33506b9445e406876f900e1dba88ad0c30e59444e06782aea223040c157509d812603e413b909ca21f07742ac510d8ff21e02885c80120c319fc34c476da0c21db23fcc7fb0ff11c0638080c8a2130ad41665107856a0c1a3bec35d0efa1db2322c5970c89441615a82caa20706d41ab51018ba6401a87fc2bb067e0c1a87ec0f7217143ee24e864a9013202c40490748e0f1c1c40286e4a1f30ad4183876d10161fd434c50f78952192a87ac49d01b91cee07a873aa10b033c0699084a1e7034432550f1848e032485487488e8f200c3a3473f8fe61cfa877c72d0dcf1fcc37350e380ca438a876c063027d43ae0a781caa17b018c85e50e990161db2873c2cb21cb41cc34c503d809a40f2871c03900e11d7e3af82ca8de3201437850e19ff61f1a868c08f00ca07cc868824721bf1cf486ec8050e91436e03290d0a177066c0c380c9014242de37c88030ddd1cee04990b68db318ac53146d58f3a032436c87028d971cec3a186cb0daa1b8c3cd90baa1b31bf406446d181921be437e86cb0da21b8c3cb90bba17601d286bc0c907ce1bf486ac7f30f2d434e3a187bf0f3543460f9822ca19f0e4c1f647138e2604f2866c071000604f2865c04f2045432604f82a50de21d5e4028756a18f0264862c49701b9430686080c8a17f42fc06450c38fe61c4a860c7130fe61bf285fc6ff207204f285ec0c90dfa1b4438981448eb71b543ad50bb800e0f9a85cc09321091c3e401870ea16f012c05650a180c6428285ac063007603a40a790b380e2421e06490870dc542c603582df046d1c863f18720a12f425c39d50af834604f2856c8030e7501fe034807e8e3b201438e479390061e4a855c0c90dfa1b443cb83e4a153201437d50a786da0d4a852c7290399423e8478700a147421c39450a18226427e06486fd0da21c4c09f509d80aa02b238ac7150fc61d0284dc13d00e24266387909790061b8a84ac72b212720143835091885a13a212cc09704b1423e115908d8daa1d0a35fc6bf0bf6422e40687d9900e1f62111c74301921b54380421b84360074111508983e608aa3aac2a501921d54843c8030df1421602980aca107033c1ab508183ea08da042c06901091fae03581f504711b7636e87eaa0ff19fc35d907d9ffa1a5a83dc01f00620862807c051201d41e628f84ec9fff19fc7ff476b8cf60f0427046df8dbe1daa83bc1ff040219d22f3c6770bce1a82370c6e1101141d633f86bca0bb41743b650738fee41c6403875e8db71fe436d878106b91b8637087f50d3541be14f835ca0db0474166506b8d1a19dc36182f10d4541a633f869aa0cf40cc019477d8dc21df2832c6870d79418e0e3835ea0c31b843be835e8ecf202c3b347618ec20d7c36d8780a0bf0acc166505d90161fd282dc6db0ed20b6282cd0550ce91c9639290578ff61d8282ac02d005e15da829c20504ad133e30e845308ed131626280d1099d4146343833b05ad413e00d802f07ad4136192904b812e07dc12b4c6b80d203fc03f4c6798ce17442ed8c6c98cf31ac2ea8c66a09341246fc84071be11a9e36086a6a09341046fd840b1bdd411e1958324a08b1a2c3525043865a1ad2820c41d080a37ca81fc06d0d1e0fe281ec06901fa0574040503b8f3240e63f18714a06f0fe481ac5a70b6219d2819c1f903f619d2818c68f09d601b424f83f8a05f1a2c350502d89520372815c66f09d940a636186a6a04f1a24352502581fa01a40b1807e8f73200c3dc41eb819a035c0f341e583d6033c0f2502380d210dc04150218a96407e24d84cca03b01a407f8082a03701a421a8082a033040c80bc377055d153e2a786b4a02b152435a501389da13ac3479011893201b4212839507f1403e03481010866020a806c069093210b41fc500b80d204042198080a01307f412a50078d3215fc802c7f70f93201c3e450038c4a1ad2800c5bf047d12ee25d84c301b93ffe34c86bb1ffb1fd47fdc80b10113fe6341869a9fef0a8c32e4ff585760ccc182423f83fa08fa133c2a304cd) (ReplayFast.packedGroup 6 0x49061b3923ca39b0df41ba86b484fb09f48e6523f83de44ec84b822aa47b041c157523b884e0fe291cc4870f8942e607c90b8a46f0d9c154437186e21ad291ac0732467447c05052318c3a185a8f3c0ff23cd429638790a4a45f159c2c651e7809a479a916c29721b148ae2a581e6a45309f435a5227860606940ba434b86960372912c1b92305488e0dc902c8e6f07c4123873704254886326864b243f15b430b521d8a8a12d290dc38d07c9486630f8286a42f073405092158de21caa909c037030e44a2908c4a90c99483e2b38616a41b1c24379520b8e2a08c2904c2b50609481e23280a0a047040481152058dc6480e38791caa40315140e646d3a1da40e4369515fa2be01da8ffc499098d47f61b586b4a3f700c41ec51f9884601e28fbc41f00f147d600383e4a3e71cd422d83aea3e314f40e69115a22a43b28f7c22d0e8a1e741f451ed8f8a42928f5c4dd025147a61628130a3cf058403f51e5a1da44cc0bb470b8e161b4a8f1c023043147860f990ad0e8e08ac12582d306020d3a8efd15f00f1477603a90972111476e3738074a3b3129c8ebc39507f1475612e80aca3a7013c03f51d1871a0f9a8e7c36905ed473623980b0a397068c08990ec8507129c06e427f85061acc13f51c9872a109c1ed51c78f4e12d28e2d03921d9470e30e86b4a38316241ed51bf8e1e42ba8dec30106b20d3a8ddc0fb08e202c28dcc39507b546de3a68246a36b187c142519f8de6461e86190eca30b456403a4399873219d28b3c071213242ba8b2c07122bf1b8c38790eca2bb1d9c3ae47378e6e1d2a8abc0fd22ab05748a3c04d00fd4326072804104ca43228a0c42f232144e63a09039028944860a790aea1f31a4c17650d1a1a60f9a37ec06b0df9433e0309164a193022c86450b7811642da111c065044542ee34190f8a16b038c85d503780da40da824c09122ad1b5624586d48d97019c3655045833a42d2818d03109d909160478244a08303b48b3502f8122451a292c4950a49202e14c915e900f1234867480581164482401c67720891fee2e790488fe706748cf47ef80da461a3f6c06d230904fe0ce813e8fc7067489c47e1890a45523eec08b22b91f5e14990d08fab107c820407580c201d2038c06100e101de030807680e70184039407980c201e20bac08d02e908ae032822a8147022c05140a78116029a123c08f048d05de046817682f702340bd43e980ce0fa21f3c06707cd027e045809e888f024422343e580ce0f921f6c06707d90fae03383ea82f302340bc422f80ca08ba119c065046508b6032822c84630194118414580c605120a0c0630281050e0318142827b018c09e444581221112050c08b0141029604580a48497023c125444981221122124c08f04911f4e33b902e8fa31fec3e947698ff61da23e5c7fb0f951d4640387508d9f1fcc36747b38fe61eca39bc7f30e6d1c263f987088f8b200c8a046c990061b223cfc8030fc11e1e401879e8f0b1e1c3c247758f0e1dd23b2c7870ec91c9e3c387268f871f143e147cd8fda1f723e0c7ed0fa91efe3f687cc8ccf202c33347bd90161f5a3bdc80b0fa113463bd84d08f6f1dec3e047b58ef61eda3d6c77b0f591e463bd87908e731efc39c47af8fc61ef23c5c7e30f691cbe3f1872e8d9b20143664735900a1e2a36bc8050e69199e3f7866689a31ebc26840158dae0052369c6d300291b3e36780148d9b1b3400a46c98d920052894c0e900c244a28d9c303034a0a541a1508980ca4222857c11300c642ba8d4c19b235146c607a804b00fd179e34485e6a0a7025c82946a78cee1a9a813c677204d40a633b9028a35f017480d5021820a408205ac093016902c604980b08b1f19e42c7500180d6400211bc06b046d116604c8458847701ac11d423980d608e211ec06b0479096e04b825a84ab025c12a4257812e095a804c09720111a8633b86a089c719ec27143f980da0fe2040c0690101021e0348086815f024c05740ad812602b2059c0930165163633c858c8b2b19e42ca45918cf216422c9c6790b25138633d84e089cb19ec272408380d2020a352c6770d491a8e33b86a2830702540c1501d809e4072865c101219508fe035823ea35b188435a51ab82b60732894d12900e146a6046810f030a05d28b2c545083e45928d3c5730065469623884c88ea71fb43a950e381d6438a3abc28f01de0d6c15247498eae1d22801c6c5065a400a8d1c62508ed44760d2806505aa44723bcc05302611dde8618776870f1efc3bc437f870e1ab41bf47a58ef61e92635c04f18d51c6e401871aa343022c07282650082027a8cfc10d029204f28cec287233703e4157519985de0aba8cbc02f07b9465604a81b72305464e0fa821e8dff0fcc27740c981921bfc3f187bd0a41402e028900aa32301a40278082a31f012c812518d8dfe03228c5c04f2049462607f8023003a461e2178082a30b041c24c80dca307041c8c0c49b01b942de85b80a2a2ff27c419d8a048e171f8c38546fd80c2032403086fc8e270d6c0e546fd846e1bf416987128f2f032437e87f30f2e453a8bec7930dc51b5603080910daa454a8bdc7870f0a0d828bcc45b099145de33f90e4a2eb44540e851478726451a844c293211145ce083916ea2e31e543d0c8050f4145be04b80dc8df3018406486f910061b8c03a80050445)) (q (ReplayFast.packedGroup 6 0xb541aa8fcea7a30abc7cd53cf80da13ba9e6c59f11313e7e91e8f9ea7971cd41d653c980da4f1e34584eea78b377c0a88d9aa27344e411953c39ff64f0631886b8a77f0cec832835d277b1e1440953bb821a427a424c0cd055d20a64248828a77315942e453b7802e008c10f53b581b2033426653b3803a08da9d8c6e90f3210241f2800700e50d0e0cf8342a75f42640a153ad851a088a365c6cb04594eae12d8257057a0cac19053a9871a0ffc1f253a783de4e9614d822ca747138409a53a187ce031c11651db896a476c3d5539f809603d404047a38906117422283ad0f1a1e8a9cec4a707f14e6e2d987eaa733190c2b685c2a72f09c4156539581a2193a9c9c10f031605da9c8c29101ca43629c7d077046d4e3603181ab0e014e2e07b80ac873f0e7c33a5389852608ca9c3c1a902894e16225925ea3cb068c0898185029247929c1c0f501054e061e980590b254dfe948869ca6fb154497d84baa5a30ca4968485f90be4df44a0812514914df609081271335217e4b889e902462e1a418c06903ba059a414c81f1062049c4144849a6fa2124092885ea6fb048c09088c2a6f701ac11c802901b94de63fb87c90af94dde19486b4a6eb1a4c33a50438d8a410a9b9c04d01094dc62af857ca6df06c48b7536d8cfe1a5a9b5c45308f923462b288d087bf18ac2af83df0bf54da631485630bf50ee61dc83cb0065465e00d9196a6cf0cec1af521f8132025c90f5365853e196a9b1cf4f1eba17e47b347cb8f961fa29b0c56526bf0fcc2e45245a48a01d27bccf791ca209847c748d18bca1632436c8d1024e21b29aec4b10cb1143604c80950a19484e0cd9212a6b712f42ac4e6f9ff61aea735ce6f1cd6061c7075359859a3cb63b288010d353c8633c86230d693c5e3df87629d4b0acc09082cc8dff1a3c37f4e45867e3ffa71ac26304be3912463d2210c29218e3fb90712209213671a82611e5920ce2af857e90573c8475282d51e2d2086410884d1056049c419484d824604844634821904221340928862a6af00640148218a6ab00dc0385353855e09fa2d2c5a50ce94d463e68772a69f0a1406582aea4f7122c93d534d8aca19d29a5c019269300a410f53478d064d1a82dd05b101d4d169a282d8a68f0b6434d93458dbe20029a1c4cd08f54d0604c80950a1d4cfe01b8073223e1f728aec68305760b348ae82d8a67b1a2c351533b8d161b0c351533983fa08e299bd137266b426409e533395c62b541d38ac6a6631aa4997c203040a19d2996c08f05161c02995c10709954ca603281ef0d9148ee1ca923aa64f040c1bb82a8a64b123c1c9859f07d94c8e048848d0f894c8614c81ad21b14c7e07580ed1e654c760a98142a63703e413780b0a63306d418d8182a62f1a1435d5315820606c406e531382064c460d980dca61f1264264530d84da4c2e0fb8254a61303f48e9530790121fd2982c5db0b0640168028698a607117c22e8e12a603196c97fc6dd0ff9499693283e4a5fb386c0a98e009d67052c0ac8eb2a5f701b427552f9820a03dc70c52f7890a102493bd27707d54bd602c8134a5e717e422352f1a23e027a8f5c04723d54bbe30e86128e0f106426e870700e54bb618c8350a5d704340898e028e0f1c1c09452e98efe0d7a84fc063213d45668ac911aa5cf07cc88d4175821a062c0d191870e3e05d2972c05d00654b8e2b786910ce94b86153832d0c4a02a4142474985160a943a4911aa5bf0a2c0f8825f048d4b76249859907cd4b6e0688239003a020a3edc49f0fb543060ce90c102854b660da831b069d4b5e18d8254a5ab03e405852d3a0ae1e02968c349057a0c7a967ca950bb62a3a966c55d0afd4b2e36186b4827304540c141338272006c09952c98c561aea963c3c109c94b1636087d2a5871f342ff52c181f6132a3edc39b07f10f7e2be87cb0fb50f561ea801f07bd4afe07d80b0a57b015c235839707ad4aee331857c86130cd418452b98116023c13452b7879a139295ac69309e14ace1e384e4a5631b142a852af85660cec16c52ad88a6143a955c3cd0b254aa62299256a54f1dc482b9108a54b1a4c17445ff8c5617fa951c5670c214a862298508a53f0e84270529d8d2613b294dc56b00654a663fb869aa35b19e48d65297874215f294ac56b0ad200ca949c32b0d694a46886835e84d30a8c134528f878e1382946c2510c254a2e128831e86170ad418546018122023c30052898ff21f6a943c7f90d3518062af8600861b0aec19f830ca2070c6c881528580ca1e6c86a908d21b2002c116514d81264532941c01b04314a0602b80aea4ff016410f522b820a48aa93ec6f10f2949ee1c9840f24f30f9c93bd17d00e946060d981052301201e03188072076051293ac18f013d0d0e147835b068549ce33c821ea4e300f4075841b00e949be2b68610a4db0a3c1ad926b8e020e1c1a1526981ca118402180a2a4cf00f420183e724cb45f40395263809602ba930c49d0c91497e2988508a42b027c90a81cca4bb40a435381e6a4b703fc80dc051203549660d482d50279495e2938508a4ab0454929c1af03054946073804308ca028a907c61b241d423e046806505320694847524f820e0ab2926c03b00e9469e2ba91a6a49716d42dd8674a49315dc33a5247820607821cec39d0ce9491684b822ca4870b5488e87150455) (ReplayFast.packedGroup 6 0x11ac283940f1f263f5c35a87e30a7e121c8b082d30a9a3f14a0c881c895f20f406b8021033a060c0aa80e900da210c257854c9087023c0488f7b063645847e3483d80da0084146829905263e4498c8f748a9b06740aa80e90072017c8594475830a0554074806d019a01ac02f801719ee38a47708eed1d323bcc057819d08d611d477a83790122120c77490e3051a421a1a3c3110d5a15641888843068e172c432806d1dee061441e434780da15341a38e5910cb12cc44748438622029c2e58155023a01b40348faf02ca4f5a1a3c5cb031e1acc06b806d00422194259818306560c5442183471ef9153606b80cd0042005c9ff80ac868f09841318d8a8623035c0368347033a066c0cf8eb91d323b042a6836306220d4a2a6c0a70b960554034811d0a9a48321a3c3fb01b203341a384cc9b171ac40368dc71b7e3cc21a3cd9f068e362a6f1c10d230d36a60aa8069023a36a26c5c0a70b96055408e80691b1615362a68da982ce207a6c5c0a70b96055407480390e5a1b9c39586f107f603640668d8b1b5245e40504dc7802e478a6dfc0cd06e20aa26d4c6b10d6601b40358e4b1c7a438ca168e469b17055406b80cd00da01ac010818f1c5238f40c190e306520cac6c54d9f8a6a029c2e5815501d2035c066806d004207340e8818f06b20d1c71481830a9a0cac1888e5306b6362e1548e468a9b01b42e580a7068e063c1fd854d1fde395420c8e5a8a9b01b4662901525f50d1e0668017015e11a492b40a780da01a42e58ddb014e37c2125c18f049509d604781f30d99092e07180a0814f01a40368d9f07f60534a1e84d309e613746f380a700d201b46cf814d023a059c41a81eb8a4e13aa053d3f300d201b465780a70d6a0dec0f581758a9a4bea053c06900da367c086806b1b7e036406b802106e650dc87687110e2e43741c3908d014e36a40c1943506020c546f18dc705320b541a381f3049608cc31d85f70b2e193c6fa40a780d201b46cf810d21da1c443788025002e0f5c22d806b1b7e033404680a71b164af423880ad1bda37bc13a827b09063734a1780f32141029e01f81750316029c180825d065d50f608e943b80da138c27585272792245648a84fd123150e601f818b025150d606b8021286950de034806d1b3e035c01081a90346378c6d494358622060aa19c03f01c638c2a18c06d00d61a3c2e4542f851a0a4c6e2542d86e248f2a15c2d50fc513c634784f0a853099405154278a421edc38c437990920dc61bc8370a84b162410e542383de08aaa10c3671091168631885a0a83f18c419d93169bb310341ff8dd88b97172ca0ec51f25f5506e34c9073a0e60b32a0cc0d70d8a0d52a0bc0eb051a50563e2909f0dc6000c03854138d8a1ad41b98554a80301b4a009411a82210342048fbaa8233ec4a06c41f1f5d3fa603680691fe21feca0684051bf53f667f48fd508463f627f4c41908363fa2a07cd61082a355a7f8c40d1fe1503603680690ff637fa7f8c409081e3fc2a05c1f30445502610782d11e2e160aa03d3f71ab5436e14990daa7eb036406684c89fdf036406693f49e3b03ac036806b1e3a38f401d82650fba447c0384f9f9f3e3fbaa02c1a922c1500e9839060a80301b40348ddb1bbe10146ee53ff8656060a9fec4e1026d172e2e5852725f54fee0a8819d03a14fe6872905ea7ef009400b867b0cf20f6a9fac46f09913cb67969108a7e7009400b83db0c420f5a781cf0708123c0a9f8c3fb0be9172e2e5888ea7df1fdc9ead07120bd4f46036806b1ed64f547b44f499e92107c7a34fe59fca107c2108fe89fcb3f8c2118fe4a16b199c3fa48e58f32435481c90d9001243b22e5c5350b9612cc1fd80d9019a01b403488e5099a37ba472c5cb07f6036406684cd11c924ce2b2858e925b19bc27748e589664f2406c806b00d237046fc84fd1d2a24b42cf864d1bf9230e2fa85f30aca164a441c08d2169172e44185cf0b9612cc1fd802311ca103474885130d3a1fdc3ff90710f86151c28b93d1041224cc16884e111854f0e2ae857ca25303a40358ec91ede3d2c0a7819d007644a41ac93c306ba4fb614c9160a7a3036406684cd1d923d2c0a7819d007644a41ac93d1278701ac7b78ec90fc63f3e1698fce9d234f2445149338b1249fa472d3c91d2a3a4427e892d279e233c499867d0d26239482f93c30eb93a4625983fb1d213a5634793ce9d230364066806d1d29220e25983fb01b2033403688831d22108c74ac4cd1fc53a461fd80d9019a01b42668fe49107103420784b307f6036406684cd1fe1172e25983fb01b2033444185cb081e133474a4e8da0e20b422e5c4b307f60364066806d1d19171e2e5866f0b8d220e25983fb01b2033403688831d1b1334748488389660fec20193b51d1a222444193c90be9220e1e6851511054ede2068fb2a41b0fec9da51c1804a005c8e04ed58b124eda718c18f241938a67148ed5031638c2714c18f030a38a274fc70f027939c60368e9f029639c29f5c67f0d714fa62298610a7cf0b5414c90c0a0eb0cd483a53e5872611129f1c1a321414f863af87f6a7bf083c2c1520d8142483409452798026001493c53dd875e4f6e39a86e4a7b31b8c3c983e4a4fb49f405053d7896620d2933c38d24cd4f56036806b00d2101420f8dbe9113144c44453d39e2e0b2a7e7c0d71d92))) (q (q (ReplayFast.packedGroup 6 0xdee36d869c844f06741134175a2361d3499640a785a64b6202fd03b07d9009604580911c7d005e2e58023023a01ac00b840d080610240a5802500be3fa47b78fdb014e20c44248f9b01d60a3476a8f4b1f9e48fa053c0170b96052c411405f804a172c00b814b021a507429383fb004610342019407014e172c08e8fdd1bde05947f794130046103c20485cb007210340358ff31ee6397c7f68f9f01160e4c87186e326523b547a640259d220fec06c80cd099a172c00b8023081e1024201840d023a0fec0368fe91fb613ac28f84e32382223c34e87ff10021f0c3c285470a2e44a200bc02300be0ffc202806902ea37a47f485cb023a0fec1bd837d00d601a46e080d9004a005c27183db0bc619349e68dfc86fb047427188691232049c467437b80be172c08e84f7287505d62e5805f023a05d443281e989c64f2448a84f309ee248a0bac14d023a01b4034816709d6149c41a93c909fa20e202fc5cb0046047403481e902ea059c02f83e31d2a20da02fc1e900d2172c08e817502ce20546d8806b1b86029c011805f05a60b546f2837b00d2172c08e81671bf212cc41a94190ab10dee0ce806b00d2370c08692411ba20a34113c0ef213d017e40a819d00d201ac6e1810d07f6033402f87f30e22089c85f80f101c603bc6fc8d8d1ba205946f5838d008e09d46e4837584de0ab2113c06b00d2370c14682991ba250846f2417583d2029c01185cb00d233dc6fc83fd090a37ac1be822706ea0dec0d481751bc90dee086806900be42fc04580911b1a37dc235884286eb01a4079837a82eb0fec034802319ee37e41fe8deb06ea172c08e81a31b5a50d40ba422781ae0b4c05385cb021a07a40348cf71bf2008c242822700d6370c16a83551bc90dd6053802319ee01a46fc85cb021a07a4242837486fb01ac0348dc3051a0dee80c8dd086eb035c06681e7044f01ac0348dc300be0ddc1b48dd11bca0a3407982d5035242fc40a82ef103507a603480230b960fec06b80cd028e05246d882271bd60ff46fc837510ca07a21bac11d276a1394414422787f6172c08e80a700d205246d88cb506ea0dec1b982270d690dd603485cb028e05246d880d7019a07820bac175044f138c9f9417580d232d40ba86b4814f172c03480a7044e052c0a68dde844f008c0348d9b081a3af2053d40100d2029c01182271bb2377a113c3fb01b20334266822708b6172c03480a707f605946c4803f1b3604344328daf033a467c12542278b9604741fd8025002e37b20b2c0d9019a4692053c0a701d603840118409080605947c58f851b7e390a0b2c0a701c2008c201840d07f6036406681650992393c2388faa82cb01b40118409014e038472680e91e06353406682af055a0df41ba9228814f172c01c80712802029c67b86e30e1e1b942e580390046103408e83fb00d601a402f8165102a20747848ebd1ec237bc3f9819d021a3edc2458393044d20762e586e30e1e008c2048f071d7615360ce84af821a43b2113c2270d990c460d590ec844f089c3e240a78046100c2068faa8047029c036802306220feca0888652769008e18880a70b9604741fd806d004a005c2a6881d00463acc7cb841f08463e547cc8ded00da36fc72380e108b612bc372913b1daa3cc2257c0e100da3ac40358f530072008437880a101463b540c58f311dd2098c41e8f75247e4c6416a8f9080470fec40e83110b96029c01c806d019a009400b8dc70296008c2578dbf27a20a3487186e30dca42b436b8ed51e9207bc11685971bce0f6c2bc91d50425379e42183cd0bdd210e0668017015d12be03680cd002e12bc05740239b8e04340a580eb023a0fec06b806d00d6017c0118fe51bde210c2118f6d1fc20a3487186e30e1e49647e683692456379c7f54843829603ac06b806d00d6017c7b588431fbe0a3487183690dc648ac6f38fe69bdf009400b8d9f88ce37b2011cdc7029603ac01c83fb00da367c9e890e30dc61b9438786f10dae3b547a480231cb2107c72d402383de009400b802304ca116c109857907b1367e08e8025002e367c6f6c4e307ad367e233845b029603ac01c80710dc61b9438786f11daa3c741468023204237b2011c06d00460284051818b285209741308d9f1db24b5c7914ded80da017c72e8e571bcf06ac9914dc781d600e403683fb002e008c762841f02b2108c76180711d8e1b943788dbf1c464fd422d80a304ba0994a128ea89b7f033400b8471015d36a6132809e9b3f01b47548f41021a496240ec311014e01b467b881c9b170a8c1b04cf7a41a21962a592fa90530774414484381d601b40358ec51ed63f2c1469404903b207420f84191fa520767ea84151fc515361bb8848895f3f942388fd888eb106c6ab43118b96029c188811d1ce201a41a3c16710450c4618880a71b52172a188c311014e172c0aa80e901ae0334036806b0042005c0c78185068e3da47618e591dee0674056818304ba0c0423a909d04de3d1c7be913b03de0a4c8ac44758042035c0c1830100da3b0c0358f691f2a20f487191610dc63f243a3931925ce3df21a3c0a700da107c762831127a2172c053841508ea107c0c7806d1cb60d1c18880a70b96033400b80af015a1894257940107f615349fb83788a9b01b4a078378895f12bc41e80cd002e02bc0568625033a10540aa80e900da) (ReplayFast.packedGroup 6 0x4dda173d2d106920b9a9c1c20f0bb64cb633f932c94a7294c28b851514814de633f868317b94d361e684e0a65b4184994d0070fee198c3af4c618cc24f4a529cc610a3a294a991c20f14e91d8609081c10ec14c8634885710ce94c5e1078a7ca60f0f3c23f4e8d823a3a3297bc673063d4b9e15e8ec8a59713841d09004a57b138427192a3872e4a6e02d83d8a533047482f52899836289e28b8a26a50f1a3c6c44c638a2e27b2521cc631486145452a4c638a3a145c631527981de0f8a93ac33b20a6150429b835f277a4192829c33b1ff2414c3fa85391ff6419262fcc5f0a2a145c51f52638a2a145c50d52598a3a26fa62fcc5f0a3a2942632d25918ca147452b52598a2a145c5224b7da4b22df428e89e6a4b3145428b89e2a4ab2dfc28e89e8a457017402c84e48db71b6c34c5005a00a4dc2845c563211648aa537c20f14dd490e02e83daa45718ec34286b8a4530acc3f8929892eb048c4ba52158cd219ac2e1520d8566210c165520784824b423bdc77b0fe944062ae8681220147c62ca858f07a24a6a837c33120dd44ce349934c8c7f18fc31e810d044d24568998ff885cf245417351e38d1e0fcc274516d8d0245b205ac0550169476e0ee8554a3ab083c62bc2b30595158e2b1863b0bf528f619482bd06920c8251dca3d18ae28ec28a8a4698af145c28e8c56947b1464289851b1479470602a80ae9817302c28e8a1c859f3c5c16751ab853e0a028d2c4970aa11d8619d8760a33f12b42a851778302142a8b6c5d30d3145661cd849f08b144ce15993e0a25302ac14250e38aca433e3478674a183125c2664e8d9d1a1a6a85ad0b5187214044d150b589fa13fc4c950a981b60d52850c7710cfe4a1a83ec32d1fa5417692a85549207005c481505386763eaa826c8c30b2940be0da8352a02b04040414ff3897e03727f8c12505993fbe33b86c10d693fb6343833b0d753f263628fc88b9b1a3c2e641658ac61a040b24feb866a418482e92089fd345dc8844fe78baa3f74673cce7101d23461e188d09fcb18c42ea907e9fc7041426647618ec2417a7f0c5db0cb53f7e3ec87e70cb13f7634293c098fb18c463e4fdb824e04944a34e8d9d1a1fda3fdc033058a19d23eac7fb0fa93f6619894029faf177ca014fd5803e087a7e9c67725953f3e3148c809f974c1c34d4fc9897a15427e3cffb1f2d3f163b282cc9f6f4fbc7fc4faf8bfe18ac3e688110d753eae9488ff89f3f0f447cdc2170b25339e3fc906099b7339c66d86b719d53e5e31893169f2b06bc06e4f9384120b427c8c063218122fe00b88be9efb176c51b4f7b89e613d451b4f7587524c127b9c68f0be51c9639282d09edf4a242ff4f6b8d161b1a7b4c1fd04b53d4e067825b005a060a7a6c115026d3d2e0d781e69e93125485b4f478c6239127a0c67f0d062d52791c4f309ea2dda78ec0ed23b53c1e07192149e0706848f84ef781da433a727c0471c9d07a62e981e8903703bc40d45a18d0a168271ac0ed27611e8e1c787a2909b38d44264ef581164e42779c06526413bb607491aa9dd303b497b48078356201a770c29924851b5607686d49c7f040c71f4dad812636b241cc61f10713b6608794389dab0104a14427580ca09d2766c1a702f53b2633d93749d8b039c9034ec3807e49d2122c29504893b06245902e8a4b06b42924805806e2012491c483124520a607c8828849700fc1254ebb81fe0ab275cc5d125993ace19d90649d5306e41aa4e9981f602ba13ec0fb04f91fce03187f28fdf03fc3f747dd81c21f7274ac61b25453a46360933c9ce3012c9c14e5f8c16414a72ec459072e139272dc59f0d953966046808f0615395e25280dc9cab1fe434c4e538bc61a82173c2bd05cd2306460851d1095393e26e812a9c9700b400d821e9c8f45b4000800d24c938fe1bb81e69c7b00341f24e29a4f208ba711c5670c36163a6fec0c707d537e60a793ec9bef197497f869c9beb03ac3654df1a13201ca6f7c38d07d102ce07d80b29bd7097c3ab4de98946183432446cba4f21b2a6f3c1f32711379602c81369b8317746e04c8d8bba175c2f08c8c9897312c627862918a5312e318862b1895371e34885650b852b362ea8acc8ff7371c3fd4dd981fe0aba6e8c32504da41323eacdc71bf61f546ff4dc996e630bc0938a309b8f3fc47f24dc3959637062f08afa9b7f0eac1d48ac4988f17442ee85db1899310e62385d51885233e01b88ce9b5b01a407a902c9b531c540a14da1809610dc9c14d9d83de0a641154d9b81ea498a10ec1f7043936360db81389b1319d41cc8d818ae200ca67bc67f20fa1ae2491c38f08ba111248cc5ad273924560fe8256919f0384978807090d30124209857b075d219630e857308a21842421c9af1382083c4d8483d8d1e170a41cc251050120de83b8238906b44cc0bd48318dae1cf2414c26f1047015c056481f811a044c0d190a8903b43541f245cb80a210d404041e183c6410c0f041e98d0215749bc869882cb42d434c40238b3e4e9200bc3fb0b96008c00b8165081a102476493b5002e008c2e58165081a01a42048ec9023a5074766854b02ce3a840aa882282cb01a408e83fb1b4610141ff8da11b3a05946c081e925f601a46d1811d0a96059c6cb8157031e207a40dc18f1b5120560c881288dc31b8435c43e383de4eb21bec11d09c5)) (q (ReplayFast.packedGroup 6 0xb6a8d2c529234a1422630d3290cbe3182994d3290d31088602e8220967308d410c49698ce213b24b3cb3912d213d44b34b3989fe13ec59c54d78c62175472243a789620e9c3e5c6590f9615f2a5dcfff274a0cc4a5d526b835a121c9354755890e06b43aa54d58f822042a69c4570a1152f62af87bf0f9a52f42bf4ec58c563b141c2829f2749534687483069fbf3f7c2fd4da380ba368a960c4692581533e36086a09beb0a346fa505b8d0e416c83254cda302126427450c5835e025408290c4a14f06c4853514b80c2452aa65c097012609fc43a46a78d4e1332a64c5b32475526601c810f030a03a40bb949900e5531e0d584aea98b12449d454c3890a4ea2a60c711212604aa9eac48b07260f9291ac10f033605da383c41908c248d2102c25904aa0814308436f80721c1a1b2c36f06ca1ad29dac1ab028941ce1c683ff09ba0eb2325c60d0c95243e2b38612919b23343bf490b81d601d2484c6e900e5240e2b6928c92034a9c18348ffa7aa20323ffc2b527691f0e19991068a8f20043c287ff0f8607242a380f306c123f624981ef21a1237e3068458919b1dbc88348c9824e417a45fc5f70c91223e0b890fe9113222445f868b111e240c3b58515121d22fe444868f111e005c45f89010ed6145448548bf8d1e222445f84e1002e232444788cd0a2a23f2466c3a1002e0f340f488fe9193223c349876b09c6047427083a1078e23241598515121241cc8b648c983d2237a45fc8cd09c20e8445f83c703d22322444c889111d4bfe97f8698a97f41c415a86650ccd0b5e15d833305ad52f6a1f820904820a02945c32b251552ee14f8380a9734a3412892f6a51b187c94653e78b7e08e240dc03f103538d62428e348a9b05242a64f9f8c4a3e7a955c621255536b60dc8dac90730cac41c4ed581ca3b529b5c61d26d53b0e0718ec29eef188c7bb46a38d1a1b043515187829a461a1a2c29d068949b603293e6a17f018c85f51e1833e49b2729c29323c1239603188e49c6300fc71846898d12394a868c59f21a2008aa5bc415007a01caa5ac7410dd201c4002822ca4cb053c71a8409207204fc008800324c952ce04693e2a9630a9c06e54af809a0202a56c127221152ae08290f4a5234a4434c52d3a5a65232a54c0510109529e049809908f9529627794a3a91e13b2a50c6710235527e07a80b0a93b15a41df858ca9371a4c27742e98ce619bc17454998e3a1b92a4bc5bd0ce952560dc83529eef15ac10a858e9e53149c2854e49856a5202720c095012e0c926d1c0991b450c860dc83209c7338e47bb8e4904c63cd271cce3904be09947204e399c720984794549386760cd45895481866a0c1a941d41726e93b161988ffe9d43159c2c794811ce701742c64e6980863b126d8c02d2505368e1cb80329b2b368c7398d95029e39a26d1c14b1b460554750414b8292052c6d854918bf2091aa47c4a507f14abe34392aea91b0cd41af548b889e11daa44c303129d521ea10850ea68b19fc9a29068a90b00ec7744bab8d22505c33a4ba397462eaa89fc03900e52b0e086819d213d2ace5538ab306662b0a554caa9227e2a6aa41c1b909d552062b386172256163aa0bc2bf282d46ee02b91baa82f0b0401944c78936131a554c33b067e2aa2370c67f0dc12f8e032941697572f8c19f8baaa8ff4604275547d8d260b0433a547b8a3e339aa3cc69305d5391e0338e46a8ef2f7c19f8ba697470cec19a8ba2a8eb045c33a547383620d4aa38c2b505662e82431c86320c14fae19a8f9699cf339c9f5546f8a5e154aa36c61f208551ae7fd92c8a8d319fc26c54658bb65192a33c62b28cb0cec7ff5463901a1f249b844d989b240124b2d46309ee13ec4b25463966214044b354618d1e1712467c265119d517e0678354a8bb17745bb545b8abe17ea996c20f2659516634885c4a8af0cec1ae54558c564c049b6519f841e29ca260c51f233d12e626084b901b9514e1dd84e098c331842bf54518d1e19d46c0c56f1b01513e1dd84e4a89b176c67393b09f9719fc7e54755851e03cc3aa544b85463fdc2a18360a89318ac2fe54478ea21dfaa02c5db280951160798748a88719cc41e52298f0e1bba0bac28b02e939be34192288fcb39bc3f24ff185663fc2a20c20f14fd50fe2af85fc8d470bcc351543d98ae3c5c4195063a0c64b4e96982cc9fe712dc7f9428380da0a0aa1dc2a3157150e631593a4a86f110c1d08476a0530bd4814543587721632a17c62b1fd950b616f831ea8530d5419054258546196a35cc62b0d0e1ae2a10c4a108b150763fe87c10b454d7e347935ea8330fcc22054138aca1642a08c3f31079503e3158658a80f007401883d6a26719e4899540585461b6aa00c6870d754ffe3158ffe9e470acc34182d689e73c8c5bb8b9309e62e2a791d3ff1e4613f45b753ff96e213dc5c253438126026406580d526854fde9e9831ea7eb19fc341868117b54fce7b98674950f178454353ef8bc22dc29f0c3210646025c9e953d7812a025c19153d385860b1401953d185460d7272fc31f1cbe19d29e6c129212a07329e0c39708b14ed633f9358a76318ac9f54cf78c5614042f08cf6a75b19e4161856b0ce941b63b584cc8ccb199483653a5a60241827c9c11d1f254e4631885d50cb1234631088d0a0db41b42724d8980660b0c6c453898d86) (q (ReplayFast.packedGroup 6 0x9946e251f18c4247c2acac6210b19564e096816a9f8b4dc480287cf0cc23f125f7cbef141a144c5054bef8a2e146c5f75591805e563e28794ef0a11288e5148f9714454c1e054832b0c4a0a1c144824d020e4c1c019558d981a145c50e558b865609bc1929589836a0372a2ac62b0bb619fc34b9455297a1ff2526ca4d0a262952ac3c5170a2629221efc44307bd560619593e1049a4fda9f0c03303024f82ab6c5150a3a2832823c251058a0604823556b812e02649074f9b8c460f4c7cd554784a20cac41c83a7850e03e405742b98bba0e9a08fc2b9023e0b32466c335119a5232410ccb9104235c2aa0d11f0fb938fe20484151c7d4fc628f92a09c7f55ac6b2482188123592279c8212a820474334958109e605ac6168d4e89e7551c27993f126fa38fa3afc7c90ebe198c2c053f1a7e2560433c86690cee55b4277558586d23aa2ac1c0ed01d634fa9f8c4f31042058c9f881472a8219dc65c8cf51a8600e408680eb2b05560627988212a8255ec0b18cef197200e4aa0882109e619dcaa3957b27e2051c67a810d2b0235c4076958380e61b8c387955902823554169836905f1560633484ed09de12947f153f1aa8e13cc41095410cd20fec27784ed094a55ec0b193f11972107c7f18d70aaff04340a0557d83de08baabdc6790cee17d46a753f18cf219dc9f85547904213cc0ea81db2a8e19a427684ef094a136c33d888d01b9439634190e518ad55e62359280aaef45f41f55323a6462bb2aa5c663059513ce410811d09e6059a9e6c6790cee17b27bdc42b0be926a61c282f889e7550433486a91352137467d8d5d201e15642798e31885213ba67dc66919de30b621784ee89e719dc33d84f3024e3dec52a84f7185926a6aa086790cd219dc4d48d0109de10bc2fa49a9935255e42a28821028e550433484ef09da33ec7388cef199a35c467a80e30202131c086845b1c6133ee217842d1ae133be33c86770be933b633c804f043e07dc10d86b10d5e39c480e8284993f1e4c3d849a9aa821aa429a85591352327c68090cb19f5327e0808821028e327c8c88e71010632fc01a80e3031e4f3467749a98d52156429a88212a8219e433b80451352327c73885f5028e3334071818f279a33d264fc821028e55041fd84370a061ec4387854d19e926a633c86771a0210dc2fa4821aaee05340ab8ced2aee552c27d954709fe208464f80fd010e55e49be89a8aaf319ec570556d87e617b264fd57702b2053464f554baada552aabbc67b09b6255aabad17d27a955ce23480fb092e1322ab8c25125a155be334853309d913461c8801589a200524d4c6a913520372ab6c67709f6049409189ecaad7357402e954eaad30a6c1468d44aacf07bca7f55658de2092a616cc2d024e28baab1c7930f11558623583dcaa8b10fc22095452abf11c4940555d884a10ac6ae527d81ce4f5422f927caab71bc40505559835212baaabc0ed296d555635481d52aa714bc2aa52918d064a42a66d37d2a8e19a4a6680dcaaa301448dc554f8cf219ec8dc554d8bb630ba9bec669036613b24d4c52d26f9247633c891d09f6176c2ea89a8aa9719dc33d8b8b133e04845265549949a04944f648218cf6208248ec6790cf617542ed8c7690db19dc33d886d1239551e33493ceaa83551caa086790cee552409392ceaa9319e42ed89c0aa8f19dcaa08a95024e271aaa2c0fb01ea1102aa1c6790cee2bdaaa0c6790cee19ec57185db15d141ce0239072aa7f1a441765461a8c217341f985f4aa7b187ca9dc56d0c25397e18e8e5ea3570ccc7fa835d048246aaa5ec29f297954e6a3a8032aa6f143c6c68508aa6b083c6305533849a411a8fdc01d23f554c6311858eaa5f12a4989552d895212849374321836e0c82595cb2d1f2e2caaa95c06101d60a2c8c650c986b60a3c864513da27a44eaa94c5db14b14f36086819d2799527e025949eaa4f19fc802552589c6548e02d84e0aa370cfc15d83049c5f187c1288323063e19cc283861695ff546c57f8e2eaa43147476a551f8c42165295fc46900a64afaa8ec1150a1552ae04b94aaaa37063c7175519853208c272dc4931cb54f7601e838f08c24f74a8a551784c61184538551581c201d2a89c19f01e21c0a3becff506661df29ded3bd26cd54462a881050aa9543e00f8082aa1b384c7048e15092607bc1c683ff21a138be71781851c4d542e1ff84dd14592bfe0c58ed295ef2bdc57d85d115fd4c5e57d931715294bfe97f865c95ef176c2ea8af6a78b00ec0394ebda78a056c0a78ebc9b6336c40985509847a08e41709076aa0f00ac1ec5505806e027aa81c6c5037a149c2aa5501a8ea04c293fd03324fd53fe146822ca9fb4cbc12a54fb83fa16bc11c54f984c20a2c152513da27a0a92a7bc39309160f9aa7ac03700e553ce06780db09914f0624b93c0a9e3060ca75c01b29d50c1e15d8306a9df06dc0c14e25811e023471242218b0e0882a76c1f104be1d22a75c02f07b145d60ce9174a9d30674a739175a2ea04f2a73c1491c1d53960f7822ca9c71e4437b54e1809e087c10c86230b1948060789200a9bf07f411b54dd820e536e2168082934f4a141f38223801a004c111498b934e30744c581c31451269ea6d8a570382269aa6dc1c7038a251aa6cd15b0c994876202921ca6530e5ca10490f8c36243a16dc06300ca) (ReplayFast.packedGroup 6 0x383c80c8e0cabf303f4afc51398352018c16a800b21b242f439f800f0465002e004800b22711b5e2d78e1f01a2033c06586d71afe0404b0b9627ac02386236bc1f1041216fc70a85af1c3e165c06f80d10076103c03a927b0dc61b9470b87472c4e1b5c706825f25be084c2fb95990cae0e5c70c846708b1589e0838e192c4e12142448e150b7e3882b13c1071c3200ec2cb96271dd23852b13c1031c0a023c2df8e21052e41147005097a12e01d2b12c0ff1afe040c70281071c32037cb128e092c52589c11c562ba13244d2b14c0df01fe35fc0838e1902063814b128e092c563854b148238ac57040c70280ff1afe041c70c80df24c958a606f80ff1afe041c70c81031c0a00c40a7819d00c203441fc83fb1c364f142a286e30dd21b9c387872f2c22050c9fd8e1105a60d64a2f5627997a12142438e151d3a3872b12c08f029e0674149923f208a4fb416984871c1e384470e962386ce3aa2b10c14f1c0146f6145825f227a46f488d561f83563802ac4ccbd005a0464ac4867526ea1a3c11d5589805a16dcaf2823aa9271e4caf29001047e38542cb85af07d6103c70f4f5380da3d4a892ce0f224a381a7a9cf53264b141c70b4f53a64a12940dc916f197a386c06f8063090602448c6872f0636025c0a8854503a20d6498c8f5325b2006c017856d17554c96a47802f2631434608090d1264a385424c95892c3e165c2cd900d2926387aac4c0690e8240e40a190ed05aa4bac70880952b11587e9d391911c0d5876008801321da1c541165325a1a20a6c2cf84932c364c9488383ed1c2e384c1c584671bdb01446f6561b8f321e6c81c908d21da5866007822ca1a30fec21684331c2a384c1c68493220e43443cc800f23894b6e21785b325b60fe2b0bc06901fe0372b0ac19f051e1f12b09ce030602060ab08c08f052a43628b9c28d052638348b98e0aa5cb08ac84b807887330e64972560f8cae387a6c2d5f101e2019c24180912c1e3834a7d8d85248a436284dd09b03a1583e92d930301e2120c70d921d1b0a1eaaa7dc28b051a0a447058e0929f63882b06c3e70b3a387ab05c6551c1957ce12f8e0aab8f03f497c8d7f2be251be01d95fea31307f40fa827f1c321214033825d2bfa38140789189065a51bca6ec3671c1d51be0fe8e0b011e07fc0f6802d1c220c7caf7829503061becae38e02a31307f40fa8dd904fd40a600e81fd03ea09fc07f807f1c164624a6e8e1b1c32383c0b18e051c021514031819d1bb238140788e1f028e0d6481481d10e520d9c70280f1011e384414a8af70b7e1f1475dc4891c411cce01481f51c0e57cc0fe801d010610bc70f820108521644acc91691c2601242168e0b03da3aec12e82130e661d1ca3781b1035e38441228e02a8df386470d8e050a8a51bc5764ebb83ea07f400e8e072be6020c2178e1f040210a42c895991d7658167058e071c1a09fc12f8a76abe707f410480fd020203fc706827f03fa382c12f8e1b1c3238142a28cbd1d3a154c53a4211abe6382414680fd00ce406c70d8e13071a383c0b1918b204a021c7038035086e07bc70c848501e6530c40f87950f36380c86e86d7211a08ac16982d51c2208441b492d91c1557ceb028e210b5e08e400e95f2ac0b581470695f701fa021c21b96098caa3862b03c437010d5816888960386ee383ab00c6571c1957fe0768074abfb383c07e9016abf7194471055f58b9e03f41f084ad2bea10e4afcc0872bef058c70755f580a257ce8128e0eabe3101470d55ef83523802af6c49307d557ae9d98082abd3420470355e7a9be579616f8e0eabc710a4ad2540b811e502aaf0ce0b25b2380aaefd0cb0ca6387aaeec0f30536396e2048e5aa783119c9e05245833a380237cc59b248a1be2aedce050212067c9118e10a48b00040059244a2c3380497e9160abb30d6c70855d7881a386aaeac6551c41524e00f9022a20f167c1c6849307d908460f8825f0422446c95391068b4b16ac2d24f09884e2462735c4fb09fe31c257fcaff1cd52c9e5938b1516420cfc5964b27a9262c7c1998b269d3b139c83b4daf9e1236bc0a98e9caba73fe45eb55d197520cfc5f04e6382a605640ad8e62a1d703a487555cf92a22682749d5cf1d26118470c55cf88ca117470b55cd871a4b72ae5ccad2ac232c28c9c6792325572608690beab8f437412255c5833a050a99fc0e1267d570e0298136aac3015c33c867b2ac157060a382feab7f016c09b5561872e558237cc29b0df1336633b82ff19b156f64a58957024e24d2addc4f31aed56e699c87eb050d56de24a9044ab6b11a48ac55b38cee0be46a74fdb80ae553a4bad09f11ca00441f249519fb625d44f741c383862542ad8c20910712e8619a833b174156be28985171379070ead781c7038626daad7cabb038226fa4a8c95912a2071449a55ada6820372ad5c119030552be08094aeab5315ec61755a7979a2fd41998c1294df2a145378abc96632cc428d89d0ab4b014404155a3884a1632acfc6212b3d5686450956b112d567e1e694a6a77b4ef4759559d8126025c35586ad050d39061948e40a43f187c90f52d3856a4b4aacdc6790c46410a6c2d0d527a9360e6c2959b1b06097c6c3559b84c2098c6db55999c0e15ec7095597830e07326e2c097012a36d2191c097012a0cac1914db586520c8a6c2cd851b6a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5470850298e1e42bc8148e109bf337e470250af836206d47028e0125d604fa814c0bb018e017c704819922c13e4607780eb0e6738141088d7e868b06640da92271c0109fe038807701da106c2078e191c26404470a41d5835e38048578e02837706c40da8e05261a380202fce010376388402f8d7f068a4bf481481d480bf38041088e0504fe406c02f427f8e66385437e827e8e67387c99b81bb1c42036c39993aa84ff017c99b82d3042238140dd8e211c0209fc8cc8e0d01de3e4480bd5e51c2109fe067801d04fd017e99b82d30376388470080cf202e385402f85970472007401892370105405e06d873307d316cc11c43459c0206646bf92fd03aa03a470d931d20721ba403c80710846103401d8e1f1c2a4e6c70341bb9c0206ec11b83e905a61bf46bf814f1c0a383c0d781b30362380c9758e1d1c220d149da46fd9c020e76108901b1c0906ee067801d037609fe1ce807e837709fc6bf8e01037a053c0b381ba84ff07d40fe8e0b03fe033c70281af0362380c1938e111c1e0c0c80b8e0b1c0e383413f825f14d90d16388871921ba1e741a281ed03ea07f47038e0b048a097412f93271c190d1611c93e70b2e16bc70a8e1f0922103c1f541d59c0a06c470881b31c3a06bc70181d5046e0fa41698e21215e125414e87170dfa0e1c075834483ab38140d88e11035e380c0ff81fd1c160c9c181894f03aa2abc28b89b4a44f4bac876439d828e4cdc10880db197a05a416e82e1244e1ccc1ce83e925b6388470f93aba3324092913c21102d2051c700933705a63814ae287110e2e1c741c384eb1c2a4cdc17082dd05be0b4c1088e05036e4bac91381fd26724eac1f485970ada388402f85c2a44f06dc7018e111c160c9c18191b3244e07142978aaea66f0844702823729be07fc7059337037206dc7088e03064e0c0c0c489b4a66f08dc06d873309d5406e0a88e1a80bf124c067901b1c260b4c1088e05266e386421b805ea66f124c1c680f107fa3e441f38e110f3206d40dc903925d64ed470e52378422381480d92db086e386c7098e151c32571481d94c2a4330ab470643e9847216bc70f93e71c2a08dc16985970332386c2058e0102861c6481c879d0dd20fa46f783eb000e384c24280771c32403c6bf51659bde384a0ddcd7f033207d4703803b037638440d881b51c0a380497580e922c906ee0fe8e0b03fe0cc40dd8e05035e380c1939488837707f470583311afe07d4703803b01d201c4375875b1bd6383490c8e1f03763802822c7190f3a0faa1a2c3451c1940a631382d3019e08dca6f823d03ea382c703808f052e411491b90291afd411616994df1c160a5c047823703ea381c100801d047a189c0cc80db019e4114041873307f63854249897501e2386421b883ca08b35fc0dd90451c3e124c2d98e14a433036c06785af055a0abc3249339065a48627c8c199053a124c723c8e51f22023c2dec00d1c160fb42cb9338837706ec7108cbd1c8e0b4c11e82370b7a41da723cd7f01d206647238e07007658ac0384e47837638846bf80e91c224cdc70a840f1c8e01e470e86e3036e1c3c986d1211c0543366bf8e1106b60a3c07490811c0e00ec89e825d04be382c0fe9001047e095c70a85970c1a49ec70b41bba04a35fc07481bb1c0606dc9868e1d092a433416990811c0e4114b14d4df011e382a866ce111c3a03a40cc90cd070e0d1299bc5bf0fd5391e0748199019e103c2488e47051e0a547068e0b228709b415641bba61a06646bf808d037638542cc8493228506ee0de8171037632f474e8113261a35fc37e8489091e386470b96290736066406b93411afe32f484082d3266e384c02e9011282e16e49ba46fd822602340cc86fca61b036c06780d71afe02e414b829d0522382c7088e0d03fa4dbc0da8e051c02380c0a7930d2c53381c01d91672c4b0b4c11b530da1020d3498655fb80da56b2adbc0ed229548de0d881b91c0a56dc70e502983fa07d42b8801d042201fc04195fb1c2a16cc2148e1f0b2256640b49029246e5812afdc01d01060fec03f81fd1c16388414b859709260fac7008147042238140ce88e501de03c47068e19247a0d9c0b455f5852e38841458e0d0dae5892af3d3412bea3844afd95e71c1557f60fe919929bd57d6147829d2be957ee14582972beb38347108107093a45a2714c40f0b3a38a28a7c597229d51fea6f8e0aa333084407f823928fe01fc0b480ff233201faa3fce0101fe0144707947f233203fc0438e191c3e10e42df95faa8ff014470985970422381407f8e1f05a6386c20b815128fe021c2168e152b8a40ec6f7547f81fe46629d9c483071e111a4b4c4a70c91017e08082111c0a067480780831c2600741c682390b2e017c0a1421192d238541088e1f268201a4afa947f1c3125a603480fd12d238740d993411cad25a628f8969276557e6216950f20194eceafe8e210422387cafc93b323dd57f68f784a70e664f9aafcc4992bef194470c53b3a68203f48b450258ca638324b4d1ef204a03f406d8733047208dc1f98969010e058c95251ef9c12084470f80fd2bfa38348f78e152bee021c21693098cae38628f7d5f70422387c70d95f51c32403c709838d0816167414693091c0e07bc8f74211abf23854b1482111c01409670782df27664092905d20b028557e621795f8ac53) (ReplayFast.packedGroup 6 0x3a4c70e848703421482749d60f2baa0fec2a281bd037612b4253806d053e10bc2d6923b1afe0424709815b296e1ba4376872f0f5a3a4c04c95db244657640e84e93837612b470b8e93090612d28bac4a7229f017c9a09616a1a703fc8974023820e017c034934121ea388492d8e132196381c8a78e0903de008c3f68e148047434c011514f820e10dc0438dd92bd60bbc707511d81d2056c03950d3a1a6441a3cbc797035a06847088e05215f53748884797881206ec2498067052e023c3e286e3223a1e5c2cf8e090fd642ba3cbc08f052e124c03381bb0f2d447603381bb0e061e748a750d1855a12841788e1722a61e543d090d11d82382a868c4a11c2e454c3ce86ed081206ec13690afa49a381a814ce0b03da3d4e14b949085e3165c7a98e09047a0abc156832d2b72188c2f682f11c1d3d4e2cb859f1e0748447104da99c3e269e3298e2090d3040424d880b80d21ebe02f95ac835f23941f241998332007c0d78e1f20461cce00f87ef1c1a53ec1088e0501de0e6c70b8091072a384c70c84791d26120c70d8545082212d447d87a7248a1f120d7c1990736385c1ca8e13071606bc70c8e930906386420981bb0422381470d8545096a1eac3c688691c0e4074b0041af83320404a874199894a523c0cc8e090b7e16cc7108e1f0ca206bc70c46f980be0a4439941afa682017c080916883331be40cc8e19094a0844702805f268206bc1468733ac2e38320d7d48f0b2e38040ce81af1c2206eca0594b31c163d4c70146f9833238641088e051c020674a47859700d2017c65e80c70912120c7108e171232492c04c81af1c22488c90582d31d520d5c707836b27a61f4c03d82fa835f0b546d4951883331294034805f020256b2069c2111c0a38040ce90d080bf06646bf805f07f6034c70c80cf1c3656942088e128333017c0698e1901af107c70d405f9c36017c70480d31c32035c2438e1d0372384470082d5036638140db92eb037615140a8873322e9035e0698e19037606640d78e0501ae38440da81b91c024bac70e853f2036386c78190ed0e321ed428d850281af034c70c81bb01ae1be47004733819e0d641ad82af1c191be602f8e0901a638640dd8299227106be0698e190376017c704819923de06bc0d88d7f1c02380c9758e11011a0a6416a92fd217d06ee07680f10e65035e2cb80d71c2a034c70c805f1c1206ec6bf82111c0a1be42178e1f1c36166c2a28e211016017c70480650332269c8c687af0a66148470e49a780be382414c8e11036a06e4285425783ee09b412b46f98422381406b8e1500be382406d80cf07f21f6c00f8e17010202440a38e0124da3844114c1b5037214420ddc6f900be382414c82291c22498499b81ba8df3165c06b8e1501b6386c97e89a71c2648ec70f86f90002489a4d3c03d244d202e04780911c1637a470b434587fa486a06bce011c36034c70c848500be382406b8e0523de06bc0d88d7f1c063844076880a81af034c70c8405090a03c42a2815101ae075638c87ad0f6a12d428c850281a707546bf82111c0a386c06987191c02035e0a8805f1c1257141a290ae81a71e7406989a71c3e07546bf805f1c120fec21684331c2a384c2ce8dee81a707546bf80cf0106007c00d9191134e387c80795991c26035c06994f323e22b2c20b8e1a934f07546bf82111c0a017c7048cbd1be2383414680ef134d37c621b80db019e0ab491e84cd200653ca4d3c1d51afe10dc06789a71b3b051c04349a783aa35fc21b805f1c1240a470e8ee11be202340048e03036a380470889a705aa3672814ce01036e380c0dc8e1100be382416a911d1b3b1c546ce4ee189223b8470a4d9d9c22017c70481d51afe432c6ce8e069be3017c70480650332463481c8e0103aa35fc1088e0500be38244d392eb036a49b470849a7833243b20eac9a71c2206c40da8e051c024bac0ea85c5a07204fa0eac1d51c3e269c70881b91c3a498470081b525d606c470280e91be240a470a8ee11c06023402f8e0900ca0664374913b1c0e17148c64ee1892a12347108ee11c2d171602f8e0905260a342e25029934e38440da8e03011a06c470280e90372387470092eb24c2017c704819909220c445f193e32072383414986e91c1644ec13f8e069be30fec2188e13007a37c418849a7934e3802770c39b1231269e97e805f1c120b540cc81430e2e423402f8e0905aa06649f68d9d211203ac70385c59c16383413fc26d249d075602f8e090b8a03a470281af036238047018e1105aa4bf40ea8ee10e2e40e4002908d0dd209fc2cb95188b8b40a402f8e090332171470a859d081e269c14c8e1124c20d1499bd09900f1171697e85c4a4c306c46fcd6211c0917162e28e17012240a470d86f980be38246fc8e1d084601e437186e70e1e3bcc1a28e108b8b017c7049029033217141fd84251c2600f437c8e21244e0a4c705860d07e64982913d2fd00be382403281992166023470181b5244d1be614d86f88b8b0e6c02f8e091bf2173c06d8cbd0fb640fc2cb93371c2600f420d80750dc642b486d8e0b0b8a142c0bf932f04b517162b6860d0b894cde06d80cf264d40a606d80cf017637e470e848d1c2e40a41fd841b1c264c9e23384c8a05302ec814930d8dc648de97e80789bf3017c7048199037206cc7008df91c21489e8b08e10a15f)) (q (ReplayFast.packedGroup 6 0xd0a224cf911c0206ac0028e15073a380c05f802d0446167c71084490dfb023c0488e0b1c2e18340c0825a8893380405f81ab02164bf484f4223a50a088c1f6439d82e2528400284ee869f001470a8e0102160084013805f01be06ec06e8e190936125c70e88071c2d04ee24c8e18800b1bf46bf839d0b2e00141698e01017e00bc65e84491c120b547088e0f069e02dc0d5819d034604ec70e8e051c0612941b4811925b2382c0f9822d215a1b8c7668078869f380400284491c12383c16a8e1105a6017c1a78e0d0b630d9c1aa434f9c02001470782d51c221bf46bf839d0b2e02fc0858f91069e0da4702814f238a52d21a7c39d0b6216d42dd8e01000a0b5470882d3005e006c0108027005a017c65e834e8b63380400282d51c2238843298e1f073a16c42d3800505a600bc00d8021004e00b402f8cbd0ff60d5a224c00505a6112237ec39d07e61bf4017801b0332020c068903f09d90d3e3fd834e873b3804085802f1d760fe41ce8e19085a35fc97e8909018a02ec8769099226d24260178ebb07f20e7470c842d1afe1094709803d25fa0fec700810b121238740d5915e92130e7470c8ebb000a3804010802700be24247069225020e38448b482d51c1124260178ebb07f20e7470c842d1afe380402f8f911212067470292f92bf50e7675d8e010042009c8b98e1d073a06740d48e051c224c547068e938caa3c0a1cec02f1d760e746bf92fd03760fe41fd8e010216477a1cec02f1d76386c1fc8e0102160844217839d1c0a387c0ce865121da388438c91750f6e3a4c7065173837612b40178ebb07f2380405f810b0a3e06ac24389091afe0844217839d1c0a387c70d84ed0aa6427c29e868b113617544924909805e3aec1fc83fb1c0202fc08592fd21da427c81c80011211405618d8e0a9d77380405f810b0902129424f84991c3a385c70c81ab012206ec84f81459c020e7497e8d7e800b380405f810b000a1204252849f0932387470b8e19035602440dd90bc800b006c0a280051c323aec80a8d7e9d773aec7068f91005e05141fc8597017e386c97e93e320721ba4a5a8e090b6647e470f4ebb800a3864013805f0fd90016017814507f2165c70080bf03763aec70e8e1b27ce35fc8f793e325fa107c7068717207245cc84686e91c1201cc0028232a7cf08440cc81511c0947be70d93e320724bf420f86e927cd3aee0dd802f028a0fe42cb8e01017e042c65e81ab090e42f4046800b1c06382408c86ce828b0fec0a290390dd23aec6bf91ef1c1245cc70692fd27cf3e4403c53aba992387a89bc42b084a4bf470f91371c2545ce016805f22e64eaa8f7cebb1afe051481c86e90e2e42341fd80bf29124f9c70680bb27553aee0a28719042210b42148e051c32386c8f78e0d275645d475d53e787f602fc9f38074a913242c9f3c005045505167008145033a38141088d7f27c7380408592fd02810516700810b02894eae70080bf021600bc010802700be32f406e87ed2c2e037c0818e191afe38140a7819d027a42fc81c808d00021ba4701807302320fec21090371c3d45ce93693e71c41429e169823a9d9b0fec81b8e1f0846386a6e8d2411c1d1c8e010802700be037c0dd86d781ba127470c46cf8b72170433a42a7805a08e205fc0bf0d9e405c16082a7197a0a7414a8e211c16182c9ba46cf817e11260168236854f02fc0168237017e0a9c710829d202d0a9e05f810b005a0a9c24e84a70952128c70c8e151c3a385c224823b05a657c470093b520764f52224c0bf005e006c0108027197a11249e980c088930a9c2cb84a31c2e12a470e84a71c2a042c016805f04b6382c14a8e1106ae0c3e16988071c010a9e05f8021004e00b402f80dd054e096c70582951c2208e436b9124854f009c01080bf005e006c0168cbd27a608e4060c5b7292d02fe70482931c160a6470880bf063600bc013802100364f4c08d40bf9c120a34706805f004e02fc14c8e11004203741498e0b053638840168cbd04b6095430582a728fa0d3a05fc0211c1245cc70c828d1c1a0a64708829b1c4202e4085805f0952387405f8357214e0d4c1698e0506b20d9c29f94e91c0102fe14d8e210946385c2538e15072612a470e802122e638641498e0b051a383414c8e11018e030405f810b005e006c013830127a60c6c1878e031d9a1c7c39190d50f4a112449185f71c26374470381ef0d9e00ec6bf925b2be258328b9c29b1c42017c24e91729897018429d848703760322100ccbd1d3a38741008e1b1c4207f47058297011e12240dd8031003a312c1fc94c9085e384c6bf80611c024bf40d59087296d312e71080d1093e0fc430c8c4b010635fa625c41f18954cde2f68af71c3d4c8615f9320a4db1224249848f1c32385470b80990fd949860d486e700c606ecb088e0b0dc61e4c00480110f8a0a641478e091c1a49846bf93390b2e16fc3f08e14a4c307f499c94df0b5e4662913c1a9029e446cb1581bb01ae01ca88dc1a900c606ec0008007000600ec09e8e070e32430c3f5879d0b2e1f8470a85bf1c42122414e90d884eb57bc70842458dca490421584311c2238547098299071a09fc70581f304ea042c13f8e0b24823844371874700be493c12e911b048a584a905c51f09d547c604c84a1095a017cb0b843aa3df1edc3ce8e131d26530c70a4e938a8a) (q (ReplayFast.packedGroup 6 0x3674041801f25b6034a37ed4fb1f22173c00b8e21086e38041088e05020236744348e1d092a067470a9023003a01444728e13220e0e3470483ed0b2e429c72346498946585a305c19d035d180e24283fd23a116a670a8e09051a019c0dd84810caa388425184a91c2e387404883932be216a22d8ce210946385c2548e1d2be20e4c0488067037612040fe8e0b051616a6b0f90aa873b0e742538e21040211263288e1e840308041f4439d873a017c9bd40c1997a03021f5c05f073a45a21a1c30106850e7611e81031c0a041c70c83479c1e0b4c16f8e01244e3842122cf910dce48da118ce0103524582069c0d31c1105ee2b38592802f089c70d8e1f0b5a38542cb8347020235fc1228e0d093a383c00b839d1c120a347028f9102b60fac03c94b51bea1b8c39780c502f642b42248e1d04620d641ad82d31d5238421cec5af0c990d1e70d8e1f1c1e0914706839d1afe005c702815b068e12743d744498a8207421ced023086e007c48c886909d50de62d7937a802f386c0828f91093a005c2248e0b0dc61d1c1ce83791c1111261088d7f093a48dc1f5c419081a384c70a85ad24750e7602f90ad21b642242cb8e0105aa38441b486490bee394a00bc2111afe017ca55806d002e385497e807922fa4f5470b8de90c1a165c9e0916486f3017c03585af22de1fac3248e0b1c0e17dc96f434f872a3c22122ce1f093a32f40838227048a0a9e2648e0f020e48f41b88625055909162d78e09004635fc2cb83fb0862386c709803d1c1e40649208e051c22447414c86e3048a42b4a728e06844f127432640b9a5fa38049a08f911c1a06ec70c805f0fda385420780bb016e02e41138e1d230601ac704859d2c3a586c1f34227a5fa38049a08f911c1a06ec70c805f0fda385420780bb054e089c1f5806b0b3a3822153c40f0f321e7481c86ed0622000c03b425bac063812113c05f01be06ec70c93411f22383487a8e210fda037470a8497044e0e4c70b423b8f264f52113c40f25b9088e2158e1f2682017c3f6902482f7124470a842b1dc102fe0058e1d1c0a35fc0a78e1b02ce14f44ac4021820e43d2005ce051afe053c00580211c1a242405d80c700d6382470780cd197a0b5491f8e07055a09e41bc400ba682017c8c1800a8043017c035806d1c1238543f1942b09160b4c7088e170a0e0d5c9758e0306020082005ce051afe38340058e09017e384411382d31c0a0d6c6bf80c5197a088c34992eb1c0644d483b87110e2e1c741c3817b23660c04705825b0c164dd416e8e0e844f38441ad8d7f029e02ec06390cd2102387c70385af227a08fcaf94223997a088a05fce051afe002c7048cbd017e088e2838e17091638542df80c19d3a08e205fc05f25d6380c01083012bca0d5a005c05f0fc650ac70782d31c223aa41ab836b0602002c9758e030043031441a813e8017120402f80dd197a0c642838e1709163854273924b0cea4ddc3019394800b001470a839d1c06002c248848b264a3872005c39d1c06380405f810b0042009c02f800b1c3a088c71086fd095203740608e1925f246540808e051c1a35fc0a782268183030411d8e048183001470a80c11c1257c40138021044638840058e1d2a5e38341088d7f1bea165c908423b8446388437e800b1c3a0d3c70080bf021606747664223801638741a7839d1c06001470a8e01017e042c00d8021004e017c1118e0d232a386411d8e05033a49946bf961701fe128403f8e17028e024484f423b801638741118e0d1c020304704834f017e001470a859f0eed088e0028e15018238242cf800b1c3a0d3c70080bf0042009c111819d1c0a08448c08d7f2bba3862060c00b1c3a0e7470181191c0202fc085802d197a0d3c1538e2101821bf411d82d3217a06a4ac48e10854f11240028e151c02042c01685a91afe1024153859707d61e6481c823705a64e1c80b45a9805e006c0108027005a32f411b8239175616a48cc960a8893002c70e834f1c020084013805f1c32460424d8e0501ba06740808d7f029e002c70e839d1c06380405f810b213e0244992434f8042009c02f80df0376037424d8e18801700b40058e092c4a002c70484491c0206ac0028e15073a380c08c80bf021600b465e93b50e321e741a790bd011e02440068e0b1c2e0fb418d85971ed208ec30782e50ce90d3e016834e8893002c704802d089216c41a7c34f0b7b165c11c45b19c2216c40028e150216380422493b50e321e740058e0903560e747018119017e00b485e800d07da165c952823a8b63001470a810b1c0211249da87190f3a430c0058e090356018c05f85b1217a58442de45b1997a54242cb834e8893002c70482d3000a147c01684f10475002e700800b05aa1124708400b800a38543918e210b3e38040d580bf02160d3c00590bc88931124706805f05a616c470749099ba238423bbd139215e3842391c4491c1a38040d580bf0216017c39186fd213e42f43bb814705aa3814708836d248d1bf61ce8e03005a1bf23bbc4491c1a1c8c70081ab017e042c84f90bd029e539c16a8d7f21a63842224ce01035602fc0858f91089235fc1088e05121238843bb8ecda036427a3bbc02d011e02447058e170eee3aee306825a92133e4470081ab000a385405f88078b3e088a3bbc39d1c06380408583010636384416a93b50eee) (ReplayFast.packedGroup 6 0x25c8b48e0904f238040068d7f01a61b5414c827081a706740d480d284eb385409d8e19055e09fc70482751c0109fe70a813b001a35fc70c825b1c2e454c3ca87a101b2008470f805f06f23b04710425b9c32096c157427980be21248b7425b81b2017c04c91691c12385409d825b1c42380413a864b1c1509d6242800d1afe06ec0308e0f06ce384413a82d52c221cfc6f3425b8536096a138d4dd1c21096e0068d7f0376396a109c3471c09036609d8e15001a35fc65e80d91c32084c15682af0946385c8a9879d0dda08ec01d8e0704f2096a109ce15001a35fc06c8e19197a38841098e17094238743cb8e0b272e0abc12dc3711c1d084e70a800d1afe036470c8e210042387c22190d109550366010813b0902036406a8e1f001a35fc02f8017247a460c24b8e21055a387470b832d042600f401d8e131c0e10c42c482791fa617d2109c25d247a096c70482131c0e09fc70585f90fad084e9d388310425096e1c9923d001a35fc1f687950f32437481c827105a6587c700913504b509c611b94df2051084e1c9825d274e07bc47e873d04260fec86e85790bea3d4c83e82711c1508ee20495fe81a7034c708413b855e04ec1564199a23a096a09dc13b1c12008470f800d1afe018402f823b1c3206ec0cc82f11c2a01b42138e13007a0d0c705808f052607cc1f88e1d094a037404a80991c06385c241838f103e38021f8ce1b001a35fcb0f8c4a868701b402f83f122dd0bc60cc83fb004204ec704823b1c3206ec12e85971c3e00346bf859f090a0bc471083431c1637a41368e171c0e0fae01d836daaea01d21a1ce1d037600346bf8061011e0a4c0f994dd1c2206b432387010bee46da0ccc0210276382411d8e1904ba165c70f800d1afe17bc2bc81991c2a167c2048e210506381c136864d0c8e128c907428383de00ecaff82130e721baa0ccc0211c3e165c2f7805f0fb606642528283094e3882141ce1d0c4e3a54a6e8e110d6e18a4581419980da066406e423b8b2e387c02f80171c42167c70a84990fda10ac0ccc02b07f104ee2cb87eb267208f409d8e19247a0ab419682870c4641ac99b413b8b2e008470f93391c16017c0cc8e2126f604ec70a800d1afe1e5c1788e1c83330ab4157832d2b72187c3234021801a35fc9a080210b2e0a0c70483eb0fd60664703803b027638542cc840f1c4201d425186e30476385a09dc00d1afe0e7409d428380424d0402f859b0b3a38841418e14861f55f405cc03b212d00867078021225e00346bf806b1c1202e47088299046100860108e212682017c1a1830f1c110d0e1a180212682173c02f916909020fdc70a944306da386424b849b2bce385c70e800d1afe0244207961f01721b421b6c00d1afe103c9a08005197a06ec1b68e07210207d434883991c26180c01e879d0dda57fa1a1d341001a35fc02f83431c120fac3f58e0703320db470a87ed073a38621b6c00d1afe103c01d848124ed0d0e0108e212682017c187c0dd05364d040068d7f00be12040cc82111c2a1fb4afb4211881e1b2a0ccc00d017235fa010d34100be037402f9341004238640068d7f0946385c2538e1522a61e74376879b211a435404884a91c3a120421081bb03323824aff800d1afe000c01d8e07061e42020ccc00d1afe017c7798e2900f23844169962106aa034e1b68e04801b06642cb8449001a0844706400d8892034c710934100d2017c36b800d2c1d06660068e1f0686066470a800d1c3e15bc704859d01a638849a0806900be084470686570dad08460cc8e1501a638840068e1f26820844702806900be008432482af1c32037470b83590376121420384a9072638741f381a10a7e1e6486a872f0f56074425a8147260601fe028807e8adf066470a80d31c42003470f934100d2017c11c844901ba127470c91890cae4862224c00d1c3e0d0e07f81012c4d06660068e1f01a638848ba8e0d0332040498441af809e44aa0ccc0d31c42129c40540d3801a387c06985970b323854afb81012bf1034e06981991c32403c70d81af068654347034343833238640698e150926003470f900f1c2610041c683e70f3642340d78e090202577c706914321b6382a0d7c3431136034c70a8493001a387c0cc8e19201e384c200838d07ce1e7408080670422381499c8e0b052e49143818f911c1a1fac11c81af1eee0ab21a1c0d3001a189c9a08069000a171c1a1804f03ea00cc2b7883c8687189c00680d30b8e387c0cc8e19201e504c0d795fd204906be0068e1f0332386480795991c0e034c70a84931c2610041c683e70f2a4374080934100be382cb0281f122d2125c70b82ad04ba3d4a069c0d3093238640ccc00d0891034e0068e1f229e4092011c3430305003601181af1c42003470a842f0e662462006c0d31c1a53ec0118e19037608447028e011c3612140ce8151080a06640068974835f034c70680232c1106660a884050c15034e9a0819901a638820ccc0231c320844702805f22ea192470a8d851c2d034e92d8e1301fe084470293410046386437c8d9d1c36151420880d31c2a06642a98ac881a7008c70c8e1b082212240dd82111c0a38040ce83e11b0a0e340d780d309d51be692d80231c320844702842f1c2a482c6c28e1d23e2385a069ce1709421be2011c0d300463832069c6fd0b9e005c71084370202)))) (q (q (ReplayFast.packedGroup 6 0x38540668e0703324c64705419980424b7c2fb865521e63882066c02125f203340658005197a07d40cc8e130b7a180a115ce010356387465e86cf0181084e010813d01ae1b8c3a38e010346380c00780011c1204ec0118e0d01be00346bf800500be4c647059125037707c48de413d801e0004704813b1c02008406f800d1afe01848598003007642fc70382d3210104ee002808f011a382c053d3191c0500060068d7f25fa003c700802101be00346bf80a706b20004374813d0e5e38140ce90eb0a2e0742000c02101be00346bf807101ae000409d413d86d2383a053c00f1c02017c053813b034606ac7018e1d01ae1b8c8568ea905a60d4c844901481af0084700819d1c0a4be406f800d1afe035c03c413b82763834700800d17c635fa053ce010042037c0068d7f011e023405e8e0b1c06029c3a1413b801e380401080df001a35fc0818e05033a1d0c70782d306ce008c047808d2bc1008e7008021020638140ce80df001a35fc0309414801f008406f800d1afe01847008e11035204ec86c873f2186008c70482d50376003c9c34023804600346bf813d007657a209ec0231c0238440d4800d1afe018401080df02761f1437181451c2642ccb108e0525f2420409e8e06828b00346bf803d028906ee16a822a828b008406f800d1afe084403892f91bf104ee0118e011c2204ec70482d510f504eeb1480239c0238440d4802101be03340068d7f000a0b4c09d8e090426023c04880091c16385c0fe80231c26368c703814525f238140a780d8828b00140478e0b03fa024470b8021019a368c703800900020b4c700800d095a0514084813d0dc61c3c9c3413d801a35fc01080df01a201d4ae381ba81b304f484c913a8047084c004800105a638040d4802101be00346bf80231c1a041c0818e191c0a10540a7933500e5008e109808d1c06023c705800905a638040d48021001a35fc002805f01b24be4702814f027a1c5c1c3802281b303643c9960f03fa4ce41f4825a81b300346bf86e324e2387c06c933884270b4c70081a90042037c0068d7f00c21f1486c86e32186091410982111c25096e70a85970c050916700802101be00346bf8061000a017c70c92f9020e381470691212c264782109ce01035200346bf80610042037c3e286e301a203340658005197a12b40a281091c1e0b7417081991c0e00ecae3914b0377385421093aa833307d41cc4145804200346bf8103042504ee7008e110352008406f800d1afe05149f640d384da0aaa010c13b1c2a066401084a52c3e3872010c1bb1c3204ec70a806d001a35fc01080d31c123e4402f916f1c1609142cb90db215a1b8c70d92fd23ed09160cc81bb1c32008470081ab1d2638720ccc1991c16025c09d8e1500da017c06e8021027638540dd8e19094e57520ccc1bb1c32066409d8e150042034c704828d001a35fc7c88061011e502c86c85970dce08447098395048a4e74aea4245801a35fc01083fb0489084601e84152bfd08060ce8e04837704ec70a849900be57ea0ccc1bb033238620ddc1bb1c3a00840698e09051a3e440068d7f0462384409d8e1500da12242418e211c2e0264911419980be04ec70a806d040238842478198840306ec70e802101a638241468f91001a35fc1188e11027638540369341244506ee09d8e1500da017c243848d1c3206668638e16827704ec06281988277034c704813b1c3206ec010828d001a35fc7c895d70d9506ee2cf859d002e38820ccc13b1c320f8401080d31c120a340068d7f1f2238040cc85970376388400b85cf2682103c10884911c3a08047089223125a50c2100c2d52a321d0485690390dc64e1c001890a837700840698e09051a3e440dd41998042034c704828d1f22066471081bb8926201a0ccc13b1c3200840698e09051a00346bf8f91002e167420790491c2e37a470590db215a4c3209dc3e10042034c704828d001a35fc7c8805f2bba16a420484851c421b2c2cb81991c16025c06e8e010376206409d419981a638240068d7f00420a342428f9108121b2c2cb95dd1c42066470081bb8356484470e419981a638240478485001a35fc2048021051a3e4409dc06122d5034e035805f01a638648638e17033204ec70a419981a63864035805f093256b209dc0d31c3201ac02f813b1c3a126cad6413b801a35fcaeb848b0122034c70c806b00423e440068d7f0276005c71082912c3e1b448a5859700761fac703413b804200346bf805f2682037424e8e210b320a44b0f904881a7008414f80d32c02387a069c02101a603662d795d481a7034c70a8021053e017cb0582390b624dea069c5b3040216cc02f84a726f500860068d7f1c1a008470f80d301b2386409d8e090b660e7209dc0d91c3206ec70680d300da04ec02f825b22de066424084a5093e129c7038e1d1c2e388404893a705364234138425b81b238640dd8e0d01a601b409d80211c3e017c705808f0526436c846825b01ba12042528e1d04e34e34700425b9c16026444e8e170b4e16b430c8e210bf222820ccd1431c19036670682af0042387c0698499085632f412d82ac81a704ec0108e1f197a385406c80d3002e388415782a70862384c1c6800d1afe10c4709803d1c360fec24983e70f3a1bb40cc425b8992400c26640d381b2385409d805f1c32096c70b82751c16) (ReplayFast.packedGroup 6 0x394e096812f006532f60cd8cbc8eef17443bb43f183360fc2723c1512b8938be0ce91349c5319ec8674e25889e5642710c0e529f1387e1958e2e9c3b023ca954e1b81d601e270cc48b27c9385e22e93b29c2b1084a374e13820e1f92708c6c523b509161798244868b12141a249698b7e25a2324c0ff2bd50aa604c86488443041c15441fb83f60882707c0e129e9383601b95149c17125c960464b8946192a704c14d298d381e0c292349c0b01ac8b74e038c3648ba700c08b1c4937e607d955e9bd719ec9434dd1821a461a6dfc0eb24f536be0ad8ef6829705340a54da9a84e12ba6d1c0f72501367621291fe9b0b03dc0574d7f80b2419a65ec0e32b2d326609895230265325e0b094ae99270984a824c8d80ae0e5c23583d898e7125c9934c4b836a45ba623c60d2095310e20095cc97c71b042a84b039606146c2708aea9607147428d8adf07822baa565c5790bd9293619f8fe4934f189418e912927a51d06318874092eb0a6c11949098c4e339a47ec1c52779239609783c909c922862b290f70b85227611a820691131f242ad857c90d34c0434c48498aca4aaa41ac6311ffd20c631292928e471c8c270481faa2213242a8481983d20e848b687f7297e1fd2405c20f2599201e315863119251fb664b862919311f9624e84cc8f971cf4378952123411ebe34784ee8f37058c04347979826049c51447778aba3f74a6a85a08e87193430847418fca19620ddc63103751ce604790f08e67149c92b839720611c8e80985508e3b094c10347018cee4e2237ec83705d51be677e8ead029e36f236bcfc70f8d1b5628f850a8da3138c270805b07b214e61ca84ee82f7186c0bd4537a80614dc29c937e8d97010c1d694e301411ae610787c920e2552c2bf45c7866a41a47e588010a72171a30cc4e3023a1504969460b866a19fc2e286bd1f96204c2a085c78f0a52322ded05b101a204c838876f0f0a16f488445c58a3e14e42858171119916f6a4691e5290116c627e90688b5317742ed8c548b3f1214932456f833a0732255c157240111260ab91ea87e30554a4c43ed88a654dc27243e98b5e08f21d2c5d30d02439a00bc48f002d0e761ce8ad926660e741d28aca873b36fc9994387a8c61ae21c1c6c526ed0de6315943e835f09b40d74375892214f41f28c9f0a050d1e2bd807727b60ec21a1c157240242548f542f1821e0dba172c52d0aa60b8e24c84ea85c317f49a88304855f0fbc349867b079210a4a0b959328f241dc01942a781ee09fe02980ae801f323400742798c3a4fa213ac575018109c6027808484b7187c128832b050d091634686a4847f0f3c272423187ea13ba115c02f003e04c2111c09909424c42109c4bd08fd08061948382837717442ae87ca83331bbc37187dd096254520a2cebd1b5d04f6313890e8277047479640d78c3e54f4140862726c9034e30f82510c2d03369b583bb018f00cc2ba82530183114c91840bf949a146c28b8c72814f19ec35a405f91124f3a011c18f219100860789238802f0e3c979400f988e310a006c6470c9a128c30b400b81f20dd2002c61d24dd000600282d30046382470080010042420470395f528fd0016700800d1afe003c702814f0002008406f800500be3834084829105160a3c0058e211c16384470a8017081e01e498c86e3237e380a02fc0231c120004700802100be38440538e0b2bea4492053c05f1c22008c7048e01001a35fc0078e05029e008406f800503fa4c647019167006a00ec703826d0431017e01081071c32008c7048e01001a35fc0078e05029e000406380c301be0a7488d8e2100e21b8c9308e9e8047383c700800d1afe003c702814f0042037c0118e070076000414c8e11051a38341b382931c16001402f82d322ce029a02fc16705ed008e00082991c220a3470683670526034c705400f800200840818e0d051e38441458e0b052238841468e09018e00346bf800f29261b8a007c021020638340058e1500020a3c708828d1c12571c892400b80020a3c708828b1c160a44710828d1c12579480040018042037c0068d7f0002003c00592f9090e030470e8e090462383cac28e108017000400680cd004204240058e171c0a008c70a8e011afe017c70480d70dc61c3c856813b0986088c05f8e2082771f6c2cb9619027d002e700800d091e123400540d79c0a017c7048e01001a35fc0a780cd0042042400080231c2a037c03881450006384c80885970b8a52d202fc00f2bd238040068d7f029e0334706800f0042037c02f913b0dc61bac3a3875b01ae382c6f581bb1c21035e0668e0d001e00040118e15047e40042d98da8819b003c00080c51c02008406f800d1afe041c0818e191c0a121c060814f1c3a3824707962327da3842007c00105a6003c70480c51c02008406f800d1afe4bf43a1400f85a60314700802101be00346bf800f1c0e030497c8e05029e4ebc89d40c18046385424384891c3a38842df80c0801f008c70a939b1c3e07d411c800f1c1a16fc4d340239c02008400684850926124470c92f9001738840058e1c801f008402f810724da386471084850b7e3852000c0011c12003c700800d1afe008c0a3814f1c1e381416f91ce8047380409e8201027a035c37187930e8e38040d18e03001e0004704813b00463834010800525f2084c17182e50456)) (q (ReplayFast.packedGroup 6 0x27a20c4c1790a820cb419586b300be1a4c05f813b0a8e062428b89f283130cf444741798a820cb419586b300be1a4c05f813b0d1e05e40c48c1717c2535c5d441798a820cb419586b300be1a4c05f813b0d1e05e20c4c9bf28e22e840c48bf92ada2fac270934d074207a45fb41898b624424969875d031253422d8c191031a23322a0c32d06561acc02f8693017e04ec347867d0a822e5452b8bff183a32245e99471066631943b58c410bb2506c0c892908a830cb4812832d06561acc02f867d0d2602fc09d85410a2e3b8450b4541956a409428b8a1714060ad4632876b147213f479687c31f5647949a3413b99162e8c09d8b9317fa306c5e894710b7a147c28584e302e20474480413b98c6289c28b87ff0b8a285205fc6b3065a0cac05f813a838f2d5c87f8b48817f2c0c0e38517017e144c505860b1439071e28b89ed1fbe13d44f2417997222d6ca6b8b5082772b8428d89be80bf04ec581813b141a142c359832d0656322c02f898b09c604741158c99022e13bc814817914ae27bc50b8947056a13fc831935906623b843408fd314c505e6768851717fe4424838877f18ca0d7c3b583310666523c7e98bd280bf0cb419586b3141a143c09d8c8b09c6017c08e85b120520cac0bc8a5713de285c50191091dc20ad4341907126b2150497441799da20cac28b8bff17a64424199875d20e243a43bf830703120d7a09dca0d0a16143c359832d065604ec0bc9289038e1ddc31e47ff942a27b42de8a008eef145c50a861913d918f6271811d00be147c5c98bfd14aa16f45e885b11b4e26922d8c4e309c2016c1cb93410d624a0c3568f031e1215d43b59000838f143c0bc86b106561acc285851f203213841cb84e3023a0cd43568a430ed611ac0e3851713da0ad42de906314023c244a241c7972629549698189032638b20bcc6b3017d04ee19681791d2e04ec0bc832d0656071c2a3c5171409071e1be813b02f20cb40e3833d89fa145c931876b1431071e09d8179065a1ffc28b89de827705e433f832d06562f845b281c71d2e04ec27141c7865a05e41958a1f141a1ac435681c70a3630320e3cbe10a16147c28784e309c204741cb81c729360f8419e928f07e630543bb8c16867b300c78485011311071e5b282b517520b3419f88090eb905e6506850b0a3e0cb41958179038e3af44078abb0ff22df45c2876b27de41820e3c1790656071c55d8b7d0a2e27943b589e109fa171a0e3c51713b905e6506850b0a3e143c359832d06561ac435689830a2e1454289860b1416214c42a8a091c4a114c3b58a13140e13f42d886e120a63f2c2a3829d0c7a27c419e918d1e121c840f2893902f2071c17f8ed293072834285851f130641d419a82b521163b04406881320e21e14166835f023a136c0c284e3148d260e506850b0a3e0cac5f7956d17d61dac5f3898317423f5c9a68bf693070cac506850b0a3e143cab68beb08a62fec5f7876b17ce389435886ad1e1233dc4c14a0d865605c4276851f1b1a416c82e832d0656283428b851b20f2419c2718c0ca0f3138c5c25067a116419a506d07913ce283450f908ba0ea445c7245079a0f2138c74b50798a2641e427189e4a0f3182c833c4e317dd417619584ed1b1a417452b851309c6293a82ec5170a36138c63a4c8b94ce145c645505b865613b46c686b309c602fa80ccbfd0a2e28527f2c0e301453f7e4f68f8313dd1f0e28b8fdf0d061a6c3fb876f1fca285c3e18a289fcb145c87f905314093f7e4f88a031fca27ca7d4c333060d3e0e28b89dd0b8e277a7b4c5db28b93b8619a833314051ace3598e9d8d16306629384ec8d670cac35986ad14761a2c27084e30fa63b849e395370da2127c1f9923a8d671a2c35686b30d412aee28d851313cd28964f2851717091ace196832b0d651bf633986fc8d7f3e9c7c186551f511ace35993851c4a1a2c35886ad2032178c7c88533144a4ab43458e25270a3e442998a250a1e110c7b4851f0d7d2ad628b89ee944b56ac74e46bf8b9e2bd435f8a251832157c55a8fdf1575306660a85171441289660c851714491afe2e78af50d7e41264e0851715d91afe82489c50abe1afc2af89b91fbf18ac2598fdea0934124578c51715e141262af85170d7f2abc19a862b0d7d2bd657a89c8a0533074812c5171451406635993851c4a1a2c1fc84eea027145c4f54b039606293c28b8c749607146c2898a5695eb145c57a46b3a70a1a2c35685e70fa6404c359844320f2179c3b58b032032406e573851b138940668458ae5202f146c4e146b3a70a1aca581cb03139140564d88ee38a362a2a76ec9ef1da3145c5ca4e97ab1a146c2898a1e9b4f070496947e39dc63b4476e8e970fc6369a809c4530d6713bc359923b085611da800c69322b213ba7f2d0a11c913f4e35886cf05d931c64e0851b15c52946528851b18e1223e343833f1f961a6c28f87f70a161dbc4474fc7942e146c5fa4f91a06214222dec333057616f47594f699c4a495c2938551097a40c2784c4e31e06526ca9b93210fb50a5614c82951e9d3c0e9a084e31d26017c7294ef78ce213ba770d28f0d16138427187d3077e54dc2f19031291e13ba766c18529193b0619a8fca9d7b2d6c5b2907517293a7e28d8a5c9d3b40dc2774e939e52149c82e4715860e0c148e5871521b5396e6c692530aa5) (q (ReplayFast.packedGroup 6 0x1ac0e94be780d62f9a5b2c06b16c918f6035863c934b01ac4d24d7f80d635fa729c06b1ca5176603585d8989701ac62549a780d6269a157c06b055d088e03582229b0301ac6c0500180d651421ccc06b07313ff6035958a9fe701acac04bab80d62eaa7efc06b27c13f6603592949faf01ac98347fb80d61fea7e9c06b29553f2e03593f69f5701aca584f9580d643127c1c06b2a5d37ae0358dea9e5b01ac941434b80d60d2a25cc06b09713c9e03594169e1301ac7f94f0380d64f4a6c4c06b1b110ee603583b89dc301ac9b74ed380d64c4a768c06b22dd3b06035914c9d7b01ac8c04e9b80d6488a74bc06b24493a4e035918281bb01ac06e44bb80d612ea019c06b0065395e28d85191455393628d8513145d38de12086129c5b189483e4e2b8a3628c2702c6dd297a196a6fac5db1771370e12892f701a5033603580cd079e4daa30ac61506364ab230ac61d08a6030430a856d2421369e03594d30065031e03583d9255a06040634d8f8cea33de03591a6827b090409e4cd58c3e1ad2645c2df29bd318e153876b0265036607580d8915308d4a2c406ba79201aa451c38d07592266159811d283501ae45188a900d62262620c51f1fb1306e85686e3121501b6048808d1d3501ae03692fb125a147c0354899913201b4275851f1fce22a2500c2b31401305e31282889213481470745cd8aba5072035c06d00d650c42e685cf121130562ae85d10af92e163398671271e17223eed4fd0c2d17ee2fd86588c7b19e49d687fa8c1719ec30545c18ad607d42c745b988be1f72102c04d010507fe9918a8c83a702547ca406983fe03fc6ec82ad01060064026820500d20fdca5881d302d107fe0ff82d31ce208142df8b8b182a2e14a0980690c7a16e407e91570362020c813801905ba03742408499094a1702568c6a90aa117067e18f8f1ca23a2c75f8c171f820a44045810d035642f22dcc1ff046a08142dc85c1171630545c2941318362b448138c2785ba353a60dc20502d1305e60b8e4d01e6390a60bc0e501ce3e2a31ec63d0b8216e410281ff046a4a943368ad102d12c0e728818f1e152b460268b030196020a31ec1ff00d203f4041801907ee4c4494e41ff840a16e411b801d005a07fc0418e2901fa04dc0b442dd8c7a37045684205982e081400e86cf05ba08da60bc205003a42c403d801b003239c460a80690cda1ac43578c171836563c28483211cad306e24f956f1c09305e2dc85bf063e184cac791592062149c80f847e840b39c40b085c10b7e2e2c60a8b8500d2020c065810101fe306c0168237216213b4a0b8fd302361b3c357828908fe141c0c08205182e13cc6b78d770cae350260dcc1502c2020c2728101019639c42e08069006607fc27685270d9e1abc23f8a3a982f3354670800119ba545c6684c1588520e5460a948f0fb6142260acc17085201445c28b8b00d20e5460685c12a9e30540969077268200ca60bc429295130562718c0d87b60f5c3108932971701a402781f5232616dc041823701961fac6068b850b722e2c1ca9282981b07d4a4d823697c3119402183fd071a180cab183ae82872f840a14c03811602447154bfda08a43b25fdd03b1c8d2fe6195831e97ef0a8c4d74bf5871a019c24990d697cf394c27243b189ba011c1d84b8b809e087c2b294e08b6f1fac5f381f5171616bc2db94e097172e2c5c28bf49717420402787eb03ea2e2c10f4bf58fd62f9c0fa85b929c1084e312821297d729f41518ac097cf1fac21487ae97c3124c8224bd1a266087a2fec6990fee1f64434825f0bf9128e06984a325192ea602a821e97470a7cad841db8a2a4962084c1db02110a4e0f98293048d2e5630f8575049e184a5c9c0751c1a00e40004b91865609448da4b8b8bca371a46fc4a311bd2e1696d85b3006208e218cc097205906d60da83192b55151e2048df48a83151c2a08a1696d33c9c71b82611e652d962b985751ca517ee22e85fa96b70ca418f4b519ff23ff47f646198c3240aa581c069009a54e253ac68b0bd9295ea208a9694ab147428c8a2c948f309c28e8a308a2305c42884a2794ea1454538451181fa06c403495ad08aa14c42884155807203a40aa8070900f023c14590d88fdb201c3f64a1f9c3245c49ea4a1d84a2243a50acd8d09c5283623d882308ed282622980048787388c1e185f28edb0ccc3b68fa894031a0ca0d49ed89c2526c94e8395291d2696271949b1ca60e54270499f8032541a4c5c335111d26261e1817a93070be40b4417982f227ba4b9c52d0aa923fe47f8eb292a3194c8304945978e24e628d89fc92032a7c28d89b2919b05446c7488f86be44348304853938e146c574480992a2573c527812117191ffe01381308f870904a9e477792ae146c49a46b386a643e231ec5db1b851866a47892c8c1751d46bf45d99eee50d22e3c42b2b4517167ee8b688b7b2d7c50b812717e916c602e85892391151e8bf85419dc228a419f89f28a6f03849aa433d8202581a0c4c5a7247505e628d8b8c827704ecaa4812302422e2a09dc99f128a049c4b9405f8d5a017c794852724ae15442aa92fb218902fe74984e280bf0cb419586b300be1a3c34980bf027615040bc8189067a145c2a389f114220cecab68537141217643b58a068a8f18642e3433d9f0613f427083a10a2e27ac4f081e9251e) (ReplayFast.packedGroup 6 0x26e428e8ac4814f1894053469b8aca1a6a52ac67b200127d67d8840f1bbd0d061a085e1158d24ce19d92c8868327d42f085650b9e39341a08933149b149c7c84a398d1e18f2519c51b0a2626fa0bec17d0a1d289634182b3024a13ec9ac4a198a0213dc4cd49f58d2a0b72499c3bd2b2922a6054847a91432aec51247e5877e22a234dc3cd2b29176692b91590d3516de2ea8ae4843308642d4c69318310f2e1e58ad50a3a26f21e5c51b0a3226ea10cc5a9043208d494783ca8b23175455f43cb843217541dccaef0a262b9211ac5e1159908662d482190796159434893410b9e0fcc9dc82350b220ee44fa88a08b2316dc2c843cb879616a42e785652a62085c7bb934129360fd47938bd086c70d8c8fe43cb8b520f2c3f2858b09c21762454c56507a623623f2c5cf0b52504c1e5861b0d221f941ca88a191424ad23f2c5a90b9e504c2b28679268251f43f28c0d1e4e37aa3f2c5a90b9e504c1e985d9879616a43108a3a879716a42e789330aca163433c934120f6017479642198b5215949a085cf0fca086431183cb11a217642e384cb1b8e27d487943cb8b9e1594a9882170c46163433c9341098a0ef479642198b9e16a43f2821911a20f2c30d84cb21e60fcc6e347e5893212746e343cb8432159434885cf126616342e383cb16724ee210cc5cf098a188449985652b2a017423382191d4222a487987e48aaf146c4e4452b8a56155a4fac6790ace51f24f0d47502d5274634994a48c3326e428d8ac68ad315a430c41e781a2036c0f3464389c6190c27049a3934613d44cd47eba6721fac14049a78a3a31624c9c50b094254da481c4e529e2142a47dc67b0ce9236633d8baa8b6f16dc21e434d869a03721ddc4e309c20eec72948d79ca6138a42cc28117520a122efc5df15f91e8e22185088b53176c2d447618952037236ac2091d1916a634a8af70d2a0b741f985a90d37149c95a420186920802321c3b71ca516a6576869505ba144c28a8ae30ed62b62251c65306b90de61208bf882eb0fcca4d40cd865652e2063c9f50a3a2eba05fc2dd02ea0334569902b0fee1ff43e487d90dba02fc251851b0d362cd49968a92817f2b4c0ba80cd018e02fc2d4867b0946147428b8b33070618741bc932d16d916a6251851b16624cb45b744a393c24e0c4e8437993a2147459743419cae2954611417595a640ac3fa8ffb0ffa1b743fb87d90f92097406680bf018e0ca41ac83010b520d040ba8625189228d428d8517186630f436280a682eb05d4614851d14690d063fe86dd0c3e1b541a08643094628cc1c1851718750d0630f8a2b0d8a410c3b084a282eb19fc315944d200a20cc1bc92c928b63f8432c848703e20d04079845d11f605d2321c25125c2187c1948903243e189c32192211fc20d2c228829f16b6269c6da476184a20ca448180d70c4e3f847ff829f06622e441c280551b091b563fe86dd0fee1f243188eb917463f82251c66b09461934946469b8cfe18ac80288330cb2516c02487a28b530c0446b88d90daa3f847ff8ce70cb20a3c079926a819b0b745698b7317660acc33f941b023a138c6e440c7817e03342d4869b0bb64d043418a31180a2dcc3b0833b1326146c6178a4709c6138408e812f0776417c063875d28d6311234dd0610fee41c434d8a1916c2232482f837d18011a6e83088010f0a1fd43b38ffb0fee41c4341833b1fda3acca0f92c9111e0d743138495149a0684872905f1e46064442c92788b5328e42d48b790566146c34d8c36949b29348148b0a949b2dd44818a9291b741c43b6d29909c5033605f8bbb1766236c6fa89f50eda2d2c83093830ffa147458b8baf06561b543128a4d1c0a006c05580cd176d293646d86d51ffe514c1988ff28edb27d428d8bb08dab189c318862b176a240c5db4687a0be2d8205fc687149a31545f48a370a2e30fc36a86c5017d1b565dc8c09060e1d7415d86d503220b345bb4307867e3fec87490650a3e0c1a36ad3bd0daa1db2526c2dd0d0e29345ac82bb0d360cfca01851f20561fdc3b78307860e05c4285469b8d061a6c5bc4b59949a2eec5a5837d1fd11b560b886d4949b2e745ac8a078d061c56159869b86fa506a343c69b17d22ee462a833f0d0e30d4615877520591a6e503869b186e2ec4516954d16de0cfc85d818d1fd11a6e5038be51c5640c415d833f149a3da42ea8f7d0d36049c82f84fb22ba1d743b390e90e2930c6093941a949b281c5f290311862293234dc33f057619fc34d9359268a1fdc3fa81250ede1d9c38ac7151e4530ae40986bb1f2e4b2428c8627189a31445048c2aa05b43fc0b885131e5230fa618c33f0cfe30c43ba88130d763e5c9648e570a36189c5198a09146930c627a90ff02e2146c7948a2e949b281c816867f26da1fdc3fa876f1ff641145d8833f2a3629349648241186230cc52a856d0182308a822d031067e41fc313936d0fea3fec33f8a4d2592146c5198a351412395a818c51b13e940b661b8be58a3628e2503cbe50a36281a624c62b1c0925de5d884fb12ed16a62d48c48a0571a648308683177540a61519456a04f190c06e50258c864e6424f926e903315743408818984b0a7c41c4a2b9456147428b8c24945728bc28a8a2a96672dc4a9a8b32a03f4af42845019a33a0a02305c5f505ba35da035c06b0c150c66035831883a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c08e84e10b6e3024268476d94761a0c2db86990fee41c43b68b7c8c5f50bc527462d841246aa19cc6950be50b6e34186990fea1d9c15982db10021e143fe86dd0fee1d4495c8d8b284a0a8c7fb80f10c5e18b419c86da926716dc00a8b511d3e2d4463d48478d061a6440087850ffa1b744e588471b1650941518c351fed230e1998fa9030a4a4244cc9b7150a232455c47339612273c4648b288e173124609469796ce28844648c0e89a31a0c34c87f720e24b2c268463b8c42230ca8f4391a90e142a063c697018e0e444c0850109f62edc5e584e10dfe4a3c1d08bd903d22f521c8c0c7072218ec4ce851b12850e4606386970b6e13ec1c88c1114960704948833b19050e4634b8501018e1a0c2db83910d3220043c2870b146a264c629470b89c20e8434185b70d3220043c286ff251e26ac0f48a5b132632421c8c0c7180e1bfc2708c21251e0e841c8463b818e158e34185b709c62264549439183d2307a063c391018e2b1c1c880c70ac64d344bc851d126d158e1c880c70b6e25fc27184e10c7625ba063c3910d2e16dc28084fb018e25ec4bb8527179a478c2b18bc8818f1a5c28083910e164d3494780c68e171a5c28083910b6e13841d0870b1766549c5dd470b89c20e843b586ff27ea40145774563a0c21fdc3ec85630886495a343d0051f8a19fc5aa463b823a0e847e243918b6e1a0c31d86870e161a643fa8ffb0722146c49989468e171a1c49d863b130d1a1e2db86970c761c2c34b84fb157218ee34b863b0d0e24f49a6928f09c21ccc632811f24ea24fe28e8996927b1a1c31d893b269a14744c246878c761a0c2db86990fee1f2483884e309c204741d0905f12e118ee34186970b6e140431d86870d321fdc3fa90711ff6138c08e905f251e2a92343c63b0d2e140434185b709c64a3c08e86990fee41c4343463b8d0616dc49e86990fea3fec3fb90710f921a5c28084e109c60e8408e937120be2dcc5cc86ff1fda18ec5cb493d8b6e180634186990fee41c43e484e109c60e8408e937109a3417c5b3411f927e13f449e41118d061a643fb907120be439402287f50ece0acc16d87d90abe1804802820b0222146c3f8811f09a11c2e27d86830d3220043c2870b13ca07049b38b8c8e1713ec34186990fea1d9c3fb90710566506c752814d255e293a1c8c9331341044602286990fee1f642af8601200a082c3f8811107221c2c8f54971a6e225c2552d42f16f11a5e5b18aa516c61a5c4af4c2b80b2087234bcb63152616dc34186970fee41c45b18ff118562b9a61bc621077a522a5b1cb63186e24044d9851d269a2a7261bc5b70d3a1fdc3e48901181a30a65508517136530666c5819120bd2d8e5b185b70d061a5c3fb8c191295261e28d898696c716dc61486830d2e1fdc8388b63202930d61ae80f10c5e18b419cc33923d930ce1df84e0985330a45a88a9718571a0c2db8c2a985316dc34186970fee41c46144c2b8d2e236e46d87f698531db45424c19a0e2236c5b189351192255a5b1cea51fe226f200ac6830d2e1fdc3e4883326e21f643fa876720e22d8c00a4c0d89c20e849b88aef0ed61cca605c4e118134a3c39947558eaa19624d5ca5f1356264c64a4b639ff21fd434182b309a92d3e6078b2923aa2d8a00ac0490c02157c34182b320be082c73782db0722044400a4b19969e2f1ca9a8b188e0f038438345698aca15a2602c0e119252efe1fd8bbe976b03c45da459f81d2167a528c5e514a1300e9a0864298030cac6e14bf9811a300a5f9c31b1cbd2fa603090b297cb032c7eb4bd18d161b421a3c03b068d2f160498ffc8e0f010c38342f182b20bc25e0c0ef2c2900860d08020977f108471f4bbda6823f7a5dcc61f2a8d2ed6242921c97630414a66436f82b20dba5d7c61b1d410c8e1918ff297474f5c7e54b9d93be2d444f74b918c42163a4c9c1c126cd04e6a9b845901b604e44c94b8580b60f72481d06118921ff2333c0db120513562af900509aa199a5bdc2a32231284e509851b17e52dde4ff851b17952dd62db89f91482286ca338a4496df2c6428d89cc96db0cfc9644b518c562d425b0c6ab0d5a0a0213bc27725a92d6e6c088fa96b313843b591a5157e0edc22c4b4ba87629ca59ac5d52a5116de2db80bf0ed6176c9478b0a8b6f2cd42db85d5202d2cd605f8b3511a20f2a59cc6c5221d2cd62ed8c709667149c8f14b318d8a07749ad497da51e02fa4bdc97d09ea13fc4bd4b2fa51e1dac62f4b17a51e0f2a4f1cb1713ca14644f14b178a3614745bd4a41962e292c28c8a40962f146c28e8c5a9617270428e8ad895df2f0428e89fc95c31b141a04ad3822a3262566cbcf0a2e27f24ccd17d29ed25064a0851d13312b163368b84934f2b144d3497d92fa13ec5e249f7a2b24f0421f49a7934e292248ac9f7122a2df24d1ce6b134527de4fb85170a3a2efa522cacd149e14645224acd8a36147462e4a1b9816146c28c8a1a958f25ec28d893683b7076c56b851713752b1628d8519147d14ae0eb852a93f7016401949f793ee14544fd49f9958a2ef428e89f8958b146c28c89f694a31a3c9b04a33ab0e2942391cadb0a3a271211aca332b5e2b8205fc0bf04690d062938722817f0d0405f8a2b8e6613823d1d3b10bfe1a6e28f87a2817f17842e7834104321a5405f869b14552afea9b84e29577) (ReplayFast.packedGroup 6 0x18ac0ee82fb297524ee28e89b290e30a7c32e43338666076a3eec9550a3a24d22f9c22b02710cce570833289eb2a241dec51d13610cce34a8015077a0ccc02f867925521b1c8e143d1aa8214da199c3bd04ba0054711817b0cf215e434a85e506a20f443ee82f9127617cc2138431086a21c44cb84f503d60cca2f9c5e5280e413c16389770be51f761de805f002a05ec30d8e230ace55ac34a8f9b077e0e9c1278033078e28e21e8c01502f60ef42f28e230ace19e434a83d10fba501c82782c727e51f761de805f0d2a00541e8817b0c36388c2b3956b0cf23e6c1df83a7049e1f740194a398cf2159c3eec4e31ee651d22f2cbb900ae096a1e8c25d1c4605ec2bc83fb086210d417c893b1e7a3d847dd82831bbd0ef600a817b0c36388c2b38679147217941de83d108a609e42d587dd0ace55ac31e45e5879600540bd83bf1472388c2f28a4d03b51fee34787fa96e72b7c28e89c89473005430d8567141a28e41e54a0d88a609e43a189a1093a283251cc0151c4605ec34a8a3890e3375c7ab8fa71e7221c41414b67a67250b25b1c51d136d2d4636286b48c7f18fc1838aee969f06ac6d44b199e1211fa584c5a712592b5e04b809301964d4a014c029005615da563c4b9146a3b042ac4ac5a36231ac1424aa5a11229f686f8292813b271c56e809d14f9293e1de863a949740cc924427780aa09da51dc4bb0ab10f0e1e1817a94730f1c2f94a35897211ea519c3d10b252886530851d18d9199e33394eb2b1d283e5dc805304b508ee01d823a93ff156c94b49f9a05e525428549e98ab609524f3c4a90e8518be32c84ad0c5d27964e98fa886670ccc5d095d093a705c495649aba57a2afa3edc7db23b218420f3c1e71fc511f623f90c108f9199e99486671cb926764ce862b18f90cce5ff8c1d06662f4a4d0c0d10c9926767e78c82874f0e9c1404997ab4e51dc19a833b173d095612a9230930f00bc4c349939dfe3c3c32a8f0c930f115cac747418d0a1d02228c4512461261622a925e93034fd434c497f8a663e424bdc3f5158925e62ac8555020e126c26449778ada433a4b8c10d298212ba4b5c56d1c5125964b28b3d09f225aa4b7c4b309622b5a4a3cdff1d9e3c547308ef9029e484a4a1c169273d226644c8fbe927b187423e493ba9be0fa448746139ec2054c756459b8c26166c2ce8fb48c273d6c2cc8f66801b003430949339e2a37fc0a78ece9207016c1ed490181c6428a450c0e903a122669db8de0911f540c6d9487190e237742028dda90e31034a0648478202021a36cc6290db11dee11c82ea8e174b1434584e1084e13ba343c77b0d31176634b85d88c7f2fb428e8a0e8c5f1f243ec9371286e516a316c391072e143a2b1c2bd1c4a3c9a268d2e31b022eaa00ac563002a13444ff8b770a3a4d345e146019c923b348844563802a13445ea937917ba16dc54990610fee1f245bb851389c6138408e83a109e34aeca0d44d1802a134448044d78a4e13c492b44d189ae302c26844d9979a146c50144d789a200542db84d717ae41843fb87c9181a251226bc5b7002a135c26c85131632146c4ed95351399144e312805f0a26146c501946928a9144e4818bcc89b316dc00a89f909af138c270811d07421a1a26ad59f256e4aac096812f1fb1134600a8c2885b70cfc7cb4165812e024c9a74015802a2a4c15986830b6e506c2b189c5024e2b9a088c18d1f51031e7388288802b031c3008015022213449a68165028e14d434185b70d321fd47fd87f70ea21354a17851b13b20b6c95c884689ab1a0c2db869910021e143fa8ffb0fee41c4a17862f167e30645c6416589a204443008165002a031c30085b7028e144c28d89d305b6279a0b2d34d0d0616dc34c87f51ff650bc4478c748223031c26886010b6e1c2c34b84d50d0616dc34c87f51ff650bc3178111171900562688015269a189402f86830c0216dc34c88010f0a1fd47fd87f70ede18fc0b2942f0a3627bc3168a1682cb16dc300801509a24d3426c86830d321fd47fd863f0fee41c4a17851b13de21c4159905f09b6135c92b8e6f02ca113c2ad8a631f3e28e231fc6830d321fd47fd942f15d513669a6862500be1364341869910021e143fb876f114218b45f744d98cf21a543638830802b005430085b709ab1a0c34c87f51ff6146c26a942f14b9135634186990fea135426c82b317390056268862500be1a0c30085b70d321ff40638147002a1a5c31f8111170e31245c641118d0616dc34c88010f0a1fdc838814720be24cc0c8811126ce31ea316c62d21c9223e93a8517149d1db604b8093050d18fe341869910021e143fa87671ff61fdc838886113ca293c82f833b28ae223c7f6863f255d1cce10490e48e1716dc00ac147002a1a0c34c87f720e2138c270811d0742417c8028b8f0a2e27a200ac8a11466044400a460189a216dc385876d0c011a5e3b58a2a8c031a0c30086990fee41c43998b4f0d2e146c8ea89de8e1713442db870b0edb4d3434186990fee41c444c470b89a216dc312805f0d061a643fb87fd20e2180434b90050e16136428d84df1f6e2e72385c70b181d1346063876d09a224ec6058b7492771a0c2db86990fee24ec83887c909c2138c1d0811d26e2417c92a493b828e16dc4d389e3022224ca49bc2b3186113462688a1a89e3456427844d18eda)) (q (ReplayFast.packedGroup 6 0x3122053c0cd130e2bc406689870bfa0cb438e86c50a36029c5734987819a271235ec787238d17f606690610ffa1b743fb87d90f920d6435e83010bfa157c419862b2872512432c80f329d917f62fe80cd14f517f606685fc8d7b41843fa8ffb0fee19fc2fe86bd0abe40141d0898716da2dbca5f8b04930f41843fb87c91066157c3fe86dd0fb22c1c31594392892082ca2286588d7b2c941838b1c8bfb41843fb87c9265a2a4c2af88330cfe18ac2fe461581560f149b543b98c4e00120c6c4530c2a3002066c71d20c21fd47fd87f70f9219fc22983b9031a142440c851f0ab61af467383310c4e033494b83ec831b063411a43b98e3a0ee42b9c56d10310ee638e8453031a187483087f51ff61fdc3e4867f141a156c2b985752542147c35e8331077215f41d083ed127a139419480531779222683087f51ff62274a9a8fdd16350ee683087f51ff63f741dc418d8e3a18740c690430cd620620c6c18d0ada217638e881984f24a84313947a898341843fb876f1c8a546c313824125dd063683087f70e3a1b143b790711112217428d88190982417ca9a811d031a43fc2718b22898341843fa84c1060e2d72260d0610fea3fec3fe86dd0981206683087f51ff61c7444e953516362dbc40c8b12913b2d4c9f88fdc911318741c1866b141921764448579113a54d442e489d93d63d1c4ee4889939a4e0c4ed485d939a272c42190e48e3b176c38e8adb169a1a0c0888209260a0e8427089e28e3b04441048c6082230ccc0888c5f0b520ccc08889a70a262dfc51f86950e3a1384a9292570a4e21741cb83d923c6319a38ec11d024e138c62c42c385861c723e1c7f7100241c43b787850c01144e088833318be144c3e185a909c60474199885d0a3a495c29392bd23c62cd242ec1110666280457747c38666044492a45f394022f3a289c111172d05c633d9321180504460b88adf0222086433f83cb02e2144c54445d9a51641bc41c4171822205c415e82190a3a0f2c3e19535253e07a42f985d90432299452f90610d221fdc44488fa8be70af42f989d50d2215b447d47c38a3a08644f790610fee1f2494f81e90afa22742ad8b8e82e305c4088821909ea1f0c94f885d0bb3401433f85d918c921762ec8a528f87086450d851d0a3229045228a0b066a4ffa0b8c171022208645558c6104162c3412e85f70a3a14643e1885d103219ec28e811104324d044c384e32a4a04747f48a63142315b45d5485d8a3a26d23e1ca4514162174430867f1fd60cd44c586db0516091ca018fff01de437424a81a10df505c65868aab0222086455b851d13de418419a87f70ffa2004a018fff0ede1b743c2851f0c4e4464285865502e24e4450887c306112c360888b0d043254d45d94b0d95562adc54b867f066a50145864ab78a3a2772555c4f516c504462ed8adb153a1a0c27a8ab71376005434c87f720e21dbc544953527f223245388ad50be604445554adb8bb60ef41e5851d140e26ca52dd0e505665194957945706763acc8288637035649e494844c1a72213047ee4513a0c21fdc3e48512913b2e0428e89ea8e3b15d438e45718ae22272295c6c50a5511462b98450855f0abca4d4a0f862a2fca0ccc037033114362868da68c2b18549504547890a151a4cbc1151cb50d1e20d8346910b03e45e24881aa120bb2438c1ff0a2e210a3aac2b3056a2a6227ac5b709ea2dca391c51b15d5199e55389c9126e2baa2fdc11d09c917ce2f28a0f09c913d60ed84f506661b1443885fb079619eca368b590be6199c5bc45fb89ea09741ac8333079619eca3689970bf641843fa8ffb0ffa1b7433f8adb110a22049649439289a18ac3aa45fba0c21ff436e87f70fb219fc391855f0bf640124cbc67b28da41843fa8ffb0fee1f641968a5b132e31a252dc67b28da0cb483087f51ff61fdc3ec851d14b6265e4cb92070f4521c636290610ffa1b7427a832d03ba384459c851f095a500c198887107092e0e7a092ca84030bbc1004b7d8cf651b22fdc62b0bf518fe12087a289eb18fc5ce84f516fa0864a9a8a7e96fb13d45be8b8289eb2e7431f84f504324cb4538932d176714744d74b9d86662c2a5cbc333134d289e318935c8c7f16dc31f49798bb62bf24a0c5db14ed18fe31f8333144d18fe199863f12822e7231fcb97173a19fc830897909c21fdc3fa83a10f92138c31f811d0b0615f442186630a3a506c5444b9797662bac53f8afd15be2a9c54b83ab172e3c5c9ef4bb3934e2ecc99689e2976729c45d0c51914e52df628e89ee92f338446208978944f2e7462f8a27265a2df25ceca7f15fa54d454b4941a0c21fdc8388941173a1ae427a4b9d929226bc5348ea514d52c3658689ca92f3384459c849b03ba1b141948dc5070a25e408391491da20c7c1618642961b14745864941a0c21fdc8388aef12824954752920c972f29fc57e91d5152d2d9e29984ea8213130c03e81088fcb4d043f245298a5211542844a1193d63924508462d830218b23cbc79716d52c5e5b382ec957f18c45324333962e0cca4e8c3bf13a104e655f84e309c20e5c09c47e58fca13825c7c69111f52de62f984e486672de41e584e106664d043f2489d857e22725bcc33313da0f2a5bbc4e3045627425bac1dd05de0dfa51ccb5f16ba507c5ab49378d0624da199c3330795265e36286951d8a) (q (ReplayFast.packedGroup 6 0x288428b851b190e1a5c63f49db8bda2bdc7e1479b81fa1e6a4ecc04b1d3212f473848fba45202822e6c6810b9a45b2317c08f24590aee0c38e50840318bc58741d984364c5c68a417fa5a2094c15e817f04720d2487c417f8ada1a4496882bd1c8255c451e834920d623ec0bf820108a6192c283845501ba44cc33a821b0d5204440ec813b0266334466d8a5715f5080651e817f0d220af42b688fb25a23904ab88349065241ac28491330cea1abc354821b24de54b481381d9026608041c2800b1d2611ec088813b19c2338c000845f15b9080609986af1fa63b0423d81110276027400041d983b2080215ac2b505762a024ebc695149e0cca4bdc97b219d17962b3825102f603042f249d589c20efca5249cf84324cb24e6cb910665272e2db943890a3214455e46018f0a1d943ba86009103085c19142e98cde19cc44082e8937303a403c49a7851a508a4c3c465075f0ff4379878d21aa0e3430183af0b2e2b2a3e5c1ef0f9653fa4a9c43529512526049809908f524de0a881531b6515062a08fdc919b1b148d648c98b6e1a62273c4e72065230e072880691534ce400648a38a2e26e20a2c16d028a254a0abc48308ba41020a5cd951cc6228c0a581571b2d228e73188cd1b2122765548ab291130b0482c4885879a547a432cf5b09223d8a42ec2191ffd21461518a7688f339c423c484f8ed6300c00e903309b12066a4d83ef1ca516f634985bc8fe312743a147679866235a08dc2c102351d2e4e884e08baf175c51344d589aa0cca2fec5fd13d91c762b382788e2b29745cc812718f51b5e32387ed1f45199e57b85ed1e6d199615582dd0bea3cda31bcaf30a2e271a317cb3d024e275a30ac76b148517f699089a48b8b2a4c1078a7a898313044a445bd85820baa167c2cf1d71157e36b8c148a83438460a44d9a65e0e9a260c20f129511deab188a288a3040423f43c581560f1410943b98c5618ba015c01900560f6ca53430793ce184216cd11f1c19080e0b98d7e838f21949778253006505f62fa8d7682e700c47ea40d7843613d2066ce250a4e3f2452640a78bb6029c00a871d019a035c0b9953502fa43945008209023a071c27185fc82fb1c740538015019a035c0b98683014e1a64a9a88010f0a1fdc83880150e3a43945008209023a071c0be88c903224d9c2718b28838f0cac128883904b6114404980ab1e062e8c854888482fb54d4341869910021e143fa87671ff6199c4e741738d0605cc5b5817d031a2c420bec6990ffa1b743fb87c90c3a50947fb862708a612b413c89ff08ed05ce34186990fea3fec0b993f11d6505ce22985091032147c2b685c481af033405380150e3a035ca9a8173031a2c7a0b9c71d014e033406b953502e605f400a90610fee20048388785038e080c6308191041230941b04203859a0b4415882090bb1071e05380150e3a217422985090ada147c444417d802a063458a4173814e54d400a871d13e62734501885104a241846308451100208243c2817c81af029c00a871d1e822d5434c87f51ff620642b6889c819b029c00a80cd04ba071c06b868314021a6408e87f710021dbc3c2820302e6230c14984e30b790a4e0c8936682e71a0c34c87f720e223243fa876714020474183817309c6304a0b9c76f20e23a9415986830bee0cfca8d90ff1e460b6414981731bc61d2a183c4e317bd080e05386830d3220043c287f50ece3fec3fb876f21ca082438e80150c3a1504101830700be46aa183ca1710aa1992101c6830d321fd47fd8a29140a130451140d7838e033412e80a7002a0c1c3f387f720c245b45018bdb0a36017c6308bcd041225ac27180d70406045c1634307814e005438e8453060e4184a9b84e309b10c1e838830710021e141dc855f0f864424a56811d09c62f322afc7c9014e005438e8ba50a362e7c1f6c3ed13fe20621dcc76f20e20c1c05380150bee15044f88a03109e0d7c1ae94031ffe482488280ef0542068431b820b0e710c1e0538bad173627cc7f4811d024e138c5d341c7814e005438e8f410d321fdc3fa876f1ff60c1c0e3845313ca2d7ca3283b91471071e00a8b6b13a6071a183c0a71e821a643fa8ffb002a1c745a48b55168e4fc483a40cd814e005438e80cd0d321fdc3fa880120e21dbc7fd87670f0a0c1ca9a8b270abe280430a835f0322199e4ec88450ccb507c52d4615965a2c8459584c18ada13022afcb1f139a2c543008b12860f029c066869910021e143fb87f5002a1c742af876f060e2794583902916bd0c1e5b5830716ad157e5a48b55168e2dec582417d84b617640558f02819b19fc34180cd1e81029e2ed80a682f315b430e818d0c2a114c71280050182093c019817d204e3c2445440a7814e24dc0bc8683130d05e649b8179014e199c38a855f200a0e8434c87f720e219943f882b3130f2f4c28b8a02926f1c740bc867b2006261c38ac1791706199e05381790cce2a4c5ee93790e29199e053893702f22df457a417982f2029c3334937926e269c05395351682145c4ec49a7926e029c76e4937926e269c0539535140e2c7a4d3c71d126e19ec549861d07061c747a086990fee1f2422983ed2b1e0e8401689e90af9261e05380cd2882439249bc0a702f254d42fecb1f167e24dc4ec4179814e05e2066d535163d029e83080a70bfa0cb43fe871d0c4a) (ReplayFast.packedGroup 6 0x3d92010c53b1ec1004e7b183f91eb608ec71d80211dfa03f400989e71eb9004e07e8dbd006e09cc0a28f5f090e107478e81031ea2022c0a28f5f090e107406f80d108b611942e08f591e9e0e5c14584590bee004c3a6938d1d59004e130828b00ce091c009881d118606ac756402184e6022c03381451ebe121c20e80df01a206841cf802121b21bec3d3830521ba12d46de845b08be119407f8f5d1eb23d4402886571eca10d40df439f84e605147af8487083a16d46de80ff1ea20a3c1458f571e9e0e7c3d587a921aa1bc431a93d51eb918d60a28f5f01be18342e08ed51e3607dc8258ebb04ba0c6c4f580a48b83116c23288df072e3d621cfc41d028a3d7c06f8d1d096a195c22d845f1eca0e7c7ae45b5834205147af8487060a1eec2904305806e107437385b484e73d9c1828f5101fe040c0338273060a3d440818efd034205147af84870c6a18e42e087bb0a45170620e838ba1aa57b2139cdbd006e3bf404581451ebe107401086e30b6908ee1fc8f5b1ec60e2c7ae80f51b7a05147af8f63083a09cc11d8f5884e7121c01e845d1e3908ee7ae839301ee3bf40d080f91ea2019c0a28f5f090e107406f823b1e9e2074403423b80ae3d7407a81451ebe170411d8273209608742c48bae847736f411d8f1a8b830e4c0a28f5f090e10749ec438b81ee3bf40d080f91ea2019c0a28f5f090e107406f85c10dc61bb437387930f5a201c32284b50caa3d3c1c5845b11be3d9a2e0c0f71dfa068407c8f5100ce05147af8487083a037c68e85c1096a195c32a845b1eca3d9c1cf8f4f100e1f8486a8644873f237c6f485ab073d1f8607b8efd01ea36f420e80070b69191620e81451ebe121c1f245c181ee3bf403381451ebe121c20e87ab0f4e43542e08e3d0041170607c8f5101ea36f40a28f5f01a20a441458f671e9e18342e08459071619143f045c181ea36f40a285c11ebd0fe61fc89f08b8311ac4ff43f987f21bcc37389a11ea2040c07f85c11b790fe67b189f307f23d741cd80cb140636f407f80fd1ea23bf4148828b1ece3d3c46f845b1daa092c78d8e7d2a3a07dc4fd4a0393423d4408180c3028a3d7c24385c10dc61ee429049eb830e3b7a2e0cefd006e10742da43f9828a3d7c243841d13d61eac3d486e70f421bc41fc8f5101f2040c07f8e3b1dfa36f401b85b5a23a3d821fcc41d028a3d7c68e829105163d9c7a78a031c76117c76a8f1b03ee248c7ac805d1c1a36f407e83f90b823bf21fcc0d101960e54214803307f240fc2da94749407107407a80f71b7a1be470d49ff84223d624f5c41d028a3d7c06f84b508be117471d8f5901f23d4414889ea93e703244f8ce3b01f23d444d0c1451ebe195432b8f671eca16b44d040c9828a3d7c7b1848701be022c7568063035603224f5c6571ece0d3c7b249e79b7a00dc0a28f5f090e107422f8f1c883b05147af8f61083e1044202841d1b7a3d647ad8f6501fe0d3c432cf510e0f19547b346098b1a3d722e3c0ff0a6f195c7a84317831e42942a64305828a19547af41bf872e237c22c83d91e9e17dc2c492df1e35051607d81011c7636f41828537037e3d9c0808dbd028a064c7b041c3a6323b7a0c9c419084610347ac8f65069e3d6a0a2c1051dfa2794374872f0dca1bc4371871b060a04046de81051dfa03ec71d81071ea2037c0a28e7d031e206c76181cb180a3c6c12e835b1e9e4c2c0fb8f5706024b5c8d48ede828b3d8437286f10dc61e4c18281bf1ece04046de80fb1c7600dc0828efd020e3d4406f8317028a3d6c25f845b0326171c2188f59298a3d8c2c6809f2342301412e81c28b8f1b9437886e71b7a01844fb860d1e9e201c60288650b1b061c261c5071dbd064e0838f5101f638ec0808dbd037e3d9c18286e50de20c5c25f8f610dd21cbc0828efd08b6131429a81931dd912fe99f8ed504ba09840e1cf1b188e3d3a0a2c101020a05141cd86eb0eb606fc7b38101020a3bf407d8e3b020e3d4426184bf11be3d3c710835902da070a18bc6e50de204046de80fb1c76041c7a88f5d2aea3d6c18b84251eb2118493493dd1daa097413085791e3630ac7a74317820204140a24305820236f40828efd02b63d820dfcf61060a3d640838f51052204046de806101f638ec01b808b020a3bf406f8419223a1b8c0df8f63092a06843e241bf81be041c08080fb1c76041477e83051eb236f401b8419223a06fc374872f0dca1bc4373815b00c23d440688d1d13ce3b7c0c3819b0e0e301404f81cb05e23bd47ae8f4f04ba0d6c73e84932616412c7ab80591eb60c5c3078609043a0e6c2e390370b19279e37181071ea20a440808dbd00c203ec71d808b020a3bf406f89e7091e27a62838f5c837f1bac3ad86e50de21b9c7a882911b7a018478d8ed5234209942308187054a3d7476f81bf1dea141c24a8f62860b041c7a88291020236f403080fb1c7600dc04581051dfa037c1828f5b09263d84206911d0dc6279e3e289e5833a3ab22e0c24b1cf90c1621281071ea20a440808dbd01f638ec01b808b020a3bf47b0815b060a3ab42e0848f1eba119c29384c48b83067406f8be8860b04046de81051dfa3d840838f510522018407d8e3b0116037c7b1853d092a068406442378b8208da170cce90d69090e121862b060a0b843ba865f10264b224abc9bd151604844ab49dd94c2)))) (q (q (ReplayFast.packedGroup 6 0x3ab40a88113002634742a2853b1dfa3d8c25281b3291e40fc0cc8edf239640e43748e0f278a38ec78d809309ce235c0f1419980b6025408a8d891b19060e0218013040905460098411083e3d646de805b010504fe1f0810980264d0427585330a620372021c025021205447ad876b07f63d847af84d30226004c13f8e3b00863d6421a8dbd1c6a04fc81c878b1eba140c29d8f630a0e3b7c8e58eac80870d14021846508ed054621384e082130fec7b080251ebe134c0898013268204243b5827f1c7605441f78e5303061e2c3748e0f1b7a10a427041838226347428185050a7604442738f6282a3200c7b28439078e1bfc57b4109804a13841e381092832200c57b8f64821304242704145aaae11741c793cb0dc9009627080250026051424b84ca828b05142198dbd07f600940098d9d1eb63d842698f5d02a23d8c24d84ca82a30e4c0898375027e3bf41538e3a829b327c2824145898a009600980251eb61264836402589c2119c7ae848b08e2009471d814500ce3d8422d8013143e102c7b2814d081a172c6de414d9dfa3ab40ce80e30226004c096816d235e496c78d8f5100823b5413286f30dde42dc8618bc10516472c7ab81c31e9d05167b0811309c211c41e084671c763d7481e8dbd027f10341c9848b27b2383a089c249027e3bf408991571cf90466270813282273d840a68eac8213004c03f410388b60f5207bd34b0405033e1238788819312242438f671f063d8a061c4650d95008688f92508027042428581451ebe04247b184870026033c08c81b503063d5c18e81ad1e9e008471d80f501f203dc6de8f511dfa387429f835b0e5e1be44504021802606d47ab8119019e060c18e8f4f02123d8c0d681451ebe121c06f80211ea2040c07f8efd1b7a018418296108043004c0108119019e060c18e8f4f011e06d47ab829502123d8c0d681451ebe037c0618dbd01fa3bf429f819906b6063c0e88e7d028e01348f440c3828a3d7c0848f63090e107401b95b6804305147af81091ec600840898e3b0212054406180c882a305147af841d02123d8c24381131c76054477e80fd1b7a14843dd86e71c1905460a28f5f02123d8c24380df0a7e068475685210f6e1cc40e681511ec106660848f63034205147af853f090e107406f87290e621ee43d68523096a1adc22f8f6721e63d7430682950191044e0a28f5f02123d8c07b8efd0a7e03d406f8ead0df215bc39686e7022504260a28f5f02123d640cc81cf1b7a555c371870f0f0e3ab48e58edf0a0e248c7ae41cf833204247ac841d028a3d7c06f80ff01ea03f47a88e3b1dfa3d847568545033a0c5c32a8e7d1ece01340e786f321861ecc8e585031dbe134c7a641cf802619c40a28f5f1a3a39a4928818704ba098476f8f4f141e36320ccc24901fa3bf409fc1cf1ec104260a28f5f0212122424284831ece3d6c7ae834f1eca3ab40cc8dbd0c2604fa0ccc1450b8e3d7a09fcf65028a3d7c06880cb027e3bf47698536827f044c371870f2396130a089cdbd083a26e2084cf61021204fc6de8613022504fe00986710196014427783951e063c9c8414113821236f475681451ebe066477e8545083a037c0ea81991dfa0674009841d028a3d7c06f8e2f027e472c16980031dbe4bb41ac81128333004c20e80d1019e3b0471d8e0f0dc61c3c75691cb036a3b7a084c0d101963d5c0cc8e3b02123bf407e8ed31ea20a3c10e81a91d5908766de80370116107406f914a82133d5c0de821d1b7a03fc1bf8f61043a36f407f8f5106b60a3c0cf81991c7610740a28f5f0a8a073c045890111ea23c4084882c843b067c0cc8e3b011610740a28f5f01be018401b8f6102264474371870f0f8a0cdc98e8eac833305147af80f501f203dc6de8f511dfa0d6c0cf8daf1ec1044e2a2815b21de4472009c1131c7605147af80f91ea2004c68e86550cae3d9c7b285a52421044e0898dbd0c2608747ac81990196034400982731dfa3b4c7a881131b7a10740a28f5f1c1e4cfc371825d04ca09843c38f1b1e9e19548258f670bee183470b8f5c843b066406580d1002609cc77e8ed31ea2044c6de841d06064cfc12e826504c23c6c7a7805d043a162411d436589063d72181c1130493184c6de41998196034400982731dfa3b4c7a881451ebe1c1c22d8013028a3d7c22f8f5d08ca3d642838edf265217dc06580d104e63bf47698f51022636f42e086051e9e0a2c130830304921d1c0cc43039a3a0c041818f5706ca27e2139c1131b7a00dc7b08013083a05147af8545223a056c37286e90dda1bc439787ad197a3b7c139845f13d109ce20e81451ebe037c05084b509061822089cf61002610740a28f5f01be03d407e8e3b1dfa15140898f5908ca09cc2c68f5d09061af4491427381ea38ec0a28f5f02263d642328f6101fa3bf42a2841d01be39a437a86f70e5e1eb425a80c52402073e0a88eac8227044c7ad80ff1ea205147af80d11a3a0e542149037037d044e07a8e3b011603f477e80ff1ea23d8400981451ebe037c139845f1eba141c76f81870336073c0bb81131d59073e24280670a8a1c8438d918d0e520a840e74273828a3d7c24280fd1dfa3d84009841d176a1eac3d490d50f421bc48fa80f51c7603f477e80df0142386430442478f260d12009c1451ebe3d8c0108012847705147af81bf8cae) (ReplayFast.packedGroup 6 0x8760628e3b002602ba0e7c0c5043a38ea0e1c2231df9033e06790728167026400980b31ec6128413941578f1a1eac5da40b381663d7c7b080251cfa14ec2438113169e3ab20a8cdbd01da04a2059c0c51c76004c68e849708d2141c7b18d9b015e02cc6de8129003e03ac07484591ea23bf430f91cd04f6153c7a540c5818a3bf40e18f630986031477e80251cfa063c0ab8f60818b03140e78f630026088a062cf61004a39f408980c502ba3d6426e827f1d5a3e5476f81511db109fe062815d1eb2127c0128e7d1ebe0284232818b1dbe3ab40d185071ec507361cd849f207e141c276415d8026578a062c025018a3d640ae81cc818b3d6c7b080c51d5a009473e823b039a092e8108f62818b3d8401283fb039a057421b8f591eca3ab47ad838d004a39f426e8067007e022c0898013021a08ec7b181b304964ea46f780c50b3612bc4b886d306321c4438c82b71e9e1cd43da81f107620e94282424b89ba00fc3ca87990e6a1e2c1d685150a0508ee704903b298907360128e7d032a02820e1c1cf004a39f401f8f610226004c07181a1031e14f490b80a1039a116c0ae872d1eb24354a628f5b085a070a0e7cdbd01c204a20e1c49f099106967b080251cfa11a4ada84e32ae61094215842d1eb23d947018dbd09ba03ac7a882771e3615ec57141299ec2009473e8dbd0072044c03886e301871c3c7048eac8143009473e80a1021a3ab2050c1130186070c0e780a11b7a201412e812900ba06947a8826122563d3a0d2c013055904a612e8013055a08ea050c0c30026578c7af80c31ec2070c0e780251cfa00fc08980a108b6092c09487050e1a1c6c3da81a51ec614ec28141a5872e009473e850728423b7c70393931dfa06942888f5684973d7c0e180c3072e028422d805109a60f5c21a8f650ca2195c7b38f5116ce0aa2050cf5f1eb612140618f610386073c07380251cfa00fc00980a10dee1eb425a8bb50a763bf41118f6283873d840618f5f004a39f401f811300263d7422f81c31b7a092c1fd95a48497030c08980251cfa00fc7af8f611eba117c0e18dbd002649f4af18f5a8387107c0e140c39ebe3d6406184111ec1030e7af8f590226009473e8f61002339a4379870901ce13748f58011018508ee6de8f1b0226233c7a8421d802655e20e7c3fb072e004c10e81cf18e63d7a0e7c4ad07f600946f681ce843b0fec00984672b4a073a0d1c0251cfa044c00981ab095e1c440e986f104963bf20cdcead0307009473e854d0e221bc4231824a82ef1534756415d872e01442198d9e82af066c0128e7d021e3ab46e8871f02ed05469018704827f03bc389411788b6117c1eb80571c7503260128e7d022606cc0db8ead1dfa3b7c0c2856e80df555c8a28156804b3ab40648f59022601bc08a8edf027e00946de803d240a06d2012c06f022e004c012914702ba3bf47af813f022a3b7c0d18f610a6a044c8e5871921861ed439685030a36480208bc013004a01bc08b802f004e05447ad8d1d093210b4806903f047625dc2768e3b2b6a1524297827f08e62b1a09fc117005e05447ad80c91eb23d8468e83fb0822105c10e406f81923d647b0801300de0fec20c813e80df03240c18edf054e01bc6de804d27f901be77e80c91eb23d840128535022601bc124816d0dd21cbc65e87791c750a9e0c18edf1ec2009429a81130026472c38c90390f6a1ba428184d3054e45546de42a78226383cae18e3a830703247ac82a71ec60c0c270813302ba36f41828f5f090e060a182c1511eb6004c24c81d286070a9c7b081511eb603247ac80250a6a044c0098efd0aa60c0c6de816d04921ba43c5850309a604ca181c04d29b50a9e04a81511eb6004c2528273836e0372124c03d223905461f0815083d70ffc50f40c9819205460f58024819300940648dbd085240f40a882478a4e154a0a8c2472b7e009434b82488193091c01280c91ebe109474895bf04924d340a84249884a126400984c88193092471d8395004a032422f8f5d0132127c1398f670ca23d942138a4c84e712b4009834f1eca195c7a880dd0a56444a064c1131ec2107c70786ed0f5a1ba439786e50de203840128535096a121c24484831ec63d9c7ae8507013212fc76f8f51197a032477e42499ec2044c6fc8f5f04e636f4076841f04920a9a139c05b002610a40414247804a14d40898013021604547568edf0346091c71d827f1bf23d7c13990ed0e321eb415395a51b790a9e6fc8f5f002609fc7b080250a6a03b420f81e284e7044c1fd84291b7a03b40f182498f561b9c03c42479d5a045476f8395022608ec1fd8429121236f211dcead022a3b7c0d1811702163d8401285350226347487690c320721cb43748cbd1dfa40f46de8e0f083e108c10ecf5f1eca126481b4183804a14d408981832aae4514820420588323d82101d00f1b79078e22d846b06ca12d20eac425261d073e7af8dbd083e3d820ccc19d0ade066439441c39c1e038491941b59b7a044c03b41998f261c3c1f2801121d9060e009845b08ca09fc71d41518bea0b747b24025804a08d209fc2051b79010e9b18994804b047408984d3004a3d7c7b080431d5a05440c18dbd01da04fc4c8816d16e228bc0de85030f621e2c38786e92396383c9e28725032d04fe09f8f5b09c20e540128f5f030636f40768f610086)) (q (ReplayFast.packedGroup 6 0x39f408680551eba123408983fb085a02b47ad406fa0721ba401281551cf9012e0128e7d1d5a153481c86e9201e05546de403f88463d8200bc1bd00aa3d740128e7d1ec2005c2458483091e3d6c7af8f67009600fc6de8039223a1b8c3878176807f06f402a8f5d002e122c7ad84831ebe0094216803f1eb2009473e8f6109ba06f402a8f5d02263ab40b4810d273e027c71d404b9ec2009400983fb032636f401f8f59082e3d9448c801f010100fe0b4900a802f00fc7b38f61002e064c6de80551eba05340cd8e3a802f00fc7b380171eae067c7b08f6300aa3d7404880251cfa004c0258dbd007203a488e81bf0dca1ba414782950de21cbc7a8831900de03240db8e3b0a8a3b7c1378f5f030a0bc48dd8f58809700fc7b380171eae3d847b181bd00aa3d740128e7d002634740258151018a0a3c14a8f51063206bc0db8f1b1dbe05a40878185014237c48058f651eb215ec1c7844907621e4438640a1804a39f47b1803f1ece004c00b8f57009605440628295063206dc76f8185021e3ab40cf8f61037a044c7af80a10a8a0d0c71d81991eb2055c7ad404b9ec612a47b081bd004a39f408980f101c603bc7af8e3b1ea2012c6d0827d1eca42740b4900f13b23c6c2ca939f1eb24cac2bd92c709ba266a062cf63007e3d9c25480171eae067c7b080551eba02440128e7d00261bec3e286f10e5201bc71d8093018a06141398ede818b067c02a8f5d01221bec37887c50e5201bc71d90d90f1a044c8f6813f240214d47a88f5f1c2636842198f6502523d62037c19f004a39f4089818f01423b0c09f81cb04ba3d441ac8220807f005c7ab819f1ec201547ae8091004a39f414e806f1eb2031471d803f01c602840d28203037f01840df41a5804a39f40628e3b01c6005c7ab829d033e3d8402a8f5d012206946de806121b2374475641a587f600940378f59037a004c028808182d20202062c06f1eb23d840de81a5038603146de41c38026107c2068f5f1eb611c40ea41a5802e3d5c14e819f1ec201547ae8091004a39f40d28dbd00c200e407481bfa10e44720d2c06f1eb2005c7ab829d1ec206f401281571eb6019c0d28df91ebd069602a8f5d0122004c07885452a261eb40f1928082af10a44a1406f80de05460318eac813f1184a19406f80aa3d740488f61002e3d5c0cf829d00de36f40128e7d013e053471d80e308c2559437d414d87f639c204fc0551eba02447b080171eae067c14e806f1b7a009473e84dd0742027c07880e301de3d7c71d8f510096368413e8f6502521e243c98c431eb610b480e8f1b0b2a1394ad4412980aa3d741c780251cfa137402383b1075a15ec22d82771e35027e02a8f5d0122067c14e806f1b7a0e3c0128e7d09ba011c86c878d075a116c2308d9b1c7501be030841901d2421c12440179ec23d8c02a8f5d004a39f400981b900de126c7688f4f013e3d6402384dd071e005c6de8061083203a412486e50dce1cd41d684611c76024c74d8f6713ca18ba00bc0251cfa3d8404f8f5909ba3d8c02a8f5d0226004c00b8f671b5a3a6c71d809508c250cc0878ede802f009473e809f1eb2011c7b181b9002601bc24d8ed11e9e06f402a8f5d052e005c74b809501263b7c57f8e3b102e1184441401780aa3d747a785f91eb2004c7a88129086e432c78d92df0e9e1e948bc801682533d443298f64813f01bc1018f630372004c037849b1da23d3c7b080551eba02440128e7d022603a404f81931ece0a5c5618eac813f03a40128e7d00723d8c0dc801300de126c7688f4f1ec2447437286f11bf238ec0c7809f180a09749278f5080df3d847b180551eba009473e811300263d7c05080f10a8a38ec0498e9b1ece04a46de803900de107c88e8f590dc61bb432a80570e8e1eb47a881e301624c6c13b825d1e9e3c6c0f88f528253028471d8f611ebe3d8c02a8f5d004a39f40948f5b029a3d6422e815702a105367af80131ec6028471d80931d363d9c3288f65086a05320a8c45d20e5053605080c28253004c04981b9019f129406e40c5804a0fec4a140c39ce238ea050c0251cfa063c05040b3a682004c32887611ecd02be1fe8485015b0c4438c879d243501560628e3b015a012c02a8f631ec2009473e8113002602bc234846b1ebe3d64208853b09ba140c0128e7d01861ec2056c0551ec6031471d8f611b7a04a40a880eb1ebe3d4423481a504ee3d6c20680251cfa044c6fc81111eb213740a694c480ab009473e80b31dbe043c0628e3b1ec2004c68e81c308d211ac2368f5f1eb201540568dbd01da0dbc0c28efd036605ac0f040ad8386031471d846b1eb211a47af845b1ec2009473e80ad019e3d6a056c1c3018a38ec02a80ab004a39f47b0846b1eb2137402384691ebe1044272846d08b602cc76f810f02260e6c0568f1b037e47ac516870d085e1e447b2857b076906fe7af80251cfa061477e81b3037e10bc3f7891910c906fe0128e7d030a3bf478d8f611eb2137427280131eca165492e857b0b6e31e2056c1c3018a38ec2348f5f002642748a081bf1ea1015601280c51c76070c23584e51eb2004c73e80b31dbe043c22d84691ebe02b40128e7d1ec2137402384110226012c02a8dbd1e36555c372873521260ed48cf8e4e8387009473e81cf1eb202cc76f80c51c763d84009821d009636f420c83f10385) (q (ReplayFast.packedGroup 6 0x29bc02a82a300e6138453940738a36210a037ca6914e201bc5d04071a0c2295a037c7f70f9213842718a570742047433f84f080ab00fc021802500aa29bc52b9061100245ec0de84ad0a86091c0ff4055a5fe19fc52b40478b2e122407692672aae3cc437185b3215a25d478c4025807e010c10d82ab10a2009402385ed0bea165c02a806f028e020417c82d300e23bec89181631cea3a9c6db810d00720fecabf90390dd201cc05b80bb263e2ff42158f3080e300fc021802500aa214453783610efe1e043fc90610d32198404f807109b6138c5714071a0e201c204fd071013d0206428821b05563cac53783610efe1e0483887f920c21a643308081013f047403840819d02086c08892c70e2901be10d82ff1e5629bc4ad83610efe1e0483887f920c21a64330806f1b960564038c2cd173101be1fd8435067a10bc0384055808e17d40128851007e0aac02a82ff12b613ec0ad8ae31b9610d42704055808e17d42f6802510a2010c01f821b05560154040809f1b6e028475383fb00de4472050c03d1e5e10c42138f331e62167c753409f94de027c53b820d151d027e0de8167013e037c07880e301d207246e78d8703fe014c25e80b0813f0fec2cb809f014202b46cc8dd51b9a16bc7238dbb0e2e1c640f7908d0f3a37f411940ad8b2e447418786e30e1e02b42d78e471d6d02b67238eaa8143165c2d685b31baa0c3c7aa409f87f6051c2cb809f1b3206740a183f31b99027e0a383fb0b2e447418786e30e1e027c05680a10b6638bc75540ad8926391c9338eae81434474371870f0141027e38783fb084e027c050ce2f1d61027e3c985972bd902060de82d305f205bc08e8a01151d015602385f507f617b42cb885104360aac21a8437085e01c417c82d300a901c67958f851f163e1c0248be10c060e34721879523e6527a02ac0470bea10d401288510556058402a8e671d5e13742728ae280ab0aac02385f5085e21440b08437086a17b42cb8025043601543f987190f3a01c47978f330c063cc2038c7f30e22424c0868147004a011403840559d063a147438bfb0c05011e0128851008600fc1558f8f05fe0be4023805480e3136c40a404785a63e3c10d8f3714ee2a3c10680711ba605847448eb50fe60674861872d008e19fc57e407185a6051c07480711d6a01be371870f1c5d0156155804310a23e3c17c82d305fe051c10d8f3714de0d8478087832246058c36e8e891d6a374c022810d028240e43748a7700e203b47fb4047a5fe0644255402590a20aac01282ff1f190096428803f0086011c53782ab004a17d47d0402587f6051c34e88010f0a0d841bd819f0ffa1b743fb87511bee196c2a18489053a015495c889301e2009202ac0f1116622d4012c0250e05011e428821b05563cd2021c03f05ba086417c82ab0bb621442ed821b1e56086c08888430a361dac571403f85562fac10d93170cce199479582ff05f2271c28d817115d100968f687ad0a3a12d200bcbab271d004e253849d0871001600b8efd004a116c0098f59021200142128f5f00aa027c7ae40258226011c6de800507f6009473e80390212004c7ac84251ebe03b403986ed0f5a01547ae8483084e3d947b080171dfa12d429d8f63036602ca009c00507f6009473e80471b7a00e400986e50369004e0128e7d1ec2137408980471b7a01547ae838f0212001401c83fb028a3d7c2158f65068e3c6c0098735075a116c23091c11c7500160238dbd000a3d6410280051eb2011c0128e7d02263d8427284dd02d6263a002c06f1ebe011c6de8f61083e0014084839500aa3d74012811302d626342718116800b011c6de806f1ebe03b402a8f5d021200fc1a78f67091e0e540128e7d0072005c77e81130026116c7b0841f00e61bb43d684b50a763d8c0d984a5291e05ac7688005008501be08480130932132422d8ead002604240568e3b093202040378f628103011c6de80e1004a39f401c81130356068c2578edf0e22062caad403f808e36f408480131eca02847af90111d5a02b471d803f004a39f40869341008e36f400b8efd00aa044c0098e0f0dc61c3c8768141239655640d582d31dbe3d5c7b18e9b009602040028ace815b11c498740a19d5a044c0238dbd1eca10840128e7d007203b403986e30e1e042400b8efd002612bc8e581ab1dbe3d8c25281d2808f04240ae8f6101423d7c08480551eba009473e81131eb2011c1c7841108ba13741d6878f0f1602b42178f650b6e1412056c0251cfa3d6402a8f5d01423d7c22e8f6109ba10440568479184502b601284e48143403c7568f611eb20424216801323223c6c06180251cfa043403180551eba0e3c02380171dfa024405686cd0e220282056c0551eba0e3c23080251cfa137402380c50766043400b8efd0226082c09580ad0e0903160128e7d002e3bf43c480ad8e1e0286704824a813f117c6d18e3a812b12a432740818026025474d805522064d8a037c01720423bf2025c54b098d005e037804b1ebe03c402a8f5d002e12340d08091004a39f408993bb1d5901be756804b002e3d7c29f80f10342044c009806f1ea20204861872d21350206012854d1cf901be0128e7d021a005c0258f5f0a7e03c40d081130542074439690c30621012e75680551eba012c7ac80251cfa005c2a6806f1b7a060c71d8e71004a) (ReplayFast.packedGroup 6 0x3262708085019206920dcc0850d2619ec0c4934105e60bac83b89a48313138ca9284e1029b009c09840f78aee292c00e84d8810b13843499525057e0b049a085390065011e02382bf05825494042809900660e6ca4d4085808e19cc15f82c12a4a187c30b8097006613841ca949a808f138c02386931d92159c30f805f0cf603dc3b695231b1d011e2708027808e1a4c27784270dfe13b40138115026619ec1e3808528fa1a4c16090550336053441b82ec829b0d8c303850e810b19ec349802d0dfe0b04a3e8889010a06e40a687d30d5a143c307832506a5021633d947d0dfe0ba2023c027005e011c481867b0d2613bc5bb820f05821b3c17681e50d260b0433d84ef16ee40d400d808502aa04fc16e8189043907961b491230312079210ec1930bba412209fc933126e04fa107c2c10d9e16f2023c67905821a4c2b48674804f00b4013802f1ca60454023420da24e0e220e8c68f0461056e4c39250829707d45d4413f9b4a056c7514057a6760bd40aa86c320d61a2c350813f03a20884271812300ae178c310814b15ca2a7c82f875d1ff61c0457582db1559052e99d86c30d161a8402b85e305ea05540e8906b0442138c091851b0c4226cc4e1905f0eba3fec38089c905b626d202bd33b05ea05540e886c30d161a8411084e30246015c0a589bd1382083c0c985e7041a270a107c4f907523a3a106d33b20d6052c4d982b31382074417a86c30d161a8411084e302aa048c1678e2d1085052e99d82f502aa074483586c30d161a8411084e30246173c0a5851b15ca2a7c571905f0ec61efc716880b14e5052e28d933b0d86179c0c9805705ea05540e8868b0d42088427181231c5a2b8c0aa821b14e6083c106833d0439015e02b86c30d161a8427784270bdd015e0e8906b26760bd4361868b0d42088427185e70462490c0aa812312a6173c10e814b24860e841bb837300ae210c062905f0ec6146c3df8ae327be29ca110c68b0cee04cc277876b09c20f3c11085a72a01091e29a81da8443088427741d18d861a2c350933b05ea091c2f483cb0d1619dc27081d109c5091e0ed82470e160f2a123cbd1079504fe4d88ee3027e090e385876b03b504fe99d86c30d161a8417a8677048613bc11085a7027d090e4d8851b09c62a2a10ecd93043a39ea02bc3d507b6015c60b423394b2146c63b42218456528a10ec15302b23992009c0130c99085e8d891d30511085672592f4841b39dc73d84111cf1081674d838480e708d427083a109c64d0433d876b076e0f1c09c8a53022218b462f8d7f0cfa01ca101d109155d07260e48aa083ff2a4c2db883283e319840f4c2190d31078e34187f911910786104814282731dac09c41d3867e5002091c957024604944d841d180b608ac098929b0b0a51d20aac96303c2257c3bb81d112b6074c0aa84e10326143c1d085dd07bd07863ee877702aa4ab20eac96103a2256c0ea895d03c207a20eac96103a2256c0ea895f0b6e258c33f900503c30e84270877683ab258c4b081d112b6176c4b0894b03a2256c6308209022215cc4b041d3926a14743b5895483a307444138777251e4d342709525032625544b183bf0962074c4b0868b258a173c2f1858512ba18f43a0894f067e1d2c4a641d389c20efc4b1934d12aa4a3c0c984e3104e0ccc2f0858720c21ff403586dd0d1e175c4ae41d1846a25649a6851512a9073e104811d256e0cca0e5d34d0665072654d81c51365070eab58080837f0fa411b41b78bb619620cdc66f033506d633d9042835f05fc17341ab88320922025c105009506961e389d08347529c58c419b8cd61bf20ccc3fb12c9062634694cf1d9213842778199031104262b286790c463ddc08487fb219e0af44bd41998a5a0b8c5f141939576228c0c98ac8831f1a0c19d818e83271a5c30c41918076306c4d3418f8b6e1b6a0c2cfef0469060e10c906082ef05dc5188a470a361a5c61741779872145c51841718ed608d20b7c55d0c62203440788110f921f4436e8c150b420ff432c413d8d321fdc3fe87510dba099c09e942482d70cfc1214081810217920b4c50f0152112c1a6416784a615c20aed39f010e52a422841578c6217549d2415595a6138a0a8ccb91aca100c6ae414d85fe1dea0a2c0e125e22e4a0a1d2ab0665050622d8512827f51d464c412b82fe029a094c3c702324aca08bc34b069a0052089c0591b610426739858e81d33bc415d8f0a81a73e647b68ec71e223f34a158df2819319e487140c5950229ac1078aa28187295c57e40bb8982256a05bc84303fe071453740b389e6344a058c32b05122d84055824d006502b62b68e3681431a541e18332813f262419940818ace034c10a8217208e115c01940738b6e4012038c6810d0e168a037c0eb25be00ec8c240479e5208d2021c33510b90096155821b007e010c012805500de54d40388f2b05fe0aac10d805500de00fc02180252a6a01c43328667008e01cc9824047aa6a01c40238561200e01ce33f8a96808f051c79582f905a63cdc039865f0afe1f243f38fe1008e1972039c1471e560be41698f3710d24bfc023c0471b6e10bca4d407185462a12037c03f0086009402a8c6114d1015610d803f14de015415182ab2996009402180710fee1f2403780a700e629cca29808107420f3c0f493711e4e29e44b585c48103))))) (q (q (q (ReplayFast.packedGroup 6 0x2063fb81ff011202020ffc76f1cb241c400d88d510aa315c28d8209028623aa0f2c1690fee07143b781e503fd080e0b487f7038a159c44f41e5ab3607920ffc08d011e2a4c45c88d3143a0c3445d41e58fee1dbc72c81e50a2e219c50e885483cb248450e8aae838b0cb400d80a70fb2024404785ff12563c8436289270a2e21ba0b4c7f702d21f6404780910bfe22aa0e0c51b10a9065e045808f04d505a600d80a70fee41c43a8808b011e05a44718929116e2a4c82f826b023a08241998181256e245a0c0c51b10cd05a600d80a702d222d445785670302050c0c2c8b10a3621120c0c7f720e2082462b88ac82d321dc00d80a70fee1dbc3a8808b011e3964135820902d2114c44a887d014219e42b389cd0e3a483c2d58a0f0a1d05a63a8808f011609ac104811b8222006a08cc8cd046901ce039887e81f304cc33d950080e7009c43b87f700e605fc44f40738ede396443e40279156006c048808f1ede060a00dc01b041e21fa00dc027003621ca013c83f004e03e40de81c5112221ec41f80730a36222a039c24d0d82155428f887709c6047447f88aa804f20fc126808b011e0a8c13487530f06145c1b081c111221a8c412401b80e6006c1268517124e1b04013801b11de01cc1268677106214744894073803621ba013c01b10de006c01384e3023a080a013c01b0a36247a00dc20f00e6009c039851700e6006c08c818d03fd0466039885502361dd4409824d0d16006c33b808927d6145444d885b0ada05e471292ad0cea25fcad54073849a3a74448401b8036024404780730a2e219c0f2811a80e7006c08c80728237083c046808f10aa0c2442b41198122023c2ff87df0eea023408d83090232215208dc20f04510466048808f0bfe1f3440887df0eea1c9c126808d01160c24a178aaf11aa1a8c45d815503820462039c24d1d3a248200dc01b00e607fc08d88670a3a243208dc091011e17fc3ef87cd0e4e2044a17811b0a3a20fa08dc24d011a022c42d890711ba1a8c41781c110ee0466090819680e7006c10788f3041e093428a8e9d11ed009e28b885680370614039824d0656083c044808d011600b400d802f058a06045de8321285205a408d8e27004e0bcc08c4073830a093433b8831065618947f7820f01120244047823528a6099c03983230a0e0c6c87b8f6b1efe09dc10e889a830b0cac12686251fde45dc284844f0112061433e8685113608d413bc26704e73c0c5ad41858a1245dc126832b0c4a3fbc0c288670a2e24820c2c44f049a0cac3128fef0122023c7d783310646099c126832b0c4a0612133c0ab0c4a1dac91583cf17ca11f2126c86b0a2e146c28e892512361a5c488424b9f4a3c141ad8f888493023c3a882688463022c047826911f108763188629126103e6045808f0439037604480dd05a602340478e011dca3b0407a80f905be1f8a101c20311a508a64748e591179088618488d2843b09a4a238d8a841f015c4524203a54e39620ffc5170a2a216a0f2d2c30ee5025634a809483733fd43eb82d6829b029c10c81b9029a54d44f741b983ca06e427a825d0af2086a0dcc1e5014e060c3fb87c9043208d40a681b902560fb20dcc0a703061fdc3e489cf04ba15e40dc41e5829a029c10c89cf03061ff440086dd0f0a277ca258a8c8373210c0ff41898d2a00920a6c0a7043254d428b8a8c8263338c66b865519d5035600c87fe8193145c425409984062a3204bc097013203544634047808e28aa04ac4e3008e138495192570052017c33d80c9148502161ca929a808f1bfc3b58029010a025409880a7008e2df45214047810a00a409880a709c20f1c02387ed0c8e0bec4ed4131812a04c45be8b2e826304c42714139a2620a22098c4e10ed60f241db8047026204541c840f7a4ae149c8ac84ea812b0254271804709c20f2409881151e510256042802900be19ec04a80c9802a1b1c66a40958c2a021627080470052015c34584ef084e0bdc352404789c2138c02383b726822d9446b80470c3e017c33d824f172a185c22a884f0d1e1932023c139008e0edc472805f27ae2e8c12688d680e700cc7819532808f00a4023948306ae011ca41807309c61dac0888029010a0d5402b88a6810b04b41db88e50052394c781824d14aa24b411e820680e71bfc271812d00e60edc1e3867b268229d46bf4073808e520c1db83c70ed64d2c039807d09d6508492f80dc80e70f1c023934b00e611042758ebd02d901ce02384e31dee0edc1e3867b14961a2c02388e50ed600a412e816108824d24275849b0c86025474b81ed03ee0be41ac836b15ee0d0409c84cb0602037c03987ed0dae1d247c04047808e0f1c3b588e522b219ec9a4864309ce1422023c4270ed60444023959d0fa6229a023c029008e0d5c321876b11ca017c2138111049a0e9c35587d30682290a023c76b22b208a2014c4e1005248ac023814d09c5011e01480c9010a011c4f6949b07ea1a4c33d90332696392c1cc8be6808f526c01480c9010a011c349867b0dfe0fbc5254029808e06e40c481e50222526c2708395041e1bfc271867b0d2602140648029084a017c1578ec902be03dc35585591485083e0f28189019247ec4cf89a483cb1dac31284e109c60f3c0f24029805219d20f2c05f0eda021434984ef253a0e54a47867b004e13420d2c05b0299) (ReplayFast.packedGroup 6 0x55e2e986af0cd61a04006829f0f92055c137863125fe305425683a108fe2b7a0abc7c90cf218c40618eb8825319ec2db86471afa267409481570a36297a0abc67b133a146c36c41298c52146c55f411ba62e3342080cd71197204040c941158cee19e410d80bb8cf60bec6849317018a02ec0538ae3144a2a3a087c679151d040641091d9082a357207fd0e5039e2802074c1c1014d0376129831e80e3507c03840d981ca0994152402b805612f44a440d583be075c25c8a3504464ac2068c07d05f5033e2c484e08193022c4c040c194fa379a038cfed1d66125419d82b30f0a1d9436f835d06be315c82880ef034201ca036c6310ba21574169808b00e23f9c0ab910110ba1ff44d387c10dba1cfc2d09391090a03cc03640bda93a394c2b5806b0b1d02565198332812319fc151813d28722a4a046c2712952164a045c5a9011e00a410c9061012202343f2808a811b0244047802904321a7483084fd012a05d4046409581221f940474091811e00a433d82190d3a07a4340867d20c224bc5a28c89029a13f427f8c8f189e26b40e592b320662062047c5a9046902360bb814d166d022e642814d1681022612e85a9046a0224915912a81130864104823501121fa4487920f0c4e196422984e112de0f1c0c94089a0ae1fe40f882ca80130024ae4408780122fd2040c0092b6d01ee004914a80e700241f1406d80123bca034c0090d99018e0048702809b195c6a6404b8a4e3842008c101201e13248c8863a800f001c13182651a59001e68282611a0d000e7388e510022037c08080ff01fa3ef47c7804d00d2051c03d804b00123c2c75f819d00c63efc2a28e51000603a40e68fb90906117c003872b0df60a849fd40078f421bc422280071fc9000e0ce8f070ade000c88a4069802203f478580ff1f1e39c4728827126e63cfc745881b0de6430c2a68ebe809b3ecc00881011f7a3efc2028192809709741328f7922563cfa008c0832b4a01347d68e8b00223f040258fb31f7e08ec75f404b80223f04041804d2b4a021c7388fad1d163efc26e81471ca23afc70487110f42424c76c8ef1039a3ee4230838f091a1112008c083009a569400c8e7100223a2c7d68e511606062c7788fbf0a0e3ee4230804b03d63eca025c1b3019d00460048083009a3a2cad28fad23223cfc01a801f00320074043814700223ecca478be71d7e3efca09806900c6043426e91eb14920014516870503de0e8c36440118106013474595a51f5a00d400c801d010e39c4728838d00223ef40258f0b01c601b477885071f72122c23088fb088901b67388e51010e020c00e80192b4a3eb40268e8b00223ef40258f0b00da46440a3810f1f7e13741ff86a72866050451b404b80963efc1dd950a80db129424d8fb31f7a0046ad28fad010601347458087028e39c472883fd00223efa013c56d0181006e0998129003604cc02c80d50456159446c82fa803704cc4f682fa8013006c00487f703a5002601380090102011c0648a8c804f00243a880730116023c13488ac80131dbc72c887d010241c403680270012046a036c009012a006c040811120e21d4410481fb18ae4b9c0cb88ae80130254040800900da0f3410d406d810241c40048027841217ec16840098102009c0048453079e009c49e805309c900260409453011241c40408073003605a404a87510f92022c04781810cc60acc00492b709ca07841d0821900da00041648581030501b606e84e5011a0244068846b1cda0b2476d40098112009c0b480dd04a600cc1598009017a0234048811d022a0b440bd90fd0e7642e40c28ed700da36ac775814f01b1061633d80270036183c0a194750d2607820bdc089004e094c01981151ca601cc1ac801b0d2a02340458bf91c4e183c97382fc81bb0acc331801b004e02240e3817b01ba380408a8cf70066050c0c281e082f7009c044808d0122023c7739231022a33da06ec02701121134235817b03c206140198115210a037419341e183ca006a0e3c1c703c211ac27241e5814e23820f0c091011e3c941648e7e838f022c0478e33059200020c2c01b0432009c044802d058615d42b881c7044a226c313807083030254039801b010241c41ac8695059a047495b802481a30224013825308d6061430e867b062a0c6c4118181142203443378b1681a303443a18026830b01cc04680911dde4e2c18d882904950606039835900361a5404488d705f905a615882cd023a513c11f8f02812b02540c68026812b009c04080730036070c1ac809481031dbc0138181030a02044828169031a23aa040c181030a020428d885a8103009c0c680810ede01cc046808f044222ea0c2c18501160924039418384d222d20c0c5190a3a2182013c01b00e60d6400a80271262060c3fb8751046222dc0c08029122d009e00d807306b2009c00a41d39192006c33f88aa838300a411a40738036070403986830cfe239a039c01b00e623220e2c20909a9070600d8073030622aa0b4ce59118902063b78e59038101ce43f80730fee05a40e2801b014e1dbc04088e1125224ac0f081d311d90786046808f0619074e3fb90710036232c62b8209031a0442040c1690fee07143fa8ffb03ca189c0408a931172234c0e988bb031a2302040c20302d21fdc0e287f720e2006c04088e310ce146c62b81e1122d)) (q (ReplayFast.packedGroup 6 0x1ee07186790cee17d465c8d151aee01ec07040e5801634ecab38d208083002c4858d068027010437f801281b700ec1fd8597001601dc3718793215a0f9c03384931a3616bc6a2407787f6002c03a911d00ee031467e814702b2318c66b40bb87f6165c0058d77196a35046b18431007603ac6ad8075071a1b8c3c990ad07ce124c6bc85af1a4e019e0f793a0808302ec07186790cee064c06d817d0326038c00586790cf603846538cab195e0a3c03383ff195a0f54233847108b632c464d848b0082039413290b7033e06b46509021196d03860c9800b0cf21ac433b867b0d5e10642068d571a760f54238845b0512331413283d1028e066206dcca31a1a103468940bb802602ec33c86771ef502ee65c8d7707e601ee35886a90d5e064c06d810300b6008e27982e08027038c005802301764f3465c8d431a2a35546bd80eb051e00ec0d68013097a064c6bb807b01b640446b240138046038c35480bb279a35ec6aa81ad1972345401d800b1a860a3c0758d7700f6359424c9011103e036c00980e081bf037c69a407b881a124403d40df8bee01ba05dc02301c602ec26283fb044e4f3407040bb81c6002c33c86b10cee1abc05d828901f611c4705814901be064c26685eb0932054206fc0230c8e038c33c867701e102ee22d802301c619e433b80bb0c9a037c078c3fb0bda03860058cb91a8634546aa8d7b1afa03ac01d828f035a125403d40df8046038c00586790cee13342f580df01f632e46a18d151aaa35ec6668d7d00c200ec14781ad04ca3d22064c2d91da9031600580eb01c2330a05dc45b0046038c00586790cee120424c84b7032617ac05d8cb91a8634546aa8d7b006e03941328061051e06b485b4023a6823af400593cd1a8632e407180eb1aaa008c6ae80490cf21ac435486771a020e1406286eb0eb61d5c12e8024818b01d40d580c88093031465680491945008e33c86772022008c21885ea8047038c68a8d551aca3af465c803b0016350c14786790d621aa433d86af1a02067c078848b1ad655841cb8467199a2e1401182e081e332e40058d4301d6054c03d40e381e2038a0a9c40d1aed052633586af0fe21842071c0e30cf219dc57b80e302920fcc2e7843e829f16744ee40e382920fec071800b0d621aa4357814f0856557465c8d431aee00f40b482e112161b8c0b98cf502a605520b9c70f19ea057c6808147033a19ec876810b1bc905a60a4814f085656ea0a7c149029e10fa0abc8590435053e33b86790bda1bfc0a4ccef0326050465c80db0191050633c867705b904a633c867b072e119c1ee40e381c603c46a441038cf219ec21291b881e3017400586790d6219ec357821b02e649cc1ee84710271038e00586790cee34dc654803d01c6353c2fa85ed08560fec2cb8d4b12161b8c3c98dee81c719dc33c82dd0cf605dc25e85b715f62ba41d58adc81b7108c20c8d5c8193356c20d8d76818b00f401d8d0a817702ec8dd8151018a11d465740c58802103c65640bb999a33142078c9a801333cc67f8d6f1a4e354c6b18ce505aa03c414c84850011019610c82fa80c7068c27a400b81760194031800b0cd219b417583672a7d02ee00580bb0b661eba05dc06500c602ec1bb82ef018a340467a81550d621aa4357814f029232e48f382e0818b19dc0058679018902ee00580650cf219dc6a7817505b901969a080c92292458cb0b80bb0cf2032410d8063001619dc33d80e300ca4c5c06b80a715c6036c598823481c7002c33c86770b9e0b74927941881b719e433b81930bea0b740ab40bb8cf2032410d8677017503260319341001619e433586690cee1abc06480db032617d46a782fb01c63eac1fb90250b9220f487d86491041038e33d95550469036e37f800a819319e433b80c58dfe0b72052c6790cd619dc2e7935f05b9019633c86771a2a1bfc2fa406380ca02948ad86af0d62059488986a90cf648f4b0b919b222208d451d8062814b444c33b82f90cf2086c6848a6f018a0d54061833b1a8d0196005923d233637640ba80638cee19e4012825d0cf6064c2fa82dd1a9e35c46668cb905fe10540a38d5d02060f42005c6790cee17b4005403f8d524df4aa9400d8cf219ec4d1814d12cd002e33c867715ee00fc6a783771a020d9c6aa819f0cee02944ee866b0d5e04a406d80c90c9a00346be9339001634a4666806501c618cc14e80630f6e14cc2928d7a825300fc05280e726823eac4c280c881cf19e433b81d8807f19dc33c8af72b66444c052803f0cd619b435794d9019222a494686b2819319dc32387ed1af9029609481412a8603243fe86dd0fee1dbc33586af001a05a40058ccd02ee14d499c8d290bee0a7c7f0865d091205ec54880e709120a6c35c851b0a32029437986ef0dee1cfc3cf87ad0c8212d433f93a71ee905ee99c8d29048219ec6408b8927062cec137826d04a2333468a8bf101ce07bc18592092a36423a0bbc67b046905a60a0867b0cf208ca0abc4f71aed050633c867715ee050433581290d5e00340ab864b1afa18c433c8afc82af19ac35781290cd20c1c3a191510c21050633485d3028235f4326921122a105062e9855d0d0219ac33d81290d5e003414f815722da1fdc3e481410c624bfc60a8b8d18ba12b41d086b908fe09bc59f4141a00e08240a041578a32174c0ab87f70191) (q (ReplayFast.packedGroup 6 0xcc6f48d6b006e34540c8924d05a61bacad9875b06b20a9412e80e701ae08d45988114806f19e410d912d04ba3334706911f0b7100ce33b867915ee17b46b8800b1a8619546be828d2b061ac4354867b0d5e34d401981f3006e082401e89dd15f63ae43e7876500920b4c8ee92e50072051c10a82e0809319dc54a800b1a8656cc1ac91050e9100f633b86790bda2bdc69a80330c8e17dc3eb8aa52202439408740378066002c6a186790d6219dc3578d1505020a0c98b819105a6029a003c013001619e435886770d5e089400385ed15ee4ce46a18d71006600dc68a8281262e29e453b86550b9900de00586790d621abc0fa8156806719e412e821b0016350c68a825f1a69001e0038033002600f4019805300b600dc003801300aa012202dc0130cf219dc1fd85f51041015633c821b0b2e01542d78d711aca521468a40558cee19e401283590436165c02a86551a2e00ec7748d6680ab35cc6b08d11052200ec48586e30dd61e4c3ad94f701b235a4ab08cc8809319dc33c8053006e086c00380330b2e004c02a85af0bea01241fd805b1ac10156410843d0325012602485970cf219ac33486770b8617d41fd86551ace018c6af4053800e00cc00985b30b7e35c432a8d7c806f001c0198013006e00f665c85af197619546594037800e00cc00980371ac235942d786551acd00de00380330b2e004c00586b10d5e00f42d78d711042064c21e805305123454ab0803b121600dc6b5403d800e165c00986790cd619a433b85c30bea0fec02a805b00c2357c01e80638c061e74376890a80c31954003405b8016560c33b8d731ab20a442499267010e051c6a682fb05be35440d48cf080ab002c35886af00a60a24ab080551a2235a401d89991215015632a8d171ada00ec4858037a2fa454a003c00b0026165c0198ca71a8616cc69d85af1a8a34fc0038cc3006e341c009800b1a7e329c69d8409032610ec6a095611a7a0e4c06d40078016350c69f80ed006e341c01d84090cf21ac435486770cf61abc04d8289004a4c5c27a845b1292015400394df046a0354106405581460e2c3794037801619e433b80532326052c10d8d39006a330c12e815a8067002c0198ca7002634fc21081930b9e165c3288d450b7e34ec21e84210016014c6838e15090a55da019c5cf0b2e004c01986530cae35cc2df8d61081e064c21e803700a701748c940378016560c33c86b10cee1abc688803b24f635a4ab08cc9051209944a093168067004c32b8cb28027014c01b80130b9e10fc1f98032806f00dc00985cf00a61094aa2403780b6018402a80e30026014c21283fb0016116c25b8471018a00dc69d83eb1a0d00de06280631a1a32fc01b836c80c700ec48586e30dca1e1c3788ed5198a36fc24583930b2e166422388bf199d018602a805307f6038c005806108b6119c2388d0f1a7a032466340618026014c21285cf2a8a016e07181110d5e002c35882890cf219dc02d9317197d016e07181110cee027202ac0e300aa32c4ab0846700b501560098053084a173caa2805501c6016e651800b194e326c13286af0d620a2433c867b232e19dcadf81110402327202ac053084a32bc1c9848b0206038c651800b194e0fec009845b08e2326c76a86f30dde43543c392dd29ee111c65d8597117d014e0a080128083002c0038cc3197e097c6604033aa86004e3348013093203c2009c07b01c619e433b80131aee344c21580bb0bd9004e070807b07f6004c071803300a6016c21880490082018402a80630dc60fec485807680c7002c3c990ad00c601a403340639a06436c682406187f6018c3718793215a01841fd800b00de019e69d8d1b1a720e34033406f87f601a6ab380e51bde347a020c0e300f6004c070803300a6016c218804907f601040fe90b100aa018c37187931a9637bc6a44063801644744858cfc80ab0414770404188620fec00586b10d5e0a0402a86e300820fec88e800b0cf219dc357890b19fa06c4760931700c6009202ac00b0d621abc140843107f61e4c03080551a5e37bc698406187f634346f78d0a80ab1e4c1fd800b00aa34ec6f78d3880ab0fec33c867701d60a2c12f80750dd61d6c152835900a9016e1fd800b1a86345421f8d6501d600ec03a86e30dca1e4c38790ad0de253dcab38d6b1a524f0402d80de80a700cc070807b07f6004c071800b085610946a18d15009203ac03a86e30dca1c3c85686f12ace34a402d8d3500de17dc4b480531afa17e46b5405b9a2a002c6a186b10d5e07f402d810501f634041448ccd25ae46840c38cf880b73b846258cf5027e472c67c4053801610ac6a189f72b6a116c76a8ccc806701ec1fd80e300b6109402480e1085634540058d4301d601d4375875b0dca1bc4aae859700c2004c335866d0d621aa4357934107de13cc170815301f6014c0a881291ad634a41c7828d032207bc03482d3021656cc01983590696081c152814904ba09620a9cd150016350c33c86b10cee1abc1448ccd004a4c5c06b845b1da905460058d4301d604a4694828d03220b4cad98359054a036412e92bf199904a611c823d176200b416f816d2745016e070807b07f6038c00586b10d521abc0a88d431a2a10fc6b280eb007613cc1b682e11ad6016c09441518b2e4f32081c66901e3126c27440e18cee19e465c85ed0dfe) (ReplayFast.packedGroup 6 0x49cc0fb8ac502c2002c09c80f52696462c5c580010cd219b474d82ed007d002601a84f3006e003401a886d023a00040108007001619e435886770d5e344c6bb8437085e10d46b78d631ab64c5c14480f5231e46c467f814719e6067408680af1aea3a6c00485af0fd500de01a800d0042001c00586790d6219dc33d86af0b9e00e401d8d13006e2ba454a9317024a0a040aa94df1916058c1778049158100ee2798034807300d40008007085a13cc0058d410cae35ba01bcd271aee19ac33486771ac617240a740358002001c3348c2d0cf600d409986af00161ac401b8289001a19e433b811a806f00d48d88006806b00040068021000e19e433486b10d5219dc357816119a20b8457d857b1c623372000c00700161ac43578035018e000201acced000d00060038e71000e008401a8161001a00dc00080b3001a19e433b93168003002c6688cd704ca000201bc193000e19e433486770cf62d0c59e82010752337402891b909dd00d60068021000e002c33c86b10cee19ec3578271273e0a2409d8037023500360108007006a058c07e800b0cf21ac433b86af001a00e401d8217236201fc17f80d708fe10dc6bb403b8042001c01a81630cee019201cc021000e1e6c01a400d80720084003803502c60034568803b108d003601c8021000e00d48c58163001619a435886af001a4df42748289094e3b0201dc0070cd2424456840398c4e147c01c85b719cd00e600586b10d5e00840038035231603f40d983190502058c33d80390076463c020403b92da13ec59f40398072001c01a915719c900e60108007006a462c07e81b30632147c0b180390c4e13cc370403980161ac435782810cf613cc6a08d131a66097c4b68b3f024a2c4201ac67b0c4e00d428f8039007a339c4049341006a00e408e803b007e0084177800700fa189c28f803d19ce19ec74d879709e601260058d531a820d6c67f403f800e01f400586b10d5219dc4c19341040900f601d80350042001c00586b10d5219dc9a0821901a23a6c4d4403b807200d428f86270cf2064c279803b0dc2177a01dc03909e6001c00586790cee35046bb85f11ce233b42cb85af1996344c3e58d268073008400386790d621aa433b86af0072064c01d81610bc217d4170403b800e1abc138815d022100e601d8021006e339401c86ff123900ee0108037006a001c00586b10d5219dc03e80392682086474d8385130500e60108037000e19a435886a90d5e30b41704037800e19ec0b08132806b05dc3548554804300840bb4033800e19e433d95508043001c33c867b004235340198193006a104c2038d492aa2352a01ad57b0067001c0198d4f085e19a42774033801634dc026802180264d0401f84ba802719e433b85f50cee19e46134007800e004c00586790cee00cc2cb8021006e329c6968d1b2b06436c85686e3006a0fec6e085f51a8500d600586790cf6493403a80791a0e00d401c81471c9604d466b40378cee00840198597000e004c00586790d621abc01b821b1c96097442c801d03da00f4ac1803b1a4a0a34a7f873f215a1d6437182a506b201241fd8dc10bea35c201dc00b2b061abc3588679043621640f6801d04ba392c2cb86a90cf6195c029803b06b2015403a80790072051c09a8cd305c204c42a385ad19bd015637186eb215a1d6ca7f82a50516346201dc053032619dc32b86af00161ac433c821b10b207b400e82851c96165c02486e3215a53fc00295c10075014e33c867707f617d45df40498cf601d403c8039028e04d466c403d80421abc00586b10cf200dc10d885903da0a1433b80330b2e001c0098cb3194a195c32a94ff197232ec3a285f50b5a1e741fd805280770fec69485970076347caab86e30f26180c1f98d20807719ec2d895611a42348c8a981370f3a334c376913e804300ec896801303ee49cc02e8059006a19e410d825d0066001c33b8021007a32cc64d8cad0cae19549288465197232ec1d785ad195d00f6357847f0cf219ec01e8cc91ab2338c1ce83fb032a051201ec5970cae195401e8d5d1a3e357c2a385ad1aad00f62cb82110dc61b943c986f10c0649446668ccf0b5a3312010c00b1a7e329c6618d390042084201dc033000e002c01b803b014a350a01dc00b006e341c0038d1b03de329c01d80132b0634fc33b80330b2e19e42fa83fb249a1b8c856822d2ad216b47748d3a806f19dc00380330b2e004c00586790d621abc01e80491966329432b86552ace32e465d87450bea00dc2d6879d07f60a24029ccaf29ee180cae54049806619dc003803d0b2e004c00586790d621abcac180491a4a195c32a8d291a5617d401b85ad07f60a24690924d0dc61e4c8a986031a46558468f4049806619dc01e803b0b2e004c33c95670e7a42b437886e312160fec6e0805b0bea35c40a982111fb6357201ec597000e004c6518d031a22151c32b86551a1a34542d68d16806f00cc2cb86790cee17d41fd80370b9e001c009800b007a329c6838d1b2b060c3c92693170d061b8c43490ad274d00f62e785970caa00f46518d031a2e151c2d68d0c807b03cc33c8677262e030c7ff8ce7051e121c0d68073194a00ec0404037800e004c0058cb31a4a34fc68895830172559a019c0070026002c33c86770cf617b457b8cb91a8635c46949583051a19546be810107f6)))) (q (q (ReplayFast.packedGroup 6 0xee42ab8aea80cf019c3b580a701161fdc3e48219004e08d410983a126e2406a033c02702e2189425e845308f5011e4008785137a2ae457587c315722ab42ec8ae68057011c3b58235097a009c1e280a701161fdc8388037059a198c88480270c4a15e411a802b0f9208642be83a108fe468c054807300ce114c036407388a63f1c036c62529160c8c225811680cf029c04587fd0dba1fdc10c80270c4a114c1dc8a12808f1dac02c4037804e1a5401b806700da017c363804680df4d2c56b406da55200da034c24f04e9019e0538037004e01445468625012e022c3fe86dd156a01b480981791412064c31384b3036d00de053808b0fee2a4c01382190ffa18943e4937107421b741dc89ef0a3613845c64027814e022c3fb87d90f920864013883314ae18aca26869b28b5009e0338a7b006e029c10c808b0fee1f240138583074215fc2ad857901ae1ff436e8279099e189c25681b6804f17140338037014e15e401382ef098205fc536808b0fee41c453491090242210a013c579006e029c06b806701161fdc3b7806f14ae1714036817f14da29e4013806914d1009e01b80a700de17140bf90090af2009c06b406f8af200dc05380d70436019c04587f70f92086434a857f1e7e156c2f68691035e01bc00290090b5e4bbc53d406f814e15e434a821904363cfc2f6808b0fee1f242bf85610ab6160c75c80670ffa1b741698225018201bc78f873d0f4201cc313864b036e385c79d40738d2a5182037c08b0fee1f2475c82d3045d01a61698005154a274c1854067806e0534053821901161fdc35c85791362035c28d8697151501963418ff50efa1dc43298e5480c71a0c406880f10261dbc3b4878527a206e2006c67f001a506a007c0a7001e2a8a030c20b0071017619883790f45016e195901880b3048cade4001800217f200bc001002d0156000883680a70004508404f80022d42026c0010ff5012e0009034808f00048e14045800249fa01fc00128e9007e0008d88803b00049974019800240da009c0010d69004650e8a828007010c00882710086004402581930bc2011406780028023138c02180130022044a009c047002600440218209009a2452009d34d00950046025934d0086012c0c984e10b16162400884c50026006411b896f0b1216dc6fd8f710b6e16242c5800109c60dc41b1815f1f3a3f44765942b1e250066025804309c2162400885b7098a064c6f08fbd083e3efa009c04b002a55ac00884c5008613842c483bf0b0e162c00c869503261f543ed801305f200fa009d03f0b76127c74a40118002012c02184e10b120efc34a8013002a55ac3b3852920660be481f801080270004025804309c216241df85870b16064c1ac80130d8a07747088b39070602d44b98a15268213243b38107210607e40fa85e10cea40fc4a380d3081a223a00cc04b003a006400f83d317cd010e02580430ace050c19992a90469010e02583330086212419c88848087000402583330c42005411a83830199004602581930022010a026c1930a0213f449f811e8097029c024c04b00920622025c0490096003c4fe80470a2e2f3a025c049001e2512024c193009a012c02980a71432013c3fb907110be012482f893880a7029c025804d15c242d402a404fa0d2574a025c04b014e013c029804d00ab138c08e8fb71599013e02980a7009e01340c984fd09c604742db86970be5014e0258234809f035c0538afd00a601340278235014e2b340c984fd11b641a2029c04f014e2bb2027c001009a0cb402780a70b6e044410490e515dd01460009002809f18945a8404d814e2a3a024cb8720be2f1a008c011046a072c13880bf000601160b084e28023004402280bf0d2a0be400140459c06403c2b3861b16720232008c0bf0d2a005400182fb02c60b940088b38808722644fa840b0846376a020c00714a100fe000867520663c0c4f082c6800f186c0df8006807b03745de403b82de3f7201cd06110021e143fa8ffb0fee1dbc7248feb131641d488c8043034e0a5c07784950e71002e19a800b1fd5008683087f70ede3914010951a806f15e40c440359072466c12d403392fa03fa011c0011061008631380ac8027188c0da400f85a6029c55e800f12f2004c1698a01023a029c00784e30e29004e169800f014e2e62007c00f05a600542fb80a70d06004c010803300463acc9de88fd101a203c0de90710ede1da44288aed04ba00d47548e1f03722ac2011c023002500d634a82dd0aa612f4088820918ae4b3a019d3bf0047147c34a8af723c60b72010c0a71381004e19d82d3014e0054a0189c10a3e14749508ad8801f0cec004400d859a1d748388ffb0efe128c35d400b8cfe3ffc7f488630db618e4022825f0e6d00262ea8834800f537ca9d40018016002433c86b10d5219dc33d86af000204cc00386ff001d001e67d80068003002c0038669185a001c01081610002002c33c866b0cee0034a088af6801f2bdc011400b8cf219dc67782dd0026001c0058c97001b002435886a90d5e008a005c193001219e433b800b006633bc16e8d5d082235c2005c0010326002433c867719de48540078d65080a35c2004c6790cee182c0008d79001635040038009086e19546b74009800235e40058d410ca635da000c66909da001c01086af0d62002433c821b009e) (ReplayFast.packedGroup 6 0x54007821b025a04bc121868b00ae00042e784e100120e842f7873b02c240f404190231612074427684ef267a032ca2f891907b2394c002801f0a3e4cc444e800b132600340e480b7109a20aa004c00f048617bc00487ae801b29dc5358a7f070e29ea004c009001e090c2f7801500ae13840978001072a0d3c025816d26823c0c0069473113a1afa004c00f048617bc270812d025e1a2c36884ed03a24d04004801f08d653bc2874009801e090c2f781d1002a1a2c27684ef094a4d0472984e1069e2c24368869f0b9e086c00080190026007497788710022002471c4015825a04bc121811d001e1a2c02b86c1299e3a442708bd10b9e057c1d094530ab217bc2378fef065e007c43c8897281221d2009c243001e015c042846708de004c2878313065d00266c1800916d1004653b8a6b14d250f453d400f801e004434586890bc615940e886ab09c64e042c787ff00d500463458057001e1a242f185650d561ab427180bd0b1e05949ab400fa51e1a2c4ea400189c6000c27081a52682526c12284270001003602b81e68017114c12a850f0a1200b4a774009883e064a003c4230325001600b8054800700440068697000a000c3478011001a1384a9284e309ae4d04599925708ae15b401f801f135500160088c0b0019000e008800d002a549429380f7000a000c9478f908007003c001855d002a0024008800d0c62008400381930572006a003c00b066217449a084e12a4a0e841db8f03278615040dd87c70a3e12b43de85090aa2110c3569369007a001a010c01500060044004800f001a138c27083a10a8206ec28f84ad132e142a00dcc670006003c0c9803b0a3e407a005d29f0abd0026004851d0015005600886970019000e0018afa8023000c429400f80062772006c0030c6d002e0018c6e8013000c533400780062c02002c031005e1432001c0050006145c4e44005800614d411a80050012000c00386210cfe1a543b583cd0326413427284fd0daa26c2004c2470005001e01389c1000b145c001c005000e000c04587f720e200240058a8d137e02645578121220a07140aa400b8b52000a004c08f000500160038005269a0014004800b0a3a2a22005c1110412000c04587f720e20df41684009800616a44df40058012001c001808b0fea3fec3fe86dd043200144db89c9108219fc1e58621001a2714964940f13964ec419884ad053e002c5fb400d800e00144d883cb0c42000c0c6800d011226ba002c3cb000a146c00386210012000c04587f51ff61ff436e8219111a2bac573867f2592503c4e593b1066212b414f8b4b0017147c61b802322ee22040584005800e1884004800304320634006820900160012006c5672ad6028404f89d7012a059c026400b800e000c04587f720e2082404482d1024e29ca004c00700060ca40bf92d10692002408c83ca8013001c0018695001213d412b81db0d8a2dd400983810b16006c272400981161fdc83886950c4223343b583cd256e2a347c9904c800f000c04587f51ff61fdc3ec8027151e27040038afd00122ac40bf92d10c7e2be2004c08b0fee41c401394ad22120df45714007804e270454780030116200455e80071562180457e4007804e0044001808b0fea3fec3fb87d90d2a0af40128afd0cfe063457c805d259100165428a97012229a2001c00d000600240058005001e2a0454b8a6915060ad4a6b816b15222a4c2b280070c3600842e7935f150d003e00287550056003c3b580148057064c02185e104120b2c872876522162a9a00ac8d116624fd42db805928350016013869500090036001800b2b3601440084009801a000c0138009065201440088623009d00460138b0a801b000c013869500160034002c049151e2a8c06b8b310ed60012006c329119a00341de800f801a24ec01983ca801b2a244dd8a9d0066146c56a400b804e0026546802b15d900165718a2503a9000e0078035000626c44d981e3101e27240c780711fda20044a840038006003c00a869505f2001454b8aa700661c8a002c5f7004e001454081c3153216dc005400584ba009c2fb95a1067600240068a91000e00143eb80111fda3ffc03185cf02122a0a008c62700ca0042006c33b0566078c0068781052500ae55080330469000e01b8015001e00ac4d9851b153e4a3c001402b8d0600e453489b11dc6159c0154039806600e45a5818f15d500e6159803914fe26bc19d8127001900e6151818f0aad00de0078035950a2a6c01a8193008617843994035802a027c10490e500821642015c97d0286082409e40298c3e4062013c0a700b6029c0138111041208640138c6113c5009e0538027005201b401b80a701161fdc10c80270af200ac104875f074201a49b580ab043d00ae0298027008e00d402385f7006e00ac0c980a701161fdc10c802704ba00e41d4851b0ebe27244db883b00c226d201ccab9155a00dc053808b0fee41c410c802704ba44141058aeb110e00e202dc029004d014e0138029014d011e013805101d100ae015876b006e029c04587f720e21f2410c80270c4a019c04980ab00e617dc03a820900b6114c2b18e252542014c183855b00ee011c2be851b09be44244da407785de066a02dc0270c4a0944095805a80eb029c10c8c61006d01ce3b5806d814e022c3fe86dd0fee086401386252036)) (q (ReplayFast.packedGroup 2 0x263458057001e0014003806f07ea394c02f8243008a0074014850f22b213843128c8d050d001e121868b000e514ca5240078486003c5e8400580ae0aac007821b025a04bc121868b00ae000400a800510061a840b086ab09da13bc27086d1094a0e549a191d7003e0d4444e88711e8a36e40038f42800b) (q (ReplayFast.packedGroup 1 0x8d400184e300021a2c00284ef0486003c02b952505ee200c2f785a701f1001600387af00ae003c002800700de04b4097868b07ea13b400482731429) (ReplayFast.packedGroup 0 0x474e80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34198 : (runProg 6 (evenMask 217) (s34198,get4 s34198 0) p34198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h75 h78 h84 h87 h90 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4964 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6884 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R (R Z4145 u20 20) u84 84),Z189,Z189⟩,⟨Z1124,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1124,Z1124⟩,⟨Z1977,(R Z5782 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7118 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4494,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,(R (R Z5188 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2262,Z6342,Z2262,Z2262⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z644 109),Z4809,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1654,(R Z5368 u90 90),Z1654,Z1654⟩,⟨(R Z2584 u58 58),(R Z6714 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,Z7687,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3976 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4985 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨(R u126 Z2815 126),Z6900,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,(R (R Z4176 u20 20) u84 84),Z269,Z269⟩,⟨(R u56 Z1191 56),(R (R Z5095 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2018 71),Z5970,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u108 108),(R (R Z7198 u75 75) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z452,Z4659,Z452,Z452⟩,⟨(R Z1496 u125 125),Z5222,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2423 u43 43) u45 45),Z6422,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3446,Z7503,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4867 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨Z2634,(R Z6759 u75 75),Z2634,Z2634⟩,⟨Z3663,(R Z7728 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5008 u78 78),Z1023,Z1023⟩,⟨(R Z1869 u108 108),(R Z5692 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2851,(R Z6978 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z312 7),(R Z4271 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),(R (R Z5125 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z6054,Z2071,Z2071⟩,⟨(R u126 Z3302 126),(R Z7258 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4745 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1572,(R Z5297 u127 127),Z1572,Z1572⟩,⟨(R u46 Z2467 46),(R Z6518 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3503,Z7532,Z3503,Z3503⟩⟩,⟨⟨Z770,(R (R (R Z4915 u20 20) u78 78) u84 84),Z770,Z770⟩,⟨Z1749,Z5458,Z1749,Z1749⟩,⟨Z2659,Z6813,Z2659,Z2659⟩,⟨Z3757,(R Z7766 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4083 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5049 u78 78),Z1079,Z1079⟩,⟨Z1931,Z5734,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7032 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R Z5150 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z6146,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3341,Z7325,Z3341,Z3341⟩⟩,⟨⟨Z586,(R (R Z4766 u20 20) u84 84),Z586,Z586⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6634,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,(R (R Z7593 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4940 u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1765,Z5514,Z1765,Z1765⟩,⟨(R u56 Z2683 56),(R Z6846 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3818,Z7821,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z4968 u78 78),Z864,Z864⟩,⟨Z1825,Z5596,Z1825,Z1825⟩,⟨Z2755,Z6888,Z2755,Z2755⟩⟩,⟨⟨Z194,(R (R Z4150 u20 20) u84 84),Z194,Z194⟩,⟨Z1128,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z5846 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7126,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,Z4530,Z386,Z386⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5195 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6362 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3415,(R (R Z7449 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u46 Z656 46),Z4831,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1658,(R Z5377 u90 90),Z1658,Z1658⟩,⟨Z2602,(R Z6721 u28 28),Z2602,Z2602⟩,⟨Z3632,(R Z7691 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z4990 u78 78) u127 127),Z935,Z935⟩,⟨Z1848,Z5659,Z1848,Z1848⟩,⟨(R u56 Z2826 56),Z6925,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z289,(R (R (R Z4186 u20 20) u84 84) u127 127),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5102 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),(R Z5990 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7208 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,Z4679,Z462,Z462⟩,⟨(R u126 Z1530 126),Z5237,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2429 109),Z6442,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3469,(R Z7508 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),Z4889,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5436,Z1726,Z1726⟩,⟨Z2643,Z6772,Z2643,Z2643⟩,⟨Z3690,(R Z7740 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4058 u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5015 u78 78),Z1047,Z1047⟩,⟨(R Z1897 u45 45),(R Z5697 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6988 u108 108),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4290 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1296,(R (R Z5131 u20 20) u84 84),Z1296,Z1296⟩,⟨(R Z2079 u120 120),Z6082,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3317,(R (R Z7283 u75 75) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z547,(R (R Z4751 u20 20) u84 84),Z547,Z547⟩,⟨Z1580,(R Z5314 u90 90),Z1580,Z1580⟩,⟨Z2488,(R Z6538 u28 28),Z2488,Z2488⟩,⟨Z3519,(R Z7548 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z778,(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),Z778,Z778⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨Z2663,(R Z6825 u108 108),Z2663,Z2663⟩,⟨Z3776,Z7777,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4114 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,Z5739,Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R (R Z7049 u75 75) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4371,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u75 75),(R (R Z5155 u20 20) u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6162,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3355,Z7346,Z3355,Z3355⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4777,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1638,(R Z5347 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6654,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7613,Z3575,Z3575⟩⟩,⟨⟨Z809,(R (R Z4946 u78 78) u90 90),Z809,Z809⟩,⟨(R Z1789 u43 43),Z5530,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2706,Z6858,Z2706,Z2706⟩,⟨Z3828,(R Z7828 u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4974 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1829,Z5613,Z1829,Z1829⟩,⟨(R Z2766 u125 125),Z6892,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4163 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z5859 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7153,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4547,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1476,(R (R Z5207 u90 90) u127 127),Z1476,Z1476⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6382,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3424,Z7472,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z665 46),Z4842,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1668 1),(R Z5398 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6733,Z2610,Z2610⟩,⟨Z3641,Z7698,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z4996 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1856,Z5667,Z1856,Z1856⟩,⟨(R u56 Z2830 56),Z6939,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z296,Z4215,Z296,Z296⟩,⟨Z1235,(R (R Z5109 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u56 Z2042 56),Z6006,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3206 126),(R Z7241 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4719 u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6466,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,⟨Z3475,Z7515,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1736,Z5444,Z1736,Z1736⟩,⟨Z2647,(R Z6789 u108 108),Z2647,Z2647⟩,⟨Z3725,(R (R Z7750 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R Z5036 u78 78),Z1058,Z1058⟩,⟨Z1903,Z5703,Z1903,Z1903⟩,⟨(R u56 Z2884 56),(R Z6999 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4308 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5136 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2105 u43 43) u45 45),Z6114,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,⟨Z3322,Z7295,Z3322,Z3322⟩⟩,⟨⟨Z553,(R (R Z4755 u20 20) u84 84),Z553,Z553⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5320 u90 90),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6582,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3528,(R Z7578 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z783,(R Z4925 u78 78),Z783,Z783⟩,⟨Z1757,Z5492,Z1757,Z1757⟩,⟨(R u56 Z2667 56),(R Z6835 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3784,Z7789,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4120 u78 78) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1106,(R (R Z5062 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1963,Z5768,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7075,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4421,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,(R (R Z5174 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u107 (R (R Z2241 u75 75) u105 105) 107),(R Z6214 u75 75),(R u107 (R (R Z2241 u75 75) u105 105) 107),(R u107 (R (R Z2241 u75 75) u105 105) 107)⟩,⟨Z3373,(R Z7360 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4793 u90 90),Z599,Z599⟩,⟨Z1643,(R Z5356 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6682,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7625,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1796 107),Z5546,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2716 u84 84),(R Z6865 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3835,(R Z7844 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3903 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4979 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z5634,Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5088 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z5871 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7181 u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5212,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6402,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨Z705,Z4853,Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z6753 u75 75),Z2619,Z2619⟩,⟨Z3647,Z7716,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5001 u78 78) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1865 u108 108),Z5687,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2834 56),(R Z6955 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4255 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R (R Z5117 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,Z6022,Z2058,Z2058⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7250 u28 28) u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4737 u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1559,Z5270,Z1559,Z1559⟩,⟨(R u46 Z2458 46),Z6502,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3495,(R Z7522 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5452,Z1741,Z1741⟩,⟨Z2655,Z6797,Z2655,Z2655⟩,⟨Z3750,(R Z7757 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4075 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u87 87),(R Z5042 u78 78),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7017,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4323,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5142 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2147 46),(R Z6130 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3328,Z7313,Z3328,Z3328⟩⟩,⟨⟨Z561,(R (R Z4761 u20 20) u84 84),Z561,Z561⟩,⟨Z1606,(R Z5328 u90 90),Z1606,Z1606⟩,⟨(R (R Z2506 u108 108) u110 110),Z6610,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z801,(R (R Z4936 u78 78) u127 127),Z801,Z801⟩,⟨Z1761,Z5499,Z1761,Z1761⟩,⟨Z2674,(R Z6840 u28 28),Z2674,Z2674⟩,⟨Z3803,Z7801,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1115,(R (R Z5068 u20 20) u84 84),Z1115,Z1115⟩,⟨(R Z1972 u110 110),Z5777,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4455,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5179 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2257,Z6286,Z2257,Z2257⟩,⟨Z3382,(R Z7393 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z623 u45 45),Z4802,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1650,(R (R Z5362 u90 90) u127 127),Z1650,Z1650⟩,⟨Z2560,(R Z6698 u108 108),Z2560,Z2560⟩,⟨Z3611,(R Z7650 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R Z4956 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5567,Z1814,Z1814⟩,⟨Z2735,(R Z6874 u108 108),Z2735,Z2735⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4965 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨Z2746,Z6885,Z2746,Z2746⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4146 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R Z5785 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7120,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4506,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1461,Z1461⟩,⟨(R Z2264 u43 43),Z6350,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),Z4819,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1655,(R (R Z5372 u90 90) u127 127),Z1655,Z1655⟩,⟨(R (R Z2586 u54 54) u58 58),Z6717,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3617,(R Z7688 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4986 u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6910 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,(R (R Z4182 u20 20) u84 84),Z270,Z270⟩,⟨(R u56 Z1197 56),(R (R Z5096 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2019 71),Z5974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u108 108),(R Z7200 u75 75),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z453,Z4666,Z453,Z453⟩,⟨(R Z1497 u125 125),Z5225,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u45 45),Z6426,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3449,Z7505,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),Z4883,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z5429,Z1715,Z1715⟩,⟨Z2635,(R (R Z6760 u75 75) u108 108),Z2635,Z2635⟩,⟨Z3665,Z7732,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R Z5010 u78 78),Z1032,Z1032⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨Z2863,(R Z6982 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z314 7),(R Z4274 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z6058,Z2074,Z2074⟩,⟨(R u126 Z3303 126),(R Z7273 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4747 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨(R u46 Z2469 46),Z6526,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3505,(R Z7535 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z771,(R (R (R Z4916 u20 20) u78 78) u84 84),Z771,Z771⟩,⟨Z1750,Z5460,Z1750,Z1750⟩,⟨Z2660,(R Z6814 u108 108),Z2660,Z2660⟩,⟨Z3762,(R Z7768 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4084 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5050 u78 78) u127 127),Z1082,Z1082⟩,⟨(R u46 Z1933 46),Z5736,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2946 57),(R Z7038 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4355,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R (R Z5151 u20 20) u84 84),Z1378,Z1378⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),Z6150,(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨Z589,(R (R (R Z4767 u20 20) u84 84) u127 127),Z589,Z589⟩,⟨Z1633,(R Z5342 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2518 57),(R Z6638 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7594 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4941 u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1771,Z5519,Z1771,Z1771⟩,⟨Z2694,Z6849,Z2694,Z2694⟩,⟨Z3823,(R Z7823 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,(R Z4969 u78 78),Z873,Z873⟩,⟨Z1826,Z5598,Z1826,Z1826⟩,⟨Z2758,Z6889,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5852 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7135 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z387,Z4534,Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5196 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6370,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3417,(R Z7451 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z657,(R Z4837 u127 127),Z657,Z657⟩,⟨Z1659,(R Z5380 u90 90),Z1659,Z1659⟩,⟨Z2605,Z6724,Z2605,Z2605⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z4991 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1850,Z5661,Z1850,Z1850⟩,⟨(R u56 Z2827 56),Z6926,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z292,(R (R (R Z4187 u20 20) u84 84) u127 127),Z292,Z292⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5104 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2024,Z5994,Z2024,Z2024⟩,⟨(R u126 Z3201 126),(R Z7216 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z464,(R Z4691 u127 127),Z464,Z464⟩,⟨(R u126 Z1535 126),Z5242,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2431 109),Z6446,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),Z4894,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨Z2644,Z6773,Z2644,Z2644⟩,⟨Z3691,(R (R Z7744 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4059 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5017 u78 78),Z1049,Z1049⟩,⟨(R u109 Z1899 109),Z5698,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z6994 u28 28),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4291 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5132 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z6086 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3318,(R Z7285 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z548,(R (R (R Z4752 u20 20) u84 84) u90 90),Z548,Z548⟩,⟨Z1582,(R Z5315 u90 90),Z1582,Z1582⟩,⟨Z2489,(R Z6542 u28 28),Z2489,Z2489⟩,⟨Z3521,(R Z7557 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z779,(R (R Z4921 u78 78) u90 90),Z779,Z779⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨Z2664,(R Z6829 u28 28),Z2664,Z2664⟩,⟨Z3778,(R Z7778 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4115 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5058 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7058 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u75 75),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R u107 (R (R Z2237 u75 75) u105 105) 107) u108 108),Z6166,(R (R u107 (R (R Z2237 u75 75) u105 105) 107) u108 108),(R (R u107 (R (R Z2237 u75 75) u105 105) 107) u108 108)⟩,⟨Z3357,Z7347,Z3357,Z3357⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4782,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1639,(R (R Z5351 u90 90) u127 127),Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z6666,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7614 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4947 u78 78) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1790 u43 43),Z5535,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2713 u120 120),(R Z6859 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3829,Z7830,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4975 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,(R Z5616 u127 127),Z1830,Z1830⟩,⟨(R Z2767 u125 125),Z6893,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4165 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7158,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4551 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,Z5208,Z1479,Z1479⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6386 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,Z7481,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z667 46),Z4843,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6734,Z2611,Z2611⟩,⟨Z3642,Z7705,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4997 u78 78),Z943,Z943⟩,⟨Z1857,Z5668,Z1857,Z1857⟩,⟨(R u56 Z2831 56),Z6947,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4229,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2047 56),Z6010,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3208 126),(R (R Z7244 u75 75) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4730 u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1554,Z5251,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z6478 u108 108),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,⟨Z3488,Z7517,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1737,Z5448,Z1737,Z1737⟩,⟨Z2649,Z6791,Z2649,Z2649⟩,⟨Z3727,(R Z7752 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4065 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R Z5038 u78 78),Z1067,Z1067⟩,⟨(R u109 Z1905 109),(R Z5704 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2885 56),Z7002,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4311 u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z555,(R (R Z4756 u20 20) u84 84),Z555,Z555⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5322 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6586 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3531,Z7581,Z3531,Z3531⟩⟩,⟨⟨Z790,(R Z4930 u78 78),Z790,Z790⟩,⟨Z1758,(R Z5493 u127 127),Z1758,Z1758⟩,⟨Z2668,Z6837,Z2668,Z2668⟩,⟨Z3787,Z7798,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4123 u20 20) u84 84),Z163,Z163⟩,⟨Z1108,(R (R Z5063 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1966,Z5772,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z7078 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4427,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1430,(R (R Z5176 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2253,(R (R Z6218 u75 75) u108 108),Z2253,Z2253⟩,⟨Z3375,Z7370,Z3375,Z3375⟩⟩,⟨⟨Z602,(R Z4797 u90 90),Z602,Z602⟩,⟨Z1644,(R Z5357 u90 90),Z1644,Z1644⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7627 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z4953 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1799 107),Z5547,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6867,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3854,(R Z7849 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4980 u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨(R u126 Z2803 126),(R Z6897 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,(R (R Z4171 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7182 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z436 u75 75) u105 105),Z4583,(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1487,Z5217,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6406,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4862,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R (R Z6754 u28 28) u75 75),Z2620,Z2620⟩,⟨Z3649,(R Z7723 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4049 u20 20) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5002 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u108 108),Z5688,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2836,(R Z6961 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R Z4259 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,Z6026,Z2061,Z2061⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7252 u28 28) u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4738 u78 78),Z499,Z499⟩,⟨Z1560,Z5272,Z1560,Z1560⟩,⟨Z2459,Z6506,Z2459,Z2459⟩,⟨Z3498,(R Z7525 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z4910 u20 20) u78 78) u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1743,(R Z5453 u127 127),Z1743,Z1743⟩,⟨Z2656,Z6807,Z2656,Z2656⟩,⟨Z3753,(R (R Z7759 u28 28) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4079 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R Z5043 u78 78),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7018 u108 108),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4324,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5144 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2149 46),Z6134,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩,⟨⟨Z564,(R (R Z4762 u20 20) u84 84),Z564,Z564⟩,⟨Z1614,(R Z5333 u90 90),Z1614,Z1614⟩,⟨Z2507,(R Z6614 u108 108),Z2507,Z2507⟩,⟨Z3550,(R Z7590 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z802,(R (R Z4937 u78 78) u90 90),Z802,Z802⟩,⟨Z1762,(R Z5502 u127 127),Z1762,Z1762⟩,⟨(R u56 Z2677 56),(R Z6841 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3805,(R Z7808 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4131 u20 20) u84 84),Z178,Z178⟩,⟨Z1116,(R (R Z5069 u20 20) u84 84),Z1116,Z1116⟩,⟨(R Z1974 u110 110),(R Z5778 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7091 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4469,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5181 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2258,Z6294,Z2258,Z2258⟩,⟨Z3384,Z7400,Z3384,Z3384⟩⟩,⟨⟨(R Z625 u45 45),Z4803,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1651,(R Z5363 u90 90),Z1651,Z1651⟩,⟨Z2576,Z6702,Z2576,Z2576⟩,⟨Z3613,Z7667,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R Z4959 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z6876,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4966 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5592,Z1823,Z1823⟩,⟨Z2748,Z6886,Z2748,Z2748⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4147 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1126,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z5842 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7121,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4515,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5193 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2266 u43 43),Z6354,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3412,(R Z7447 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z653,Z4827,Z653,Z653⟩,⟨Z1656,(R Z5375 u90 90),Z1656,Z1656⟩,⟨Z2589,Z6719,Z2589,Z2589⟩,⟨Z3619,(R Z7689 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4987 u78 78),Z917,Z917⟩,⟨Z1845,Z5656,Z1845,Z1845⟩,⟨(R u126 Z2818 126),Z6920,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z271,(R (R Z4183 u20 20) u84 84),Z271,Z271⟩,⟨(R Z1203 u20 20),(R (R Z5098 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z5978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3121 u108 108),(R Z7203 u75 75),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z456,Z4667,Z456,Z456⟩,⟨(R Z1498 u125 125),Z5231,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6430,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3454,Z7506,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),Z4887,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5430 u127 127),Z1723,Z1723⟩,⟨Z2640,(R Z6762 u75 75),Z2640,Z2640⟩,⟨Z3670,(R Z7735 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4055 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5011 u78 78) u127 127),Z1044,Z1044⟩,⟨(R Z1893 u45 45),Z5694,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6983,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R Z5127 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),Z6074,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z7274 u75 75) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4749 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,(R Z5306 u127 127),Z1578,Z1578⟩,⟨Z2472,Z6530,Z2472,Z2472⟩,⟨Z3506,Z7537,Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R (R Z4917 u20 20) u78 78) u84 84),Z774,Z774⟩,⟨Z1751,Z5466,Z1751,Z1751⟩,⟨Z2661,Z6818,Z2661,Z2661⟩,⟨Z3763,Z7769,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5053 u78 78) u127 127),Z1088,Z1088⟩,⟨Z1937,(R Z5737 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7039 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,(R (R Z5152 u20 20) u84 84),Z1385,Z1385⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6154 u108 108),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z593 u75 75),Z4772,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1635,(R Z5345 u90 90),Z1635,Z1635⟩,⟨(R u121 Z2535 121),Z6646,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7595 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4942 u78 78) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1787 u43 43),Z5522,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2695,(R Z6852 u108 108),Z2695,Z2695⟩,⟨Z3826,Z7825,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z881,(R Z4972 u78 78),Z881,Z881⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨Z2761,Z6890,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4152 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7147,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4539,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1473 u61 61),(R Z5197 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6374,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3420,Z7456,Z3420,Z3420⟩⟩,⟨⟨(R u46 Z659 46),Z4838,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1663 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z6727 u108 108),Z2607,Z2607⟩,⟨Z3635,(R (R Z7693 u28 28) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z4992 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,Z5665,Z1851,Z1851⟩,⟨(R u56 Z2828 56),(R Z6928 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4191 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5105 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z470,Z4702,Z470,Z470⟩,⟨(R u126 Z1541 126),(R Z5246 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),Z6450,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R Z4897 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5442 u127 127),Z1734,Z1734⟩,⟨Z2645,(R Z6775 u108 108),Z2645,Z2645⟩,⟨Z3696,(R Z7746 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4060 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5019 u78 78),Z1054,Z1054⟩,⟨Z1900,Z5700,Z1900,Z1900⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6996 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4294 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5133 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z6094,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3319,(R (R Z7287 u75 75) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z550,(R (R Z4753 u20 20) u84 84),Z550,Z550⟩,⟨Z1591,(R Z5316 u90 90),Z1591,Z1591⟩,⟨Z2490,(R Z6550 u28 28),Z2490,Z2490⟩,⟨Z3524,(R Z7561 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z780,(R Z4922 u78 78),Z780,Z780⟩,⟨Z1755,(R Z5472 u127 127),Z1755,Z1755⟩,⟨Z2665,Z6832,Z2665,Z2665⟩,⟨Z3780,Z7780,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4116 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5059 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z7062,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4399,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u75 75),(R (R Z5172 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R u107 (R (R Z2238 u75 75) u105 105) 107) u108 108),(R Z6174 u75 75),(R (R u107 (R (R Z2238 u75 75) u105 105) 107) u108 108),(R (R u107 (R (R Z2238 u75 75) u105 105) 107) u108 108)⟩,⟨Z3359,(R Z7355 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4783 u127 127),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1640,(R Z5352 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z6670,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z7616,Z3589,Z3589⟩⟩,⟨⟨Z811,(R (R Z4950 u78 78) u90 90),Z811,Z811⟩,⟨(R Z1791 u43 43),Z5536,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6863,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3830,(R Z7837 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3895,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z4977 u78 78),Z897,Z897⟩,⟨Z1831,Z5632,Z1831,Z1831⟩,⟨(R Z2769 u125 125),Z6894,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4167 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5865 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7165,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1481,Z5209,Z1481,Z1481⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6394,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,(R Z7484 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z670 46),Z4845,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1689 65),(R (R Z5402 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,(R Z6744 u108 108),Z2612,Z2612⟩,⟨Z3644,Z7713,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4022,Z35,Z35⟩,⟨Z958,(R Z4998 u78 78),Z958,Z958⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨(R u56 Z2832 56),Z6950,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4231,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5115 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z6014 u108 108),Z2052,Z2052⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7246 u75 75),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4733 u20 20) u78 78) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1557,Z5254,Z1557,Z1557⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨Z3489,(R Z7518 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,Z5449,Z1738,Z1738⟩,⟨Z2651,Z6794,Z2651,Z2651⟩,⟨Z3729,(R Z7753 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4067 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u87 87),(R Z5040 u78 78),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u109 Z1911 109),(R Z5707 u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u56 Z2888 56),Z7009,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4315,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z5138 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u46 Z2141 46),Z6122,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨Z557,(R (R Z4757 u20 20) u84 84),Z557,Z557⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5326 u90 90) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6594,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3545,Z7587,Z3545,Z3545⟩⟩,⟨⟨Z791,(R Z4932 u78 78),Z791,Z791⟩,⟨Z1759,Z5495,Z1759,Z1759⟩,⟨(R u56 Z2671 56),Z6838,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3789,(R Z7799 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4124 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1110,(R (R Z5066 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1969,(R Z5773 u127 127),Z1969,Z1969⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),Z7084,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4441,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1439,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1439,Z1439⟩,⟨Z2254,(R Z6226 u75 75),Z2254,Z2254⟩,⟨Z3376,Z7377,Z3376,Z3376⟩⟩,⟨⟨Z620,(R (R Z4798 u90 90) u127 127),Z620,Z620⟩,⟨Z1646,(R Z5358 u90 90),Z1646,Z1646⟩,⟨(R u121 Z2551 121),(R Z6690 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4954 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R Z5550 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6868,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z4981 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R Z5637 u127 127),Z1835,Z1835⟩,⟨(R u126 Z2806 126),Z6898,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z267,(R (R Z4172 u20 20) u84 84),Z267,Z267⟩,⟨(R u7 Z1149 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z5958,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7192 u28 28) u75 75),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4584,Z440,Z440⟩,⟨Z1490,Z5218,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6410 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,Z7494,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4864,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5419,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6756 u75 75),Z2623,Z2623⟩,⟨Z3651,Z7725,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4050 u20 20) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5005 u78 78),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1867,Z5689,Z1867,Z1867⟩,⟨Z2839,Z6964,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),(R Z4263 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),(R (R Z5121 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7253 u28 28) u75 75) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4739 u78 78),Z514,Z514⟩,⟨Z1563,Z5275,Z1563,Z1563⟩,⟨Z2461,Z6510,Z2461,Z2461⟩,⟨Z3500,(R (R Z7527 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R (R Z4911 u20 20) u78 78) u84 84),Z758,Z758⟩,⟨Z1744,Z5454,Z1744,Z1744⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩,⟨Z3754,(R Z7761 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4081 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5046 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1925,(R Z5716 u127 127),Z1925,Z1925⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7019,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4327,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1369,(R (R Z5146 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨Z3335,Z7320,Z3335,Z3335⟩⟩,⟨⟨Z583,(R (R Z4763 u20 20) u84 84),Z583,Z583⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5335 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6622,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7591 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z803,(R (R Z4938 u78 78) u90 90),Z803,Z803⟩,⟨Z1763,(R Z5505 u127 127),Z1763,Z1763⟩,⟨(R u56 Z2678 56),(R Z6843 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3806,(R Z7812 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4135 u20 20) u84 84),Z185,Z185⟩,⟨Z1118,(R (R Z5071 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5779,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),Z4470,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1445 u84 84),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2259,Z6306,Z2259,Z2259⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z638 109),Z4806,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1652,(R Z5366 u90 90),Z1652,Z1652⟩,⟨(R (R Z2581 u54 54) u58 58),Z6710,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3614,Z7668,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R Z4960 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z6877,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z4967 u78 78),Z859,Z859⟩,⟨Z1824,Z5594,Z1824,Z1824⟩,⟨Z2751,Z6887,Z2751,Z2751⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4149 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1127,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7123,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4527,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5194 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2336 109),Z6358,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z654,Z4828,Z654,Z654⟩,⟨Z1657,(R Z5376 u90 90),Z1657,Z1657⟩,⟨Z2596,Z6720,Z2596,Z2596⟩,⟨Z3620,(R Z7690 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3980 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R Z4989 u78 78),Z928,Z928⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨Z2825,(R Z6922 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z272,(R (R Z4184 u20 20) u84 84),Z272,Z272⟩,⟨Z1222,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z5986,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3123 u108 108),(R Z7204 u75 75),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z459,(R Z4671 u127 127),Z459,Z459⟩,⟨(R Z1499 u125 125),(R Z5234 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6434 u108 108),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,⟨Z3458,Z7507,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R Z4888 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5433,Z1724,Z1724⟩,⟨Z2642,Z6767,Z2642,Z2642⟩,⟨Z3689,(R Z7736 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4057 u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5014 u78 78),Z1046,Z1046⟩,⟨Z1894,Z5696,Z1894,Z1894⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6985,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u90 90),(R (R Z5128 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2078,Z6078,Z2078,Z2078⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7276 u75 75),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4750 u78 78) u127 127),Z546,Z546⟩,⟨Z1579,(R Z5313 u90 90),Z1579,Z1579⟩,⟨(R Z2479 u64 64),(R Z6534 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3517,Z7547,Z3517,Z3517⟩⟩,⟨⟨Z777,(R (R (R Z4919 u20 20) u78 78) u84 84),Z777,Z777⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨Z2662,Z6822,Z2662,Z2662⟩,⟨Z3775,Z7776,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5056 u78 78) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,Z5738,Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7042 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4367 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R (R Z5153 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6158,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4774,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1637,(R Z5346 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6650,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4945 u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2700,Z6856,Z2700,Z2700⟩,⟨Z3827,(R Z7827 u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z4973 u78 78),Z882,Z882⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨Z2764,(R Z6891 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z5856 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7148 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4546,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,(R Z5206 u90 90),Z1475,Z1475⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6378,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3422,Z7460,Z3422,Z3422⟩⟩,⟨⟨Z663,Z4839,Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5397 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z6731 u75 75),Z2608,Z2608⟩,⟨Z3637,(R Z7695 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R Z4995 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1854,Z5666,Z1854,Z1854⟩,⟨(R u56 Z2829 56),(R Z6936 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4195,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5108 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2036 56),Z6002,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3204 126),(R Z7240 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z481,(R Z4708 u127 127),Z481,Z481⟩,⟨(R (R Z1547 u78 78) u90 90),Z5247,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2434 107),Z6462,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,Z7514,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2646,(R Z6783 u28 28),Z2646,Z2646⟩,⟨Z3706,(R Z7749 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4061 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R Z5020 u78 78) u127 127),Z1056,Z1056⟩,⟨(R u109 Z1902 109),(R Z5701 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2877 u87 87) u127 127),(R (R Z6997 u28 28) u108 108),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5134 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u120 120),Z6098,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3321,(R (R Z7288 u75 75) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z551,(R (R Z4754 u20 20) u84 84),Z551,Z551⟩,⟨(R Z1600 u87 87),(R Z5317 u90 90),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2500,(R Z6562 u28 28),Z2500,Z2500⟩,⟨Z3525,(R Z7568 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z782,(R Z4924 u78 78),Z782,Z782⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨Z2666,Z6834,Z2666,Z2666⟩,⟨Z3783,(R Z7787 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4119 u78 78) u127 127),Z141,Z141⟩,⟨Z1105,(R (R Z5060 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1962,(R Z5752 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z7072 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4419 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1426,(R (R Z5173 u20 20) u84 84),Z1426,Z1426⟩,⟨(R (R u107 (R (R Z2239 u75 75) u105 105) 107) u108 108),(R Z6178 u75 75),(R (R u107 (R (R Z2239 u75 75) u105 105) 107) u108 108),(R (R u107 (R (R Z2239 u75 75) u105 105) 107) u108 108)⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z598 u108 108),(R Z4784 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1642,(R Z5353 u90 90),Z1642,Z1642⟩,⟨(R u121 Z2547 121),(R Z6674 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7623 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),Z5544,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6864,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3833,(R Z7843 u108 108),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3898 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z4978 u78 78) u127 127),Z909,Z909⟩,⟨Z1832,Z5633,Z1832,Z1832⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4168 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5868 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7176 u75 75),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4575,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,Z5210,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6398,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,Z7489,Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),Z4852,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5403 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6749 u75 75),Z2613,Z2613⟩,⟨Z3645,(R Z7714 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5000 u78 78),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1863,(R Z5671 u127 127),Z1863,Z1863⟩,⟨(R u56 Z2833 56),Z6954,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4239,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R (R Z5116 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,Z6018,Z2057,Z2057⟩,⟨Z3231,(R Z7247 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4736 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1558,(R Z5257 u127 127),Z1558,Z1558⟩,⟨(R u46 Z2455 46),(R Z6494 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3491,Z7520,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z5450,Z1740,Z1740⟩,⟨Z2652,Z6795,Z2652,Z2652⟩,⟨Z3732,(R (R Z7755 u28 28) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u87 87),(R (R Z5041 u78 78) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u109 Z1914 109),Z5710,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u56 Z2897 56),Z7016,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4321,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5141 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2143 46),Z6126,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3327,Z7301,Z3327,Z3327⟩⟩,⟨⟨Z559,(R (R Z4758 u20 20) u84 84),Z559,Z559⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5327 u90 90),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2504 u110 110),Z6602,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3546,(R Z7588 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z794,(R Z4935 u78 78),Z794,Z794⟩,⟨Z1760,(R Z5498 u127 127),Z1760,Z1760⟩,⟨(R u56 Z2672 56),(R Z6839 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3801,Z7800,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,(R (R Z5067 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z5774,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7087,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4443,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2256,Z6266,Z2256,Z2256⟩,⟨Z3380,Z7378,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u45 45),Z4801,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1649,(R Z5361 u90 90),Z1649,Z1649⟩,⟨Z2556,(R Z6694 u108 108),Z2556,Z2556⟩,⟨Z3609,(R Z7639 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R Z4955 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),Z5566,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,(R Z6870 u108 108),Z2719,Z2719⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4984 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z6899,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z268,(R (R Z4175 u20 20) u84 84),Z268,Z268⟩,⟨Z1182,(R (R Z5092 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5962 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R Z7195 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z446,(R Z4587 u127 127),Z446,Z446⟩,⟨(R Z1495 u125 125),(R Z5221 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z4866,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5421,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6757 u75 75),Z2632,Z2632⟩,⟨Z3661,(R Z7727 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u87 87),(R Z5006 u78 78),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1868 u108 108),Z5691,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2840,Z6965,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z309 7),(R Z4266 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R (R Z5122 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,Z6046,Z2069,Z2069⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7255 u28 28) u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4744 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1566,(R Z5276 u127 127),Z1566,Z1566⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,⟨Z3501,(R Z7529 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z761,(R (R (R Z4914 u20 20) u78 78) u84 84),Z761,Z761⟩,⟨Z1746,Z5457,Z1746,Z1746⟩,⟨Z2658,Z6811,Z2658,Z2658⟩,⟨Z3756,(R (R Z7764 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4082 u78 78),Z88,Z88⟩,⟨Z1077,(R Z5047 u78 78),Z1077,Z1077⟩,⟨Z1928,Z5732,Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7031 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4346,Z334,Z334⟩,⟨Z1372,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1372,Z1372⟩,⟨(R u46 Z2154 46),Z6142,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z584,(R (R Z4764 u20 20) u84 84),Z584,Z584⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5339 u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7592 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z804,(R (R Z4939 u78 78) u90 90),Z804,Z804⟩,⟨Z1764,Z5511,Z1764,Z1764⟩,⟨Z2680,(R (R Z6844 u28 28) u108 108),Z2680,Z2680⟩,⟨Z3809,(R Z7819 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4139 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1123,Z1123⟩,⟨(R Z1976 u110 110),Z5781,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3019 57),Z7112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5185 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2261,(R Z6334 u108 108),Z2261,Z2261⟩,⟨Z3386,Z7435,Z3386,Z3386⟩⟩,⟨⟨(R u109 Z641 109),Z4807,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1653,(R Z5367 u90 90),Z1653,Z1653⟩,⟨(R (R Z2582 u54 54) u58 58),Z6713,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3615,Z7677,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z4962 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z5571 u127 127),Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6879 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34198 ok34198)
