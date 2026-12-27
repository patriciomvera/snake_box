import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 882796792335859750) (lf 57349)) (node (lf 8265006124671624741008) (lf 116561118134336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893181639) (lf 1144024264971190326) (lf 13893181639) (lf 13893181639)) (node (lf 140203773452495) (lf 891813890416492552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 79791760605864921497911300) (lf 9060139048) (lf 122052099637328) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 3624304680) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 1148553160883421374) (lf 882782498684698636) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1035922479140732972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 9371927890719907987540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 81369766690836) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462613) (lf 1116976278525526040) (lf 101715094462613) (lf 101715094462613)) (node (lf 9371810785588751483038) (lf 1026926274868150324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 828743704423596040) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211609) (lf 8191210140623480274976) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1204357) (lf 864774695634010119) (lf 855780692129726512) (lf 1204357)) (node (lf 8338730055520019054755) (lf 139651399532616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 1026943867054456886) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023603) (lf 891787498916200456) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 9329000488) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 126450682740776) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 954873079279550536) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 6051252713483388846100) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 10200973336) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 7822320301741961707564) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843413) (lf 8412724223781565628506) (lf 1843413) (lf 1843413)) (node (lf 3522869) (lf 6494019608349008805910) (lf 3522869) (lf 3522869))) (node (node (lf 10404368998033136959498) (lf 17046683688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115221553312) (lf 112157300195380) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007367) (lf 675614716265152520) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 828755800930730020) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 442375) (lf 909835988728627270) (lf 2483101701)) (node (lf 1026915284114751620) (lf 125358956118106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 9150449853951027707962) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114800375) (lf 7305577262904345001996) (lf 17114800375) (lf 17114800375))) (node (node (lf 139275) (lf 116557292929078) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 1026932871938015272) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 1144024264971468872) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178773) (lf 7453223277486374420500) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235077) (lf 837753097467265048) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 9371900847131911159852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 9150621011627589025888) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522881) (lf 6125039693076896153626) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 12482723892) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1035951066443415604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040037) (lf 828752500516749320) (lf 2040037) (lf 2040037)) (node (lf 3441003) (lf 101166076330020) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 14630871130) (lf 999903577189777470) (lf 13221798021)) (node (lf 126455045701766) (lf 139653412798566) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980293) (lf 7822320312737077985344) (lf 13758980293) (lf 13758980293)) (node (lf 1007725) (lf 7453223273088327909388) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 123152416636968) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830006422) (lf 1008918473831350348) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326235) (lf 855785094202769428) (lf 3326235) (lf 3326235))) (node (node (lf 10671546515) (lf 7822284261949826400280) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 9372062976718496792620) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738332016672) (lf 12349038680) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244363) (lf 828753601639006240) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293657) (lf 14227767350) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 1026922976333217846) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742765) (lf 6494019600652427411464) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 8781415882289246978086) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 828759099868315690) (lf 548869)) (node (lf 2885984291) (lf 126456722931776) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 112157300195382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007735) (lf 999900281473581064) (lf 1007735) (lf 1007735))) (node (node (lf 684626317392527492) (lf 112159246352424) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837764100167843978) (lf 112155286732840) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 9150611986836148224064) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 76971720179724) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 1117015862219309152) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 900814488306368556) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388194831515674) (lf 9150593983432754987092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326251) (lf 7010456384819777716246) (lf 3326251) (lf 3326251))) (node (node (lf 88520954912905) (lf 442408) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356162593) (lf 918844280247222324) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 7453151213295266594824) (lf 15369789605) (lf 15369789605)) (node (lf 3359067) (lf 8191237162221244547104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 891809488611885104) (lf 1335431)) (node (lf 29140078370853) (lf 126457528238156) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 1144037459110920246) (lf 13490495625) (lf 13490495625)) (node (lf 135255098540210) (lf 999873890375893000) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9887797105876965343236) (lf 109960223064116) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96768634470564) (lf 102261695397928) (lf 96768634470564) (lf 96768634470564)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 7010483405318030360596) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 9150485875051465343020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 9150612001129799385178) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 792716003158392854) (lf 3473719) (lf 3473719))) (node (node (lf 120409073868947) (lf 105564659515436) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570601027) (lf 1026937269984591924) (lf 5570601027) (lf 5570601027)) (node (lf 16040911015) (lf 693629114774667272) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 765702102512386084) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 111063023157322) (lf 4630618117)) (node (lf 1368103) (lf 139652607492186) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 918836585679126586) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 8191020978444014092300) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 125351036895243) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 1026937269984591912) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8412670172889455689804) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 6494001592850987663380) (lf 3162391) (lf 3162391))) (node (node (lf 954846693886673028) (lf 7379472332187444281368) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 9371927868729675431980) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 9150621013826612281444) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227973) (lf 7453250302382673575962) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 14227767348) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1035953265466703924) (lf 46734412161093) (lf 46734412161093)) (node (lf 136354878750920) (lf 7453223270889304653832) (lf 136354878750920) (lf 136354878750920)) (node (lf 3211631) (lf 7305793448880598712356) (lf 3211631) (lf 3211631)))) (node (node (node (lf 319495) (lf 15435874315) (lf 909834882237677636) (lf 319495)) (node (lf 22542605918217) (lf 94561490010152) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 918839884214009920) (lf 112713499443340) (lf 112713499443340)) (node (lf 14093884496544902529118) (lf 7453232280287582666764) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433759) (lf 109960491778120) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1117019159478976552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332377) (lf 1026932872340865100) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 101165002588180) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 900803495471939608) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 119852807667764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 6493884492663606050824) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 7231916398394055458848) (lf 3490125) (lf 3490125))) (node (node (lf 87046201075363972919787536) (lf 15435874358) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167502018) (lf 981890277923356726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 7453250292487068925960) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 792724799788285990) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 9060024331) (lf 882798991359115306) (lf 286731)) (node (lf 11476967587) (lf 112163608428616) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1008922871206674486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007715) (lf 855758701360300040) (lf 1007715) (lf 1007715))) (node (node (lf 900803498022609030) (lf 119855827861544) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 125351036878888) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 9372062987713613070400) (lf 53331750395977) (lf 53331750395977)) (node (lf 3350935) (lf 6124994653782087483412) (lf 3350935) (lf 3350935))) (node (node (lf 11879587985) (lf 1117018061242564708) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1026915279751790636) (lf 12550824083) (lf 12550824083)) (node (lf 14698504347) (lf 9150611997831264501844) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 7305631311597431685142) (lf 3211569) (lf 3211569))) (node (node (lf 6789122479188201341064) (lf 13690830888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389105) (lf 1035937872303685684) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 6272640672762163413028) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1143997877296545816) (lf 909831590682116158) (lf 1597579)) (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 1144039658134208566) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 5903624713299868942348) (lf 958517) (lf 958517))) (node (node (lf 112709673787525) (lf 119852807651339) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634421388) (lf 105560230330408) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 1008916274808094792) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 8191075026037589147668) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 918828889097732140) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 9371981937213971415130) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 8191210135125922136086) (lf 3440955) (lf 3440955))) (node (node (lf 981886983751221386) (lf 119858310889516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 1144030862041055284) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 828750301493461000) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 7453277329477995986980) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 12885426187) (lf 122058139484248) (lf 10000343173)) (node (lf 56628540137507) (lf 136354475212896) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 9150566947541339553850) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 6493929530858903093260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81605370723245044590002182) (lf 918836587893719098) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1144030862041055272) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 9371900864724097204300) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 9150359763266782461976) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155389082) (lf 9150593961442522431532) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 9372063007504822370404) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 891797394520850458) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 15435874356) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 126450951569460) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 8781388844198808289288) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8781532974780047196196) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 16644104312) (lf 999906875724726340) (lf 1368199)) (node (lf 1333088032240467976) (lf 954857684640038952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388959) (lf 792710506137124876) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1187857) (lf 1117004865827602439) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 94561624293420) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 9150621000632472748108) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346057) (lf 8265096191712208519192) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117051) (lf 7113982004) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 630578719991365640) (lf 15504023779) (lf 15504023779)) (node (lf 3260753) (lf 855785095008075808) (lf 3260753) (lf 3260753))) (node (node (lf 106113677861009) (lf 105565599039546) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1116998268757737526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291535) (lf 7010555456314998652936) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 10201686040) (lf 101166881570864) (lf 548899)) (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1117009263874179126) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 882780299124572168) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 126452897726504) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 116553870131240) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292496) (lf 9150503904843137646664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703188) (lf 8412553061706957799468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999919527894007962) (lf 9371981933915436531796) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 828752501456273430) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278472) (lf 15301640232) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115624272048) (lf 954875276826345524) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 6493929528659879837704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 891820490707484740) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 14227947604) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1144050653250650166) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 918813498284261508) (lf 126452897726516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 1008916274136809512) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 828752501322055700) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 8486529217773582450784) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 11543593004) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 119853881704500) (lf 14161600707) (lf 14161600707)) (node (lf 15504023753) (lf 720650713075810312) (lf 15504023753) (lf 15504023753)) (node (lf 3457383) (lf 882806693040783396) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 882809986475393086) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 136354743648356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386436) (lf 9150611983537613340730) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1040507) (lf 7453178237092054122508) (lf 1040507) (lf 1040507))) (node (node (lf 1433745) (lf 918844280247222279) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 135254830104774) (lf 981896876067078220) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195163) (lf 8191102047635353419796) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856673923078) (lf 1026904284635496472) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356244535) (lf 9371972904725949218860) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 101165808132128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 7231862355198526914592) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 12482723894) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 1144050653250650164) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288167125515646877738) (lf 7305658325498614562824) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 8191264186018032074788) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40134925950981) (lf 17046683659) (lf 8191264204709729747014) (lf 40134925950981)) (node (lf 90067113590792198824411146) (lf 1035922479140667432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9371900858127027437632) (lf 7449731147) (lf 7449731147)) (node (lf 140204243271902) (lf 909828289194442764) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5435957261) (lf 1035944471588290644) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 954857684640104492) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691792317210304249880) (lf 8412697198885266473044) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326247) (lf 8191237155624174780436) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 9371900836136794882072) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866527) (lf 102261695397940) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 101165807829024) (lf 3473749) (lf 3473749))) (node (node (lf 864779649745617040) (lf 126456320278586) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 98531217785703672605851654) (lf 1008916274136809526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 792708306576998408) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 1071957877524906022) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 891803991053746214) (lf 90117)) (node (lf 1008911880453030032) (lf 119859653066816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503794375) (lf 954875276826345526) (lf 15503794375) (lf 15503794375)) (node (lf 1144045712428351662) (lf 909828288926007304) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 79791760605869320014209030) (lf 3624206347) (lf 130849266401360) (lf 79791760605869320014209030)) (node (lf 6862972516324592599178) (lf 102258474123304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 9371954901322555981888) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 891789697402585100) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 1026943869403299936) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 94565113954348) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 8412724220483030745172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195179) (lf 999880487445594132) (lf 3195179) (lf 3195179))) (node (node (lf 88520954929289) (lf 9372062965723380514840) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019871287591070) (lf 1035933474257109044) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 107598678076771388835266596) (lf 7010429355525432049672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227993) (lf 7305793446681575456800) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335429) (lf 900803497418096664) (lf 7305793455477668479024) (lf 1335429)) (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1035951066443415606) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 909801896888844296) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 136348502523944) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 7113981992) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 9150539933640156676168) (lf 5704933443) (lf 5704933443)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 10200989720) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 8265042159511796252716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843405) (lf 1008926170412744794) (lf 1843405) (lf 1843405)) (node (lf 3359031) (lf 7453250300183650320406) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 11543150636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 675614716802023432) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 1105974) (lf 108863999836230) (lf 4630585349)) (node (lf 125355399856260) (lf 126458467762266) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300426) (lf 9150485882748046737466) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040055) (lf 7453151215494289850380) (lf 2040055) (lf 2040055))) (node (node (lf 139271) (lf 119852807667723) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 112157300195368) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 9372062992111659581512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195157) (lf 738671708118220820) (lf 3195157) (lf 3195157))) (node (node (lf 83572884127876) (lf 1026904284635398168) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 8412697176895033917484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 1117015860944126048) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 6125057707475405668378) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 12885426228) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 123152416636980) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 7010501413119470108680) (lf 1876169) (lf 1876169)) (node (lf 3457387) (lf 999900283352629284) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 15033491552) (lf 999903577189843006) (lf 1105927)) (node (lf 126455515504774) (lf 16643981418) (lf 126455515504774) (lf 126455515504774)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 208915397509228) (lf 738667310608580620) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1302663) (lf 1008916274136809483) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 1117015860944044072) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568218308758) (lf 9150593979034708475980) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178785) (lf 882806691967041556) (lf 3178785) (lf 3178785))) (node (node (lf 711652314142883974) (lf 9150449835259330035736) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705591) (lf 109955995058228) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 5460866824533992112136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342667) (lf 7305658338692754096160) (lf 3342667) (lf 3342667))) (node (node (lf 10625612834976808763408) (lf 14630469686) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377247941) (lf 1116994970222805046) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693645) (lf 828755799051681800) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 3473791) (lf 792726998811541546) (lf 155655)) (node (lf 2886000675) (lf 12885770304) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1117004865827602486) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1071957875511640072) (lf 974947) (lf 974947))) (node (node (lf 7379382255801213173892) (lf 116553870016519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 116553870114856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 9371972915721065496640) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 5682272796012252938260) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 1144037459715145824) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 918828887084285996) (lf 3557187603) (lf 3557187603)) (node (lf 14967070923) (lf 9371954912317672259668) (lf 14967070923) (lf 14967070923)) (node (lf 3440941) (lf 8191048005539336503318) (lf 3440941) (lf 3440941))) (node (node (lf 101715631349909) (lf 12482723880) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028272) (lf 954873077803057204) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 666607517010395144) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 891800692518862880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 891809489148756016) (lf 1597575)) (node (lf 55528357437477) (lf 13691076684) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514207752328) (lf 1035953265466703926) (lf 110514207752328) (lf 110514207752328)) (node (lf 991349) (lf 1071931485487562760) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 116557292929076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1116994970222805032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 9371927884122838220872) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 7822338316140471222316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034767) (lf 9371972930014716657754) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 792716003695263766) (lf 3522871) (lf 3522871))) (node (node (lf 837756402512576650) (lf 109962706092076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033746499) (lf 1035944469373550644) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 6051252706886319079432) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 8781415881189735350308) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 12482723851) (lf 12348751952) (lf 2483200005)) (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 9150503897146556252218) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 385031) (lf 125353654517814) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 1035944469373550632) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 8486457149184428113996) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543))) (node (node (lf 116558232961156) (lf 7822194189957278826520) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 8412724198492798189612) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587343) (lf 9371981942711529554020) (lf 17114587343) (lf 17114587343)) (node (lf 3260741) (lf 101165405241370) (lf 3260741) (lf 3260741))) (node (node (lf 10805829787) (lf 14630469684) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 125351439925300) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030211084363) (lf 738665111048454152) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244399) (lf 882795692287361060) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 15436177510) (lf 107758045757508) (lf 581639)) (node (lf 26940786663433) (lf 94561624227880) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 9150503900445091135552) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902529086) (lf 828755799320117260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681343016) (lf 136347495776296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426865737) (lf 9150611993433217990732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 999900282278887444) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346069) (lf 9150485864056349065240) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 123151745204276) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7305703374689027883040) (lf 3178833) (lf 3178833))) (node (node (lf 106113677910169) (lf 868406) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 1008911876090232886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 765686709349597192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 855785095410728998) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 9060139019) (lf 891806190613872682) (lf 548875)) (node (lf 12013838499) (lf 116561655005256) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1026937269984591926) (lf 48933703852103) (lf 48933703852103)) (node (lf 1007667) (lf 855758701897170952) (lf 1007667) (lf 1007667))) (node (node (lf 1138699) (lf 123154362794024) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 126450682724392) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 3416479) (lf 6272568606372032331796) (lf 3416479) (lf 3416479))) (node (node (lf 792721505079361672) (lf 1144039659006836836) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102266595197074) (lf 94565113970732) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245066907) (lf 9371972926716181774420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 720658409657204758) (lf 3244337) (lf 3244337))) (node (node (lf 720660063086346376) (lf 14227767336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691389089) (lf 109958276907060) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 6051207670890045292552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162463) (lf 828753601907441700) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335443) (lf 1105960) (lf 104465953325118) (lf 1335443)) (node (lf 55528894275589) (lf 123159530176596) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 1144040757645852726) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 123154362794036) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1116998268757737512) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 6125057704176870785044) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 9150503889449974857772) (lf 16644513944) (lf 16644513944)) (node (lf 12913288357932668928030) (lf 1117012562409242714) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473723) (lf 7453367393773962166294) (lf 3473723) (lf 3473723))) (node (node (lf 8043618172539877081226) (lf 123156845821996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1008926169741606964) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7231844327605877866504) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 792723699739787300) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 130854232637528) (lf 11074084997)) (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162629) (lf 9371927876426256826426) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307144792) (lf 7231799293808627335180) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187979) (lf 900825483422728199) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1026940568519524392) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 8265123241897275113548) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 7453232284685629177876) (lf 3326231) (lf 3326231))) (node (node (lf 84022336846697872777953286) (lf 900803493190074392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 8486529189186280128556) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018385) (lf 1144050653250650218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 6125057710773940551712) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 868404) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 1117019159478976564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609034) (lf 828753600028393480) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342703) (lf 891802891542118436) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 16643981323) (lf 8781650085962545086532) (lf 1630343)) (node (lf 1333091880732491784) (lf 981879282806915112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 8486457142587358347328) (lf 7449747535) (lf 7449747535)) (node (lf 140204310388927) (lf 855785093665898508) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1140957193) (lf 1117004866834595916) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 837764092583641132) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 1117004865827848268) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 8412670144302153367576) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117039) (lf 136347495350324) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 630578720528236552) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 882806692772347936) (lf 3293521) (lf 3293521))) (node (node (lf 123705863905425) (lf 119859250413626) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167501956) (lf 918844280247222326) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438291503) (lf 7231916385199915925512) (lf 69826438291503) (lf 69826438291503)) (node (lf 3219847) (lf 101166210482214) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943735320) (lf 101166881636400) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 126457259802696) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1144030862041055286) (lf 44535120437257) (lf 44535120437257)) (node (lf 111830139851395718072385586) (lf 882780299661443080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 126453166161960) (lf 614411) (lf 614411)) (node (lf 59926403915789) (lf 119852807667752) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 8265096218100487585864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3383707) (lf 675621313871790100) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 1144050654123114616) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461588500) (lf 837764095804915756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843419) (lf 1117009263874359380) (lf 1843419) (lf 1843419)) (node (lf 3424565) (lf 7453223278585886048278) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635262088) (lf 15435874344) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115624272032) (lf 981896874993221684) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400238163494748198) (lf 828744803935240200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342687) (lf 747687703466000420) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 1105972) (lf 909834889216999492) (lf 1089541)) (node (lf 125905692565637) (lf 136353669906516) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 7379562422871689527354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 136348502523956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1026930672914726952) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 9150620998433449492552) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 7010501419716539875348) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 139648178307096) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115755) (lf 8486457131592242069548) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114603743) (lf 1026943867457142880) (lf 17114603743) (lf 17114603743)) (node (lf 3375425) (lf 891795195497594902) (lf 3375425) (lf 3375425))) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1117012562409111604) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 6125057697579801018376) (lf 2040039) (lf 2040039)) (node (lf 3539303) (lf 891813892295540772) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 891817185193279550) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 139653278580836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 1116994970223198266) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1007723) (lf 6493974566855176880140) (lf 1007723) (lf 1007723))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1144034160575987752) (lf 16040583343) (lf 16040583343)) (node (lf 122059885166742) (lf 9150566957436944203852) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244315) (lf 6494019607249497178132) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 83569997676568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956091) (lf 1035922479409578028) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 101166076616740) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 7305649331493499338784) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 12885426230) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 900822184887795766) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176132714901618730) (lf 7453232278088559411208) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424627) (lf 90165859713060) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40134926082057) (lf 17046790270) (lf 108857557385286) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 94565113888808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8486484164185122619456) (lf 6375989319) (lf 6375989319)) (node (lf 140204243271870) (lf 101164465651724) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214731785) (lf 1117009264881107028) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 981879282806980652) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987383320) (lf 8486484175180238897236) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3408169) (lf 891794095449096212) (lf 3408169) (lf 3408169))) (node (node (lf 10330320810210796666888) (lf 9150566928849641881624) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 864796144299262110) (lf 1116994970222805044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930162274341) (lf 6124985639985762959368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 101165807894560) (lf 3490133) (lf 3490133))) (node (node (lf 1008894837821472912) (lf 12483117114) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106405347334) (lf 1035937872303685686) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17114718439) (lf 792708307113869320) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 855775194571587622) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 891803991590617126) (lf 155653)) (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 1008918473160097846) (lf 13893165251) (lf 13893165251)) (node (lf 1958065) (lf 101164197216264) (lf 1958065) (lf 1958065))) (node (node (lf 84122371432581) (lf 9328574504) (lf 84122371432581) (lf 84122371432581)) (node (lf 783720904639398026) (lf 105557411659816) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8486529200181396406336) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 891789697939456012) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 8486511196778003169364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260715) (lf 999880487445659668) (lf 3260715) (lf 3260715))) (node (node (lf 101715631349911) (lf 11543085096) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019321196232862) (lf 105560230330420) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604257418382180388) (lf 7231790284410349322248) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277145) (lf 882793493264105504) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597573) (lf 954846692946640920) (lf 882802289357127728) (lf 1597573)) (node (lf 29139809902627) (lf 123158993305676) (lf 29139809902627) (lf 29139809902627)) (node (lf 110514274869385) (lf 123152416636982) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 74772696924168) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 954857684640038919) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 136347495350312) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 9371900862525073948744) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8412616112101741101100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745101) (lf 9371954915616207143002) (lf 1745101) (lf 1745101)) (node (lf 3408183) (lf 7231916392896497319958) (lf 3408183) (lf 3408183))) (node (node (lf 102815008776339) (lf 11543167020) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 981901273039798324) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 6051225685288554807304) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7305676355290286866468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 442379) (lf 108863999901766) (lf 1409392645)) (node (lf 1026915284114751620) (lf 14630600794) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 9371846811632964010042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783975) (lf 666609716033650700) (lf 17114783975) (lf 17114783975))) (node (node (lf 253969) (lf 123154362794038) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 8043735291414593568844) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227925) (lf 738671708655091732) (lf 3227925) (lf 3227925))) (node (node (lf 954846693886673028) (lf 1116976278524985368) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 8486484153190006341676) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 1144037459111002208) (lf 17114587355) (lf 17114587355)) (node (lf 3178821) (lf 6493992588950267789338) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 13422362676) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 1117015860944044084) (lf 42336097181763) (lf 42336097181763)) (node (lf 16711983305) (lf 7231862342004387381256) (lf 16711983305) (lf 16711983305)) (node (lf 3506539) (lf 1071957877390688292) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 15301640203) (lf 891820483728162884) (lf 73735)) (node (lf 1035923583015338118) (lf 17046683754) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 9150485886046581620800) (lf 13758980237) (lf 13758980237)) (node (lf 2089087) (lf 8191093036038052151308) (lf 2089087) (lf 2089087))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 1035953265466703912) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 9371954907919625748556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 891813891221798932) (lf 3211553) (lf 3211553))) (node (node (lf 1253401) (lf 7822320290746845429784) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 112155286749236) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321377) (lf 6051162634893771505672) (lf 15101321377) (lf 15101321377)) (node (lf 3391821) (lf 747685504442744864) (lf 3391821) (lf 3391821))) (node (node (lf 10625756950164884619280) (lf 15033172022) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311429) (lf 900825483422728246) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693613) (lf 7231889363602151653384) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 7305703377987562766374) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 3506559) (lf 7305793452179133595690) (lf 286727)) (node (lf 3422904355) (lf 136352327729216) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 1144026463994478646) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 7231979435594699227144) (lf 974931) (lf 974931))) (node (node (lf 900799099506311300) (lf 116557292929064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 119852807651368) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 1035933474525855808) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293443) (lf 5903633724897170210836) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 1035953267681312868) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 954857684640120876) (lf 3959873587) (lf 3959873587)) (node (lf 14967070875) (lf 8486529211176512684116) (lf 14967070875) (lf 14967070875)) (node (lf 3522861) (lf 6125039690877872898070) (lf 3522861) (lf 3522861))) (node (node (lf 101715094446217) (lf 12885426216) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 981894675969933364) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369543845) (lf 666607517547266056) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 891800693055733792) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 83571944275992) (lf 96762929479728) (lf 1204363)) (node (lf 29139809902597) (lf 136353133035596) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663051) (lf 125351439925302) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 5534689831825006821388) (lf 958565) (lf 958565))) (node (node (lf 9887797121270329483274) (lf 116553870114827) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 96768634470540) (lf 954868679756480552) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 8412724213885960978504) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 720657309608706068) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 8265060173910305767468) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 1035947768177016922) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 101165136805910) (lf 3359035) (lf 3359035))) (node (node (lf 981871590588432522) (lf 112161729380396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570617411) (lf 116555346772020) (lf 5570617411) (lf 5570617411)) (node (lf 15503777959) (lf 6125039683181291503624) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 828759099465662500) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 122058139484240) (lf 4630683653)) (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 9371900854828492554298) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988264583256) (lf 6051207673089068548108) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385055) (lf 126452897726518) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 116555346772008) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 954875278302806092) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 7010510426915794632724) (lf 3227927) (lf 3227927))) (node (node (lf 116558434312324) (lf 8264916047727113371672) (lf 116558434312324) (lf 116558434312324)) (node (lf 104466155454634) (lf 8486511174787770613804) (lf 104466155454634) (lf 104466155454634)) (node (lf 17114587295) (lf 1117018059967381604) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 8191210137324945391642) (lf 3342661) (lf 3342661))) (node (node (lf 10805829783) (lf 15033172020) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930565173291) (lf 738665111585325064) (lf 59930565173291) (lf 59930565173291)) (node (lf 3260783) (lf 882795692824231972) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1122439) (lf 868363) (lf 999906875724660804) (lf 1122439)) (node (lf 26940786647049) (lf 837764092583575592) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 9371864829330008408128) (lf 5436465227) (lf 5436465227)) (node (lf 14093884496544902398014) (lf 7453250294686092181516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695919) (lf 1144024265575612488) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 139646433312808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972287513) (lf 9371972922318135263308) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 1071957876316946452) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768329) (lf 9371846792941266337816) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 125351036895284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 792721500716531744) (lf 3211601) (lf 3211601))) (node (node (lf 123705863954585) (lf 16643981366) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 1026926274868150326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324303) (lf 8781415865796572561416) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 882806693175001126) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 909820588586516522) (lf 286739)) (node (lf 15235063971) (lf 119860189937736) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1035944469373550646) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 7305793433487435923464) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 125353386082344) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 136347495333928) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 8043699260418551283784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 1117019160485757030) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1116987273641377836) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 1035944469642133588) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278484) (lf 14630469672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691323553) (lf 1117002666804314164) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 7231871364596804927524) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597587) (lf 327691) (lf 104465953390654) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 125358553464916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 136347495776310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552835717) (lf 123154631229492) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 918844280247222312) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9371954905720602493000) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 6272631656766815633428) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 9371864818334892130348) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357382577569822) (lf 1144034160576118874) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244351) (lf 882787995705966614) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1026940568519524404) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 7305631303900850290696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 792723700276658212) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 7305793463174249873470) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 126459138850916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 7453160222693544607756) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187975) (lf 954868683179196480) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1035947767908483112) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 8412697194487219961932) (lf 16577716375) (lf 16577716375)) (node (lf 3490073) (lf 747678907372978196) (lf 3490073) (lf 3490073))) (node (node (lf 10256524826167014998022) (lf 954846689523826712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 1026915280154820652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 666609718516678668) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 6493992592248802672672) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 16643981364) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 136347495776308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133265261609002) (lf 7010510420318724866056) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3482023) (lf 891802892078989348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 16644137080) (lf 909835981749305414) (lf 1122313)) (node (lf 1400875) (lf 1008900880973791272) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 954868681233039424) (lf 5302214727) (lf 5302214727)) (node (lf 140204310257855) (lf 882806691430170636) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214731789) (lf 1117004867103031372) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 900814488306352172) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 1144026463994724428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 882786896194338836) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 954846691000483864) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117023) (lf 900822184887795764) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 5534689829625983565832) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 891813892027105312) (lf 3342673) (lf 3342673))) (node (node (lf 123708011454617) (lf 123157785346106) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 954873077803057206) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 7305703361494888349704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 101166210547750) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 83571943833624) (lf 999900284157935664) (lf 1106053)) (node (lf 12013887651) (lf 13422641224) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1008926169741606966) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 9060565032) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 123151745204264) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632368042000) (lf 8412670170690432434248) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3178761) (lf 6051225691885624573972) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 10200875032) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 9150422824656682041388) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794261) (lf 1144030862041235540) (lf 1794261) (lf 1794261)) (node (lf 3473717) (lf 828753600967917590) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 868392) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1008918473160097844) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400242012120989734) (lf 7010438362724686807048) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375457) (lf 747687704002871332) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 425995) (lf 107764488208452) (lf 872488965)) (node (lf 94569074278532) (lf 139652204838996) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 7822284280641524072506) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828891648401546) (lf 139646432870411) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154468903) (lf 1117002666804314152) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 9371981927318366765128) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 7231862348601457147924) (lf 3293455) (lf 3293455))) (node (node (lf 10182981044251920580612) (lf 774702701744554008) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 954857686116761644) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 9150612004428334268512) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 909809593470238742) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1144034160575987764) (lf 14161633475) (lf 14161633475)) (node (lf 1892553) (lf 6272631650169745866760) (lf 1892553) (lf 1892553)) (node (lf 3359083) (lf 909828290805055524) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 14227767307) (lf 891817185730150462) (lf 11074183301)) (node (lf 95668720124038) (lf 15435907174) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124496039062568972) (lf 1144016568390074426) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007707) (lf 7305631306099873546252) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 981894678989979720) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 135254830104726) (lf 8412724216084984234060) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277083) (lf 7453250299084138692628) (lf 3277083) (lf 3277083))) (node (node (lf 10268893331) (lf 954846689523843096) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 1116987273641803820) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 101166210834470) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 8191093047033168429088) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 13422362678) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 954865381221548086) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742821) (lf 747672310303211528) (lf 7315742821) (lf 7315742821)) (node (lf 3473779) (lf 999889283538616356) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79790579942186610048679940) (lf 9060122664) (lf 999907975236354118) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 1116987273641295912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8412724209487914467392) (lf 7449731143) (lf 7449731143)) (node (lf 140204243140798) (lf 7305793435686459179020) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 1008900880973856812) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 981901274113589332) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 891794095985967124) (lf 3457321) (lf 3457321))) (node (node (lf 88520954929301) (lf 8412724187497681911832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1144019871287689390) (lf 954868679756480564) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 13134604257418382426180) (lf 6272559592575707807752) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539285) (lf 855771895499833376) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453079192) (lf 139650460008506) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027736546106338197510) (lf 109958276907062) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718415) (lf 855785093397463048) (lf 17114718415) (lf 17114718415)) (node (lf 3473789) (lf 7305793449980110340134) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 91265371340838) (lf 286725)) (node (lf 2617548835) (lf 125357211287616) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 1026932871938015286) (lf 15503777987) (lf 15503777987)) (node (lf 1949872) (lf 101164197281800) (lf 1949872) (lf 1949872))) (node (node (lf 110511187435657) (lf 109960223064104) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199746654346) (lf 109955995041832) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 1026926275271098432) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 909804095912099852) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 1117015861950873696) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1144008871808237612) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844702937114) (lf 1008922871877861460) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309867) (lf 6125012669280108625942) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462601) (lf 426024) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 7305577260705321746440) (lf 15369789637) (lf 15369789637)) (node (lf 3342681) (lf 882793493800976416) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204359) (lf 1008889888475185176) (lf 882802289893998640) (lf 1204359)) (node (lf 55528894275619) (lf 125358016593996) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 1117015860944044086) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 999873890375827464) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 9060139060) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 1026922976333217832) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 981894677043822664) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 828750302298767380) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 900814490588217388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159933780172) (lf 1026940568922259546) (lf 123159933780172) (lf 123159933780172)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 120409073901723) (lf 102266124582956) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 1008922871206674484) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 7305604282303086018568) (lf 16040911047) (lf 16040911047)) (node (lf 3375461) (lf 7453250307880231714852) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 1138742) (lf 111063023091786) (lf 2483134469)) (node (lf 125355869642884) (lf 136354072559706) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 8412634134196832010298) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2089207) (lf 666609716570521612) (lf 2089207) (lf 2089207))) (node (node (lf 647185) (lf 125353386082358) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 981901273039798312) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 8265096220299510841420) (lf 14295802005) (lf 14295802005)) (node (lf 3277077) (lf 8191093040436098662420) (lf 3277077) (lf 3277077))) (node (node (lf 116558434312338) (lf 774702702281457688) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276699) (lf 981879283881033772) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 9372063005305799114848) (lf 14967070879) (lf 14967070879)) (node (lf 3195205) (lf 828753601236353050) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 13690830900) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 1144037459110920244) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040009) (lf 7305649318299359805448) (lf 2040009) (lf 2040009)) (node (lf 3162479) (lf 855774094523088932) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 15301959780) (lf 891820484265033796) (lf 188423)) (node (lf 26940786663461) (lf 139654620758136) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 9371846814931498893376) (lf 13758931085) (lf 13758931085)) (node (lf 69826438225983) (lf 828753600296828940) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 1695879) (lf 1695879)) (node (lf 26941055115281) (lf 1117018059967332392) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769429) (lf 8486529206778466173004) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 101165002522644) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 8265042148516679974936) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 116553870131252) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101313184) (lf 6272523563778688778248) (lf 15101313184) (lf 15101313184)) (node (lf 3457357) (lf 828759099197227040) (lf 3457357) (lf 3457357))) (node (node (lf 10625756967207516225552) (lf 15301640246) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 954868679756480566) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315497005) (lf 7305676339897124077576) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 7453277330577507614758) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 7453367404769078444074) (lf 155659)) (node (lf 11208532131) (lf 139650862661696) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 981901273039798326) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 7305766411889671651336) (lf 974899) (lf 974899))) (node (node (lf 900803497552822404) (lf 116553870016523) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131685) (lf 123151745187880) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 1116998268758081600) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 6051207677487115059220) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 1035953267949748324) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 981879282806997036) (lf 12550824099) (lf 12550824099)) (node (lf 14698569931) (lf 1026937270387376212) (lf 14698569931) (lf 14698569931)) (node (lf 3178801) (lf 828750302432985110) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 13422362664) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222913568) (lf 1008916274136809524) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909249589412) (lf 8191020976244990836744) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473755) (lf 87966836457504) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 882809992917844030) (lf 1335435)) (node (lf 55528894308389) (lf 139651667968076) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 1117018059967332406) (lf 50033081294923) (lf 50033081294923)) (node (lf 958549) (lf 5682263784414951669772) (lf 958549) (lf 958549))) (node (node (lf 95117487743109) (lf 119855827861556) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 1026926274868150312) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 8486511190180933402696) (lf 1794259) (lf 1794259)) (node (lf 3260685) (lf 720657310145576980) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (node (lf 12886417560) (lf 8412634126500250615852) (lf 12886417560) (lf 12886417560)) (node (lf 69825364451359) (lf 9150621008329054142554) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391803) (lf 855766398478565398) (lf 3391803) (lf 3391803))) (node (node (lf 981886983952621706) (lf 116559775957036) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 6493974564656153624584) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 7305703376888051138596) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 130854232637520) (lf 9463472261)) (node (lf 56628540153895) (lf 15033253984) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 981886980462428218) (lf 59928551710789) (lf 59928551710789)) (node (lf 206716307161204) (lf 6272568601973985820684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647199) (lf 126453166161974) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 9150539935839179931724) (lf 14161600663) (lf 14161600663)) (node (lf 3277079) (lf 7231871355800711905300) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 8412490000317058220056) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 1008900881645305900) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371954918371161129118) (lf 1144039658134257764) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162439) (lf 882790194729222170) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 15301640244) (lf 12819112095) (lf 12819112095)) (node (lf 55530236715013) (lf 1144039658134208564) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076801099) (lf 8191093033839028895752) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 8191237164420267802660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1138794) (lf 1071964470836330564) (lf 1237127)) (node (lf 1333091880732508196) (lf 918828887084204072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 115457101795695841518534718) (lf 765688908372852748) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7600842271574581133446) (lf 1144024265844047944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1144050653250650152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 1035940071595622476) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 855765298966937620) (lf 3227941) (lf 3227941))) (node (node (lf 48930482233367) (lf 9150503878454858579992) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405471) (lf 126450682740788) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 792721501253402656) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454623) (lf 17046683702) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 1035933474257109046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324271) (lf 828759097586614280) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 891813892429758502) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 10201653272) (lf 909828291610361904) (lf 548883)) (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 116555346772022) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 7453367386077380771848) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 125353654517800) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 139646432870440) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 8486421118188385828936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703204) (lf 7527109346167288709164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 9150621005030519259220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 15033172008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288670369) (lf 1144024264971190324) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 6272568599774962565128) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 7305658340891777351716) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 1138728) (lf 1071961177267748926) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 126458065109076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 139646433312822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 774698310208405636) (lf 125353654517812) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 954873077803057192) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1026930673317609544) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 6493992585651732906004) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 10201415704) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 8265096202707324796972) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321435) (lf 9372063002007264231514) (lf 15101321435) (lf 15101321435)) (node (lf 3277119) (lf 882787996242837526) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 720650712538939400) (lf 1892581) (lf 1892581)) (node (lf 3424615) (lf 855785095276511268) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 13422911560) (lf 882809985938522174) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 15301689444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1026922976736215098) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712122552) (lf 675616915288408076) (lf 16712122552) (lf 16712122552))) (node (node (lf 1302673) (lf 1008911876090232839) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 119853881704488) (lf 12819226791) (lf 12819226791)) (node (lf 16577519767) (lf 8486484170782192386124) (lf 16577519767) (lf 16577519767)) (node (lf 3162395) (lf 747678907909849108) (lf 3162395) (lf 3162395))) (node (node (lf 10256632912558071889926) (lf 1008889885857579032) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 9150611975841031946284) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 882786899080019988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 828752502127362080) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 17046683700) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 139646433312820) (lf 112713432342723) (lf 112713432342723)) (node (lf 109412288176133265261412394) (lf 7231871349203642138632) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 8191246171619522560036) (lf 3359091) (lf 3359091)))) (node (node (node (lf 22541129293829) (lf 17046757502) (lf 909835982286176326) (lf 22541129293829)) (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9150539929242110165056) (lf 6375989323) (lf 6375989323)) (node (lf 140203773386943) (lf 891813890684928012) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 918828887084269612) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 9372062994310682837068) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 882786896731209748) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 9150539907251877609496) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866543) (lf 1026922976333217844) (lf 140200551866543) (lf 140200551866543)) (node (lf 1035953273856082082) (lf 5903624711100845686792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 909828290536620064) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 125356808634426) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027628456416746422278) (lf 981894675969933366) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13503584176538449985582) (lf 7453277314084833198088) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391869) (lf 999900283486847014) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 83571943850008) (lf 1071957878195994672) (lf 1138821)) (node (lf 15235113123) (lf 136352864600136) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1117012562409111606) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 891787498379329544) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 7113867275) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786243596) (lf 125351036895272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 94568200896536) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 7822284272944942678060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794253) (lf 9372062998708729348180) (lf 1794253) (lf 1794253)) (node (lf 3506485) (lf 747680007421476886) (lf 3506485) (lf 3506485))) (node (node (lf 10404224882845061103626) (lf 16643981352) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 869299194036617376) (lf 1026932871938015284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911075) (lf 7305586267904576503816) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 6494019616045590200356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 1138740) (lf 107764488273988) (lf 1409359877)) (node (lf 125355869642914) (lf 123159932829786) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891447050372) (lf 109960223064118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 1117002666804592712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326223) (lf 7305649324896429572116) (lf 3326223) (lf 3326223))) (node (node (lf 117108257235091) (lf 83566373699608) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 9150539918246993887276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 9371972933313251541088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440961) (lf 82469278318614) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 442420) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1026943867054456884) (lf 15235375299) (lf 15235375299)) (node (lf 16711999689) (lf 6493992579054663139336) (lf 16711999689) (lf 16711999689)) (node (lf 3391851) (lf 101166076264484) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 14228217940) (lf 104459510874174) (lf 13221666949)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 9372062984415078187066) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007675) (lf 7305649320498383061004) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 1008916274136809479) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 1035951066443415592) (lf 26941189365801) (lf 26941189365801)) (node (lf 135254024700054) (lf 8486511192379956658252) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293467) (lf 792714904183635988) (lf 3293467) (lf 3293467))) (node (node (lf 10671562903) (lf 1116976278525100056) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 1144008871808679980) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 104465953628222) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195211) (lf 6494001599448057430048) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 13690830902) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1008908577555300406) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742797) (lf 747672310840082440) (lf 7315742797) (lf 7315742797)) (node (lf 3506547) (lf 828755801064947750) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760533807327459983364) (lf 9328558120) (lf 999910174259544138) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 1144008871808172072) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 140203706269886) (lf 882782498147827724) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5435957257) (lf 1144030862645379156) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 1026915279751774252) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 9150566961834990714964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 909808493958610964) (lf 3522857) (lf 3522857))) (node (node (lf 84122774184073) (lf 9150593950447406153752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287689374) (lf 981890277923356724) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13134604257418382426148) (lf 6493920521460625080328) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178841) (lf 855771896036704288) (lf 3178841) (lf 3178841))) (node (node (lf 1008911880453079184) (lf 112163071557696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512067) (lf 1117002666804314166) (lf 13490512067) (lf 13490512067)) (node (lf 17114718383) (lf 882806691161735176) (lf 17114718383) (lf 17114718383)) (node (lf 3506557) (lf 882796791798988838) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p35628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b40aa51e98b6e090a21dc5d10875472e2ab91caa3cf46543b751e58d6a03428f1c5b7047d478614682eca27344e412b47d98ff21f6430d51df86b627ba8eec06504d2010403e51dba32a1c4a8ecc16d01f609ac15b86f6a3030e24178514b8aae126a37bc06523021e6437b8255002a001c8a5518180ca1a9436891808e6f1f3c39b515981a245640f451d7851a0c028eac6cd0db5457600d80d122ba1a12383c7990e0d459605091648e931f843a451d384220ab28e8c12123311d6639c8758a39f0164152821104791ade35b80d0a14f03448538494a39b0e5c19b51cb81a2126c853d0a70d6947268da838ea38f465c0f151c585f60ab28e1d1950d59470608e815284f30cf413c512d80e244b28dfc09904f11bf637e91a78c56469a37ec6fd0fd546f6172838e8dfb1f5437e826e8e5f1fe439751bb8d9a1b9a8dcc7cf0e0946de17d823ca29f1dd439c86b28d631c1c3cc86b0854f027408582a7229d46d63f3873e8d1f1a3c3ba51b393a646c649b813914710976165825ca35f193c8d6c6630fca1fe43fb51ab8e3a46a63ea86fca25b0b2c89651a78c6a193a3c5c7f90f151f9e3f487e6a34b1af406847778ff21dda8d1c631060e0c628d0c307062d1a4e349866290072014401911e8d871b0c3f9869ea33f04340c18088a33b122c2a7519b83aa0e12378c1070de1466603781d902c51c0e068915d0e051c063f887008de71f8437951978dce46563f086a0a31b01a4135918ca327019c0aa468980ce1a22396c8050e5946460758384a31f18c418b879f0c9d434e02890d2a31b00fc03e46ab8fe61aaa84fd13705d91a6e30d8663213e1f5a336c69b0cd9460e315869b223d450630d91410f4d45ee3f98702a2ef01a48c146f1813a45da348c7590d1f034434886be8d071bc437b86830d1e1a743ab917aa3171ae4068517ba2f602028c4c3a501a20fe435c91878fc21d4a8c2c6f70f321d5a8c1c20b04ad460603e800502a545fe8bf80d0a2fb45f406846cd8fc21b328bfc6cd0fc21ae28bec6bb219a054a344c0d10d721a24366815a8e2b1a3c38a517b80120fe28bcc5eb160144ce04e91328d931fc43645177809e02da8a9c06722a545d6033804101f605b48b9c07d226b034489a869ca2e30b5c8b7c07104b945b63e786dca28f451c378516b837e054a8b4c7f10de1459e03680888db31fcc36c516584220a2a8b1c7f10e9d458606886b90d121d4c1fb515f81a21b648aec7f30d6d456e37181e4a27f44fc35e5159a26a1b8a8abc385059a0e828aac0d70601454e08e915181a21ae434486cd02a9453e02c80b6a29b04840b146cf8d9e1f3c37a514b82a601f48a4c6c9228f1fc434e51458dca450e3f986c2a28320143eb42478142091a85fc0a3217d44fe12a913d8d1e1bda89dc8070f7f1fe43df51398dee034434786bc848f0b4c143423f847e008c12341af813e06ba89bc0d10e1e44d63f886b4a267015c05b513181ae03641c2512f80e20b5c896c20f04b9023e036808ea257009401b823ca25318ec893c66b0d37200c34d87f58fea198a0d9c09f0365424e1fa84de86ff18d4849437d86fe03a41be512581d60e02395c5fb0cf51a6634c872aa247086410d8628a24318dc326511f8c6a444a883d1070e591e7e3f287198ff21c6234ac7e70d2a1cfc1c5455f8cc6157c3cf87f6a23b085401c511b8422016412051198c7a19b288bc1e10719445639d8723900a1c8a3cfc7f90f3d444e32c866c8e371c6c1c686950e7d444640188050e2d443e18c90c18cc6430438d510d860a093c19247db8fb6186a36ac6410cf51a5e34b86d4a2170e443034789900a1e22884c789220f20143f1510582220c02881c61b0f1a1fa43ed5101869e0d441878284a1ff43e431450fd8fd21c6a87dc2ff05ee03ba87cc033006a15da87bc21f05aa0a1287ac2d3050543ce1688284a1e3156c3d0c7e70fd21e82877c63d06be0c92876c021006a0faa740ce81052e409a875c21304220d4a874c34f06a6028410882d30509439e1b8834ea1cb134c2658132a1c701b40878088a1c3148c0fe81fb039e0e62270c3b709c1437e0518481076e111a86ec1430066090a86dc6f10fe21c3a86cc0d701b6153c32384dea1af036c07581faa193432426f50d580e6192420450d380da04340c4808aa1a30024002800108de104c1fb8155219f1d54866c7cf0d9d432e20485a10b5618a2864c1d10c8e153a863c0e101ce00e2862c62d0b0a430e33187ab21831fa43fd42158426085431450bf8906111a85ec48b01dd42ee30e862309b942e62368498a16f04340e6818303f542d6086806d031e02223c9c7f10f2542ce0be81210289080e06a80e303fd07f610180d703f942c63208656a15f03a40ff50ad80da043c04650ab80da10a404650a9892a1d3c853c7f10ed513860518481087d136e270861f09b542960e8856503f54226331838b0fee1fe439e46938ff61a5438d87f70d261f9484450a38cba10c42ef85032143198c3c4909f900a1fd284ec2d5050d426e315864f0afe42663f287a98ff21ea284bc65d0862142284ac5b104c9424e327866b21231f8c847c8051005423609881ac8ca318ac2788652895b18ac31c8650895712ac2568038a11718ac844c6510c1e0c5a843c65f061a0d6419f4265842e0b441325085849e09ba326c62b0c99) (ReplayFast.packedGroup 6 0x4a1e1d983eea17b0b6c85e52858d8a1ab292bd06924ae41d2941c5890c514a06183833ea4ff1154054527d8d3a49ee3649246a4f30c5c38c873d071549de2ac81e4a4eb08541215273a3261a2e866868aa4e31cb43fa526f806e0fb2935c7a50d7e1a743ac926aa4db107c041526b810249a600483f6a37746ec8c9515b8f4a456a8fac4bd027947568c991d503411b068fa86c0a4a349441bd52678d8e1a2a932c6b1014d498e0b281f8a4c300a411e525f84fa0ce41bd525d8672067a92dd195010149662449257875e102292ac68d0e2d494e1be837b0c8e494616d8678a49f0a3405b524d87260cba925c6470cf149260908162a48f06fc08e9192a48b0ebc21183eea4871dac24a52418cee0b6c1c1523fa186160a91ec58d07dd48ee21190caa4370ce41c3837aa4270ebc1f7520f8cc61d041c643b58a4607fa1d9c3b5076618a28ffc1c30f4947f6323853b0cf147ee03e869d23eb1b248c951e58e461c5a8ecc10d230b06248c1c05122cd1bd637a90cd02b546060908181028545ae0b6916aa2eb1b340ad514ba30a0fe289cc11d02b51c16382873706d1446603491388cdb196433650cb80e6432a86ec475241d1a0e0358682900b06e48ba4279813209e2400c0ff23fd1ffe238914a8ffb0ae48c0443b813610ea3fcc2c323f91fde32c918286ff19641bf47f380ba43723f8c06d24351fa6039921282ab06e40aa47e1837247623edc46f23e91f5604a91fa8fa7017411e47d18cb24462040c065010101f6032807c80ff019403f408380ca020a2edc65b0bb5175e32d85d68bb3196c2ec45d58cb617522e9c65b0ba5141e32e85068a07197428145818c5a16022c1c62d0b05067e04b819e84ab01a412a40ab812a02aa13dc09904f5068604b81a08347025c0d143f980d60fe2053c095014d10de04d843687ef01ac1fb43fd80d60ff21fdc06b07f5096e034825a84af01a412b425980d209620adc06702b5055e033815682b3019c0ac415380ce054a21ac09b086910e604d84388153025405440ad812a02b218cc63106310c6e318831a898b18bc26244c38c5e130a260c62f09810c5e318831684fb026413e464f8c56193a334c6590cd10cfe32f833e8a13197428445058cba14121a1c65f06850d0632f83408ca718ac32944bf8c5e12fa335c6590cd519be32c866e8b0b18b42c2457d8c5a15f22bfc62d0afd022603780888f9f1fa43ed47b78fd21eda393c7e90e4d1eae3f487aa8f8f1fe43fb47658ff21d92343c7e10d0d1e0e3f087828ddf1f8437746c58fc21b123d2c7f123c91d763f887c68e871fc43ae47418e861d02390c7430e411c363a1870c8dff1d0c37f47a38f4a1e8a3c8c7a50f211dee3d2877a8ed31e943b447c38faa1f0a3dcc7d50f711d9e3ea87668eb71f543ad47ad8faa1eb2346c8050d191ef640287bc8f6720143d947398e721f4a3cdc7390f351e1e39c87868eeb1ce43ba474d8e721d323ccc7990fa11e5e3e787968f0b1f3c3c246e98f9e1ba2342c7f30d091d1e3f987468ddb1fcc37646639002198a3fdc7ff0cc51fde3fb86628fbf1ff433147dd8ff6198a30dc7df0c351f5e3ee861a8d1b1f5c30d401b8d1a006a345c68b00351a1e343801a8d0b1a1400d51c781f601948e3523985a60dc4145516b823a019c8b5522f836e48ba91bc107009e459a12ec07104b9468631891a0a46b190c32b50f7814243da879c0a121e543d605090f4887f028c21f40bf813a02fa05dc09d0175425603890948883028c220444581461112130c07104c1097e038825e84c701c4131428b81420a2a141c0a105050a160508284850f0284143428981420a22204c0730811058e0378162811701b4045409180da024205cc09d017102de04e80b6817b027405e408d80da0232846c09f211906b604f81ac8357027c0d541b1813e06c2919c18123a142b602990ac84cb01c4132523180de07340c28162a38f471c03e514d839a01bc0be914ca45f025c08c819e8d431a843f0871305e1463607e918ca45b01bc0e6818302c548ae15c810107120ba28cfc06f039a060c8cf522984ce0bb28e0c1c100d20c7c8e046dd812e1b728dcc05702851cd636687348dbb068c13e91b90db91d8e39c8762a1c7014c871408980a2022236bc7f10dad489e01a83f0a44b171c198522180e24882911c1cd01dd48862d4825e8d77100c26f40d181a21aec3e787970a611c0e381827ca13b028484e521f85aa180a90ec06d00a60232280c5010d35486e2de808ca4331aec068521780a642d290ac0290046484e213808c93e327641af89f0a33f058c010919e811305fc04446c78f9e1b1a908c0990d1147c68b1869c8d6b03448f886b4a41f019404d869123e548361668384a41705e40f252098ea21d7e3f9875ea40f028416480ee8887028c221520580ca034435a87f10d3a020400391388ea70bf407746b981a21ad435c87f10fc21a743a9807f00120fda223c0a3088d1d3e3a787f124071dac24d520180e20b2c07751ff883612528cbd19703d147f60e0809723f91bde18f86f6a3fb047418f8688a3f700f405551f9830a07e235ec0d10d7a47de3cc87d10bf147ce2368065075647ca8fac06523e710541fc51eda3da03428f8c7f10ed6125a8f7c065082a0fea89fd13f01a147b635c919501011afe35f80d0a3d7199c1b6415580ca)) (q (ReplayFast.packedGroup 6 0x221444b830d0bca49c419f835710fe2182938c62b24e1233e31c8637119d48ee28d81fa9d5343048d04ea590c2211a45bc7e50e32468243fc87f045208c444b487f90fe08ac45b4e938ada15fa745c27710dd21867d18f15063e3e4242fc4e910331284260417b805e00b4189832d052605ec016801f0286038401886978952190c985923b09bd05ee196869702f6211a34bc819107e04e442f417b90be00b4196801f0286037c017916f01a6459c14980dd0142027c4268819107e20dc18683190e2e1c7c391877b02f61a5c7458d7b1aea0c7c0b78d8309820e14250938f10c13a2e186816d02f23a2c193860d09811a5e7518d771d1a0c7c1358ea907223a920bdc30d107e0c6438f8697065a2064016801f0286034c8b380a1013e077c1c9817b27423a4c0b8831f1dad05ee0bd8d83063e35ea9d0ce8b1d313a4e6c181711ddd3a2e749833d1d154e7e260887b8632214e390877c8527214c149887aa73b00f403e487b805a03740b1887b246a21d243dc32d10e9214e4298293109a00b406e814f01be00bc1bd8847061a21d441b8313107e21ec19387250e320c5c11785c110cd21ee321863d0c7e21ec43586d50cfa13342cfc59f0c51214e149884d005a037442981628e671f0c3994853908e21d41ac885327370cb491a53998f861752149c84d27220a4a9cbc2af272b007c0178242a7230d5c423835906c6214c43d86470cf64e449c9d1c510714e462f4836310f60d5c315865f0e5621ac437856f0bc209dc976d2ed0ba90a4e4268293108e0c343159390a70f4e1c3275391a38a20e4396886ea38b027405091c4a71f028c04f938d895e151428c472d8cbe1cb2149c8470c56213432f814f013a0284186863910a60c9c39287270e5e1f1c39f908707160b7414982ad10714e2e250852d21454e2632693878d321fba9c2c52d0a094e0e18c937b8e424dea9c0c03d00fe470c3ea537f85f60e8298ad315097d4df63d487c70c2215fa9bdc7ef0c9d4de61659372956f2b2455f83cb156d44a632c85e10bd644a2396c5e104ee1fd4396833ea6ef087410f8628a6eb026415a91a4a6e7083c12f52ab875e4aaa9b8c59507f54dbe220851f088d4db604d84770f494dae0b88158a0e3154c2994f89a0e2154c2ac8f88a0e341c42ab8f86a6d307541a481aaa6cf18ec335536582224d8e0e780eea6c304440e880eea07f40fc20d904a9dc73b9c20d8ee2a6bf0b24142535d84220a0a401c8030fc54d6e84c864ea68f01bc9a353598ada160a943c061250d4d5e226844b1c7d4d569a88334a6a70f2c2189068a6a3190c9a4534fa5960fda9a6ce4702e238b29a5c16902ee3caa9a4c32f0cad4d1e03984daa68b122433c432b82123912191c3230c1e0caa9a1c03d089a02a29a0c4ff08691ac614886b0a67f107c20d8f368d63029c35891bea67b0b341bd51f5809a47d299dc5d10bed4ce605082d301dd1b0e20e84bd0d8601fa99bc12f068e06cc2a2837ca66b045c08e8e2e8d871b0c09e515180ce4542999c0610b1a090a998c209052a46fa997c2f9265b02cc156532b81da036c12f802301194c662409318a2ff06e48bf8158a65307541a482d306f543d61a490f4a64f0d5c13a834ca64b43f439f532386c612b48489112a643423c334531f849e3faa98ec56b0afd05363d987a6828f05340108146a6370b4c1c15319876e10221f9c7ab0f810fa61f4802507e54c5e1828721062d4c563bd87faa62714b42ae52e38bba4b8a988c7770f5215f430a84bea61f1fd43de85d6a61b0f7c985c4a909914c26182835f064d4c1e3ef93058f861762981c3e30b1d4c0639890fd23454bfe1ab834ea5fb14b428352fb8ef61fb432652f98c6a193297bc7e50c994bd62ba857300711d4e17a8752a5e717fc07752f1a36a0e32977c6470cf94bb63e187dea5d7198c304864ca5d3151433e52e785f6181a1a1c30706854b961088284a5c7026c04c92daa5c31f9c3e052dfa35a193296ec78d0fce193296dc56d0bb14b662508508a3370b4c1a4919aa5af191c34052d580d21d5c8c3913d2316004412b52d3813a042407747d7804208f2372c5990f721f5a0f1c1e30dca029a7a6c05b01710db619e836c9e63148c2214f0b80ba090a784cf09037e3cc2784cf0b1e12071c7a64f0b838a07040e48f0a9e63070c0e08f30a5a31aac3a852cf87f247c4040436985720e241b452cd808610441fc92cba3e201fa964d2c92056107481152c98822105c81352c7809e02e2916c12924594b1601381aca587074c09481aaa583144c84652bf8c8e19ea95ec10f2157015485552bb8302058a95cc1c5063e054a8fcc19b02c541fe07c804908aa02aa83cc11123f141d683c847108f641d283cd07f08de41e295bc5770c514ad608881f8a5670eec1dc86288e07026415f833d0e05470618f91c10d9e0952958c5fd0cf14abe1668111072a0c02956c4a10a05451e10391dd228e0952955c42308114aa623887a4a54f01bc0ec80eea54b191c29d867ca547470c05452a1883e01fc94fc6a70eea126a94ec491208d4a6e02e9180a3f307348fc529983b6058a8fcc39723f14a5e0ec82cd07220dea92fc2bd0416026403491a50e0e497a94ac2cf0601488e0379222a52713f40d1529183ba0dea947c1dd21794a362ac8494a5170e941fb52898b221022372c6ab0dc9) (q (ReplayFast.packedGroup 6 0x209c44685c1112a503c039806d0056007420583cd07de386c20a90669103477434e82530f49209e0398071003a00a44138881082a40142e0826904863f52440c07100da00740148ddf0b82090c6e685bb1101209e2e08071003a00a412193f71f3a171c454822f11c9207e47c88db2736190c4139417103d236e2e388da91c30c1493c48db91b621f4039806d005600742e088e10826107c20c8e15120b0fbc29283ec91c322fc12788dd8b76239a46dc87d00e601c4015801d1182236c25c890511ba3fbc19785c711c215647b1818b1da212f47fe8fe58b820fba46ec5c708de03fc31784b9118201cc03788bf2696190c26f84af093e1704454807100560074014824311ca0fbc46e822f1f2a3e5e1d292cc920b21f4460807100da007401485c70b8222a412188e5045e36ea46dc5c711b5240e7cb826d1fc9236e43e88c1282e236a460c07300e201b4209841f1bb121f6039807100da4d1c321887d11f223044818ddd2006105c2e3941311b5240e321807300de137c321940d11f223042e085bb24aa23144818904a4ab190ca0688f90b8e16ec46085c109ca22fc47389038a8a127c00e80290486171c31784b900e200ac00e83ef11ba13944598903045e0f347ca48dd8c7e22a447288dd060a08bc2b5865d24aa0c5a47cc643112623e4a07c5c7110d23e62729413111923069fb88c10b76503c272941311f123062c8824f281e1394a0988c0a7ef16ec2e393f69103220411788c7049e2432440c8a7049e22e243ed34710fa2202a0ec26704d237ea44cc861062d22060389007003a00a42e082430b7601b44408fdb04d23892440c88121062262a0dc07300da38ac2ca8e20a107038c039806f1e7e41ec18f859520be4904841540d81ce038c039806f281a153aa0cc26b02ee3ada6cccd9902d635faa0bc643282521f6321923500e201bc0368027003a0cb443e88271bbe3c7c2e0941702d23b5ca098148a82f207440d8071003a00a41218829045e3e72413c027003a504c0a49415104e209427285c710455056038806f00da50546ca81771d215056038806d02e205ac6bd487d8c8648d4196887d103e504e039806f0952137a40fc81f0b7e4d2c413882509ca208a9a5d34b09da13a4470534b91ee13cc46d481f903e4d2ca0784e9282323e412788c0a81f23141278904a697224c274888c90fb01b47129235281e0cb4039806f004e007432184df0952052474d887d0b76207a43ec06f02e63c4c1cb934b04d621f409c888ca81f0cb407180d500e601bc013801d0b76207c0b4816d0c86137c254814903f63abaa00c74707a5207e40d9401103d503625784dea817381c0b78d9aa81350240b681731d2d502675381691e1d1bd637a825aa643038c06a81fa8f3b4c843ce540786be1f44a02c38b28071d044075401849e20aa9ffc2a106014ff61b8839ca75b4eb440b53fb84d609a47d653f9910e4fde45f824f11cd4fd688c93f380320ff29f8c01d0052090a9f7c6a30eaa10549f6c3f7001201fa1b4c1bb06d14fae15b91188d071a0c12b53e9874a103c1fb53e7840e4f961628256a7c7125492dd25b0edd4f86027810701154f7e8638408a7bb122420453db8b5a4dca9ecc46327af0ec421f53d581b215141c245138a2606ca9e9c3710a8a06ca9e8d12322dd1ac619e829127a2067c00280150d614f4636f916d0e0e1abc13c8007014d4f3e27f81a2a3d7072416391ea8d630ad43585139837e44e29e6c067038e46929e5c39306994f2608480b6a78f12c41df8628a78b145427053c3857a096a9e0c1c502b54efe0df811d02ce47529dec10701191c2613d87090e7217d241bc8370be94eee31493b9890a0efc22053b78fbe1f0c2e953b58f861e3a9d9c7bd0e2d4ec64e78933027228d29d7c06f00da07d40c953ad907604e442d53ab80e2097c01780eea7531f943d4857ca74f17ec9d2c6450cf14e4e2f19392a747014404753a18ada15f29cfc60d0c1e4e7a9c9c3cb0af94e460e79338a4e315ac2f1857d08b21da43d752278a5a140a7d1c021244d3e7e1af838c9f23016c05f4ea98c623aa2752cfdf1fe217447fc484da38a20e641c884c9cd713c4890472b8c8a1caa489c3570cf520e641c891310e9395e14b8e6a8dcb093c3724e539d4a395c2258e529d4b11342288f349d1700bc8b7491381ba48d2487c7e50c9d186e30d88cb8ef612fa437c77b0c3520e641c88470c560c3443793910e59037606e9392912f1c843f7864c910b17a433d487f813a007c050802f04860aba435c09d01420ab2433c57f10c31eb438e483f860a0c6206ec0dd10991aee32486ba906f1e648d24731a1fa46822e7c231213503761498e8b01ba20dc017828d003e08f439880df005e45bc069801f01423e4441f8f9f04d6173c6de483f8142037c017916f07223a92398c229107d173e2e1808c81bb3a2c06e8867051a00bc00f8241106e179405080a304563e9c7d5886f0b9e15fc3d8870d053a05ee16e860681bb0a34017801f04823a2c149817b10ea18ac06f80dd014217a4430887f0e620dfc1c2891304563e8a398c28d005e007c12080df22de0284398822b1f22211c2fd824f10d51cc64658639061a0cfc3988727064a093c2fd890e90ff0a34017801f04820d5c43f80df005e45bc0508ea490c30a34017801f0482037c8b7865f0142) (ReplayFast.packedGroup 6 0x3f401f840b00e62304135918d0d3e1aac376882721022224741841f1d092226103802b003a02a414b8449046e15e41f6482980e601bc79d841f1e711a1636080730d090ed61da840b01ce01cc015801d11821a141e183eb07da14742c685b7087e4204134889d111222442189257083e41da342c685083e10748324685a0ce106c83d43b5872e038c06a83b4878b1b0440a9261078a4b14039846728750f16039806f1e22045c0388f63026a20a401f840b00c600ac00e8e5d012a03cca1e86ad014e02a414684491b4e3d6c8ee82070d3e1a148a183c5027a3e0c25c83eaa87b01cc72e80f300de3c4408b80711ec604d4414803f0816465436291dd027a3d6c25c8e9b28773e0c20d8f8a91e7035400e88f2a87309a47d752618d8220540b9813500de01b491e4da7803a4982360c06d00e620543608e009b3f02641058684912b011407a80a88d8301cc0368e2100da01cc20580e301aa00ac00e86c10972139425e84eb1c2a0fac44a852303fe07ec19689068d8301b4039806f1b3e05ac47d86c11ada035400e80b90a4a216a44ac06d00e601bc6cf816b026a48f2360c06d00e601bc6cf8117112a369c0df86c1287123ee039806f0a3a136c29b881f11ef23dc27888faa873011409e53eb8056007429093eaa50b011407a92849b6b36cc6db840d1b6950de32484e2a86b0a5c05554338fd6194aa18c6bf0eea1262a17c61d09c51aa60b680fb0d5150b6390831aa857188427146a9823a1aa240ac815285314a49a3542781fa09ac15b94238f4a454434e800500f94c86039932127e34fc420b9421882a412a9f8d0451dfb107c821481588163bf440a942128461054208841727e241aaa12c20b223116164308584a8473bf440a9421081601cca11841d083e4fc4832542380e6102c83d841b27e2419a8bbc2bd22ed451e1349146a843205477e840b00e601b4a108e211c3e10649f88e14a84301b420594211c4a10349f88e1aa84301b42058413081e4fc470c541b9006469a9f8c02b003a131c9f5c52307d54c86039806d1c02381c2098e048e2308dc17686ed0e214b1606a801d01713efe37982569c47099c9f54d7182de06e40f4490b9c4611446b848c59f0610547c2489384d23efa40dc8931fb5205677e8815103522ce3078318902b205440f8907283e22cc48591a7118a493e3f28719107d23060398071200a230480150819faa107c7e94efda10201cc0368d871df6107c77e523d8326205a449c269112542068408417082a3c02840c06d210201b46c651c78c9a1a343f150818826362a82ec755230e43348c5800f232520562a888149f1b15b42ee857e9ea3188c30e84de902b3d4440a881f00da3e347124f51902a417420b8f5121e2194a3f0c0fb00e201bc79f900721023f6c0b681b90082081c03e91c70d3a0e1c8b487e10716420e16186f68fc301c4803806f1e7e0adc3f0908304ad3d4682e841708223d4440a881f00e200a4835923d0b1a3c2a91ec8a321933f6c1349006a0bb207c7c6881500e641ea7c6c4f110e13d4640a80731df6205420b8f009e8306e47a04eab882240f274dc02b003a48f240dc027003a052a40ac07300da205440d8e01083e4112479d24f05d9209e2c693f08d53025401e80a90d5a1aa48ca86cd0f4a01f41258152903723cc20f881b02ca4c84413487d82da3a6a414c07300de3c440b48eaa903723cc20d841f102a124c2058073005600747c6881b10fa20a41f7906690fb039c039806f00da12a443e81930a3a4322414c8290836107c03990669053107c2c68828905b0d1c189482980e601c4037806d1e76401477e81931faa045c8ee869d0d924ae482e83930405206e20d841f102a123c249881f00e620bc32987e50fd61f8c3f687a90f72423c3d1855d103620a47a890669037206c415882d0bd217ec418917f8c6a19a240dc6370ad6166c2c08269103520b603980710c9216d42b4857d0bba20b27c6c8f30836107c40a848f0926102c40f8f8d102d43d618f82c322fd3e36039802b003a062c8338f8d1ea20fbc96283ec9ea301bc0398f3b037201c480280290af216347ea826900824774103869d0d3e1b24376815502b208dc007811d063e0a344028f5120ba0af487a9012a58b504c1f191538c921722479c491103e454c27884e511e6149447d5153902a01b40398e20a27f17848d64815881a1054209806d102a386a715c3ab086924560df9152912b038c962481580560074205942107de16342db83eb082a104c2478493103e039c071806d10fa373440a851f0a9d205603680711bbe01bc6d18665112a44fc33b941b102a2454715865303721fb43d1855ca27f01c40368ddf040e01bc6d180631c2619ec0e2831f058618146fd8267102244faa10c41310fa5046a0f94109c5701c40368ddf00c638aca0d82c50d792256038806d1bbe01bc6d186710c8a19d4a0d88951c25507e3239412a823039c07193f78a3a153a9a5c7e525a31c6418b52cf845e4682966c2310bca1612942c0a9250a04f293cce291c01495600c8007259d41f6021807f07aa1d1c34f4ef1882a106c77850399b0e10346c2488da8222232714c415083640e247cc69d22c60fda46dd2d10151225618f88cc898b04e4262487d80e601b4714841520f9209e039806f082a3cec0b68f8c903f207c43e86432826)))) (q (q (ReplayFast.packedGroup 6 0x27528eec447077e0ef4a344c7598ea5134638495b8c5e256ca2691dca92f147c223834b077e0ef414084650562525c314864728a540fe81f8e06a92f111ca4ac025048547760c88bbf23ba2562a49ca4114962964a48d2d91d5a4b72a47ca390c66291453192d9260b4424327478f8ada4c143c7548da89a2efaa45c28105f652242238035004a0ef41df948b08ca0ac4303948d068a48e431485a5243d523617d8281069e188433e94530485522e1a481ad03960e72a44c4850c0d17661f985d8a907520ca43480390061932a43c56f0bd6176a927c2110b1d3bb692784ac9017202c335495b83222f0c8ee895a9dd74bc42564ee19dc23bb43338eeaa90b1f9c8d354838f9e1f02a40c62b0c5e2ebaa3fc1cb01dd51f62f585b7178151ee03082b0a8f31f1ca3bc7e5234d51d6318944d149551ce09c8930a60f196c98348a980c622a2a38d2e10ca151be27284e7143d51b627284e7197151ae27284e7197d51a63218628a8cf18bc4e99465a89a273a42ac06310a9518e12182b0a8c32ea45d6945f8c5a5132a2ec6312899516e0f089208dfb093c37e545981b2035c14580330355515e320867ca8ab048c0a554538c0e0b542db8602a3bb13a48ee54518422090aa27c2d50c0d3c1632d8f0514692de65d48bad16f218b4782544d8cb63c162ee944c9e033abc78085571e0913062608619063151362b693069f13196431a92de9d6346b43294ead9d5a154c2ac8f89097a3ac2756cead20da15547c24b798cbe196c5bc530f8cb64c3aa25c1d309c5512627284e717293c0e32c865b17ad3ab625e8f030aaa3ab29f1c0ff27c51ac615c86b0a64718f499151f983b647e2381c1c10e0546ee07f91ba8d2311ec34853ef81fe4fba938c3cb24e1511e08282f0a41703ec905507188e241c299bc1dd266d0db615f836ca1bb03fc86e54458c4a0d3a91ec5dd247942f604e90bc9cbb072c72e5435808e50d26cfc0691b3d4f3e0e193cea6e311f49b8527f81f249fa9b2c2cd26c909e615f82788fff040c3ff47fd82021ff221dc47908750dfe315837ea8870864130508180c24202815c46d20553c460eb8f10902b075c40a42a382160a8aa20c5210fc14d662ee9358a87f0d7c3e8524183ba4902a1ec10f0fd11f5607987d48a27075c28949078b46241a9dec04f27794b060eb92c0a877008c0129439850a03b4220541f8ade1762a08c5950d050d0e04b80990685502624582d501dd37de6fb8dc904d63ec26fbc26704d237da9f8c62106994fae3f3864ea7cb083c8b753d38456179498e53c38596098a9d7c0330042090a35cc6b90006004c9a753a9804200d44825321841e0982963c01307ed495607e8682a4570a3c9154683a4aa1a0a962c48b03ba19dc2a752bb84164f0a930c647095e151426c525780ba052a91ec3d126b148ee496892909d624e28eed4091c0d47060888566a1d30d4c15090e8956b0f441e68ab48a2704c428950bd80da041c85e51bb883e156424d518d8d9e05628aec107258d0516028812102fe0512879c9ad136a0f444d75081854241de2c68211048140ae1d3844b08693f961a983849f07169c9ee4f63842e43ca7add37705153cee0ea834905a604a41bd919b036612bc9e98f398c8e1362481c90304d650e2788c4830a2a153a74dc12923313a0e7418e9b134608bc4da4e9b845208ac4e74e83930a266411889869cbb48ec0d64e23804a050a6d4c121257536860ec8382920f187431191230596097a151c2a311ff016c05b48fb8832115402480f908de0e949f48751230e1d1c3b783d309d2125208ec097023a06fc8ae4691812e01ac0e1869127d123de1d2846f20fe1ab4479d18707ed235602a8429011523062f1857c914718dc2b593a90c9d2276182869a9123178c84d43b58b2a4f92031c06f076a018c4488417082a3cfa448c06f00da368c2098da09053128425f481b840e388a40ac5150359204e0dc88128ac308f42c7436183ca06e408b91ba83c703d40f14063876a102c0318417082210541b093eb20d50d861da836100c6105c40a8169082a4c8409a806f00da207c4178193040601c48038397205a09ac451436180c60ed420a8411082e102c039806f20d6136c29487e11d36158432987ed0fde1e8c3a083608fc301bc039941109b5158603890071d36206a1b0c071200e3f6c13487e10ac1018e1da806d00c6104c2078e1906c2102c07380e300e601bc015801d09b620a41f5851d283e153a1b0c3b500c6103c209806d1c32102c1b08871005600742908fe486c3102c1da8063081e104c0368e1900e2377440a816b026a038c039806f004e13ac47d84db0a4214ec29488251d3623fc0c993af1b96506c8d381df11aa06b410383610fde36a48e0874104ce0e3a414c525103e23dc27284eb120d018e414806d102a04d403780632479204e080915080c70ed4205806d1c4a103470d93eb26420ed440a8117105201b4712846f040601c40368ddf00c60e5c1c98dfb1c260adc082831f038a204c8be482980da0ed44148e1b081a3892414c06d102a059c6dc816501c603540fd840b27d5209e0dc86c1822e464a342c1bd03c90f160e39192876b1b0403993f1078a1b0403983b50d0a40ac20f90288d0b1a1440a86c101fa20a40b48827118209ac15b918d0d4a1c5447948898a3a0faa413c82902d2) (ReplayFast.packedGroup 6 0x536e3189490a97712bc13f843d2896136426d86211b4214441a754618b7a2952996c63125bd249e2ef89268cab10f4a2586550a1e407232ac51b0ca917664e389cf07a2176232ac42d087a09d432a94610c5e4cb45e18bcb17ae2e8427394baa65b18bca26932d09ce2efaa4dd49b17ad52ee2f18f88a65b4cb4a268f89179d512e1db848108814cb62ef945f173d19565e6945f17a910f632a851f21be512c32a851f29aa52ec23282af0476536c11c8b7901464cb421e80390b120c441a9908d297e00d422380ed0705536e86f834d06a2189c188942b035952ee32a851f29aa2de40518465055a0abc17a93af29b652ec1c180eb03aa111c8759494a9770d341a8830f2976090aa6dd4d906f24cb40d692b10c420d4aa6cd3f10cf9512e0758447077a50aea2581d503b250ac1a9544b869a0d44310944aa9af128448754d585f6119415654d38cb615b42ee94d1a18615fa9a5c30526954cb63a9932d299f0b6c30354cd8bba3e229dbc65b0ada17749db532d8ea64cb407754cb8ae253263248628a97b035ca5e54c7a29a136aa62d1a306320c145f054c381d60e0aa60c55d0f421932a5fc6470c5152f60d680db006a111aa5dc021004a06b40758446a9731f043d593a0a96f18ac3168bcc9dd70d6477554b580c623b2a59c35f1dd552c60758162a95f057c26d54ad806a00940a45471a8e2521aa51c631294552ae09c831896f300ac5bc54a9896200e28e4d1c90c99529e69c84eb0b7a32b296dc5dd25b55296318944d1aa1528ea268d28a943186418b54838c7a0d7c33551418c72193a3c7cbcd17b21e3c5e24b7981ce111a32ac51f0caa45045bc54678c921362940c6490b69243e32d856f0c6e1f6448751418c6209d421694672282513451a94672946450421682750c62513452084a114b627dc183928114aa16f42dd8a1914b213ac97c87e50f163c142918a4aa503196c2b7863b2905450651c946729462914a5082752282298c53289fb25ce282c1ad91a7220e4a028a0c4a10cba18c42dd85c7133a287452b8a6513f6297411783cd060e15ac31d91410b01528ea5092d705a60a2c01b844701d64b9c1bd54a1890a0b54a504b798caa2de4a33d4a328ce03b41649452a8cf519c14554a3a8ce0a2c16982d525ad519e10f821108c2163a5bcc275085a519c5bc54a1851600dc22352dda5ba3c12a42d4851011527e27384eb19614ed60ae8038901718ec2f594870f8a1f0c1ab880a8f8b128432d856f0c76521c3e087c50f9e1e4418193b525b152760e981290359526e1af8b70a933139c96f44c18c9a1f9438c87770981525e9a58652a9231964a3c548d8c6a4fae9f587c08f1f1e3c78248b38f8e1f743f290fd1166193aa35d3c7088d4ed60ce834ea60b428478251dda76a3c1280ec64309b13b8e7718d80a0331c5c18b4f67a0323d9c2ab901c975b04e449d49278ade4c1a32ac51f21be09d4216948b0caa121429184610c0e0a844938cfd175a442431891dd289a28d4318944d1496296c5208ead14b1477651c8a4f14ca3d6652284a1244e1e343f391a714c52eb65d68f592213163c881c6230c3a13627acd48128c25234a268bb5179e3ab45e64f058942489a5d6cbad17722f0c5ea8bd71d5b12849138635260933f632392b0924f03ac13f90df15da249a63ac03906222fb62598628924f190c26c8627211a249a576c64125612a8e25f946b149d17662b685d90af9256e2f5837e924f0e0c1a7473b8272249a372c22f15d5195628f948b04ea028c2168447005600d401283bd077e0ec40a58f0518ea0b7417e82a10ea63cc42c786550dca18c45518357068a0de49c886290c661cec5f6944d12b6296c5258a4114b23ab44f3473b941629941c5873f0e761f9c84791130c9e44246a14aa384ea10b41a78621066219f4551863119fa2fb2551ca0b14ca293c5518aed045e29142968fc28dcb111c01a802502960ec40158275085a520437283792722440a372c447077a437ca484655888e0ec41df82a10b1e0b741de94970caa1b941a294688dcb111c1d8834f0606171c7ac86e492b7340c67c8d1312b6304a7acc275085a18c48ee8cfda89a292c576ca412932296a372ca0b0dca341c68e8c1712b633f2372ca4f0dca077c551838f0e7e43f418b822f14ad2a8e5768aa312b62b5a372ca1d133a1b946938d4f185a256e29694068dcb0f341178fcf1eb2155c7e54655888e0ef41df949707620a842c782fd006a00940a5802b04fe09d4051842d28c2274c3728345254e18a42e38655011a4e444ad46e59e0609d41a783030c5e16eca26862f15222ed45e78bc916da12842b7863b0bd61b92a4bc641292531d6782851f088e0efc1de8c750c0e514ca4986210ce60d3a63ac2810a3e111c012824318e9524e3149475868a19f2884c52d1a6531d623282b097db18c463a8305289a2fb2881c9d3291a272c4ea89d7137e2724756cead094212b4884922698eb18c4a3a8c750cb618c45018a0d141e281c25086350ada440c91346b5820a1ad2a48c34f291f188426c51dd8c6251345034f058a3e111c01a83b1077e0ef4216819d069606b40e5949705423cc48ee94910c62163c13a8629291e3c14a4786330c6200d4012814b04ea5134a4954998a5a501c4f35491806a00940a583b1077e0ef421686290c66272c4e489cd2922)) (q (ReplayFast.packedGroup 6 0xf4425f87790f5a1d9c3e1923d08ba4b6c11180a504ea0abaa96c037050954ae3c48f049e6350e479855298ac250e4223552780660a12a92c4e71841548e32d862f1a7a2d5c694930f8bc24c12863c65b0c5e431a644d45f0cb618bc79c8ceb294a3224694930f0942428c3339088a66306b41c18350a4cb0f4432d862f276e1f7ca2685ef0f5a1d9c91e845d08b208cc99880f924c9087e28f821ea5c310b49708a350bc215b411885d307e63e32970cb39167e2cec2ee856d29fa4b842e9551d98322c346098c150bc215b4118951caa431ecc3f1551f8bca08c42b59504aa3b18dc84d551b860a18fc34655198bba178457f55179672143c59d55158cb218d499655138f7e50eaa7bc6590bc21f7ca7b85b71f12297aa88c5b71411543e2db8a4caa1b50ec2dd89d0a62b18bc98a550b8ada17742dd857f149a1e9ca84c7bd2875538e09c8928a6974d2c25651798462534a863c5dd1165160e5ec85eb17a5116e8bc8b06843f116c10f93a729c6431c2c18a23135e28e451b89e1146a27242ef82310ade541643394ecaa07190433c54ff8cb618c49db87dd0bd243f433c86411832540459f54f38c7e18b48d750c78ac253ca2c1c45b043e4e9c86394ff145626e452e89eb1662295c1e882310ad60c1444c8582a9ff10b49d3950328ca4e9ca8294f50ada26b44ef8a2d04620c1432094ff062d541632d862f14aa541452c5503a8ca5424a32865b0c5e1f74a7a90fd2a0626b2a84c65b0c5e29544f3856f0c7e0c143ee889d265a43f425d8318a18f18bc4e389d3139e177c86355078f5a4e82a7fd4ff0e3954162b787df0c8253fe3e186790bd2174aa7ec6370c9d53cea1c8440a9e30ef480e421f88b6087c51e8659139218c451c89af0bc210b43ef87c3287628dca7885b7146953c651c85e10cb218c43ee87ab0ada08c42bf547985ba43ce2f4860691470c14877421f88b618bca7f821f145629944dc85e70cb2228c52b85c128f2298a451c5e729e1087e22d821f0c5e10b432d88a30b6e17048798a2d14ce297ca6fc5df29f143ce32d862f0a3614441a8835712b617843e387e516aa3e2489484e714992d565308a5309ce44824adc9bd12b626da451c45b29fe512c21688a316aa196c31786550fbe1f0c21690f329fa296c52c943b29e543ce32d86550fbe1f0c2168a2d145e50ec2dd8a2896ab195431789ad136a43cc5aa48a3a9be228aa81ca2713be540611894ed860a0c5aa6fc65b0c5e19543ef87c329da53f452d943b29be2952a76c62f0cb619543ee87ab0cc61c84513823129da1f0425e9358914719544da90f31146537c4db54ff8c5e10b478189c713ae268c4e985df29fe16dca7c89d0a9ff274c781842d138e273ca7ec3d10bbe18bc3fd87dd289a1da43d5845d052a48f2a7dd42d0cc553e63ef94f78f8650eaa7ac62f218d53b6118831aa8cb1774a764561806e00942b0543981da036ca1c543b8ade17ac2e953178bc2177c57b50c787a22d562b6865b0fba1eac460421f88b6431c10f8b55147209d4216945f14692d5622d90c7043e09d4216862f16aa50ec59889d314ca26e452b8659046227ac98b8662a8775194a1d862f28be289c49394f38b762952a1dca2d14b250ec4dd4b5588b6431c10f8b551662274c53289b91456295ca78c65929df08c41e890c496ab09d4216851b0caa196ca2f862f14b651c45254b3196aa17942f18b3096ab2d542f38ce8a9db17842ef8b2ea8cb18bca32543b8bbe15b41e892db04620fcc2c1543986025222863c033006a50e210fd43b043e00dc2b0c3bf0762158210fc441218e087c10894eb8b1e170c1f554e980c622faa73c05901715176182945ca9270d7c907539f845e2bba22dc43d2896498422d51e985ba0aa228bc4e70981116e21e845b23d2524c28b944b27e113069cf84c0a857177c2ee8b9ea7e350ac26c838327e152ee32d862f178a2f1c5ce85df28f1524e06c80ed05ea11041568025017147a617d948905520ab42208059006e02e406c92e723d2180a28bc6270a2e0d4aa29c5b713a142662ef85dd19b93ce62ef85dd19d52a8e1e888c121324be23e0c62f1d6119562ef85dd144d143e2f593b688b710f422d850f0caa18149254655a91211041df86472925116e21e86550b82116c28d82750b6e28e42168aa30c621f0466789271a2d1f06318842d0f82249c51b47c1885a33446638ccb290e170c3e08c930fce39aa551d4811732249c5d5445b9e72298c21e86551e72274c28d8a2b08b60beca29445b949e139c5328635141619343f287ef0e321d943bb874108b60b741c5835f13d5116e21685c3149e28741e4849108b62a8c0528619056251761118316a8a75224a294f398caa146c21e945d1e7152662b78a1aa8bb16dc21682750c5e526413a842d0b6e517279cc275085a16dc2e18f39145952664938a5ea8bb177c32d862f28ba298452694718c6a5262a2ec62f124d3ce65178a25145251c45084655a8ba539c79c94e30caa28e43188275085a5132938c49124e15176a738f3929c6195431882fb04ea10f4216945d14560f4453286592975539e52b8f3929c6195413a843d144e177c318842d261e53962f492e6a9c70dc433e851129c3188487354df895e519aa5dc5e30ff61da422e80a50562088c8624f39887a512ca5d84af1e715376513892714a9) (q (ReplayFast.packedGroup 6 0xc648f5922f071933e62ee935b2741143e2ee86310a1e33ec68c8d050a5a1fdc1af8c149687087c0cf8ce5168633e46898d1118e2340c2968ead0c6a18c4336835f18253ab62f0843d16712d0e2168b429a7f192412e4b43968617746908cff1a3e34242968cd31a7e345a690cd211a7f18c42ee865b0fbe1eb42de94d3274208bc55b4d218bba18c467d94db1a3133ee2ee865b0c6e46ba287cd010a1e33ea5a1cd131a222d0c6644ce5833e2722669d43b2276202a657c5e50f8d3226a94843d0886111407592b1291200d41df83b10c4206b4874858e8cff087c1b88c6d0cfe10f4644469b879a1a6a465c8cb0f5d322e0d68352991312142214b79888e00dc5bc80a325ae19e41bb83790c420a1407794bd06a531b61b8867f29b212142ff952d088d067e10f819f21be191c9588447077a1362619ccfd08852cc686193a08bb3171c598425da2de16d20cfc5d90b82087c61985d9033e437c6368523088611144e989b914ae28ac2429489006e00941d8823107a2097412285bb1f923f447ca859514b930ce2ec85c1043e067c2168c3314ca19643178a4f148a26e452b8f050bca4282619c21f0bb2437c21e8b93a9e21112598cbcb17862e845e892711725176610f85d91866067c2ec8a6518da19644e98523166226e452b94ef145531b60cf8a6513a610f432c8a57145626742f183d1045e43125aac575249d176610f819f085a17640cf8a648bb33d64527458389ca0f3425f419f833e087c05185830b82176479885230886111407680eb090a00dc01a8285035a44041a9910b0c42195a2ecc42d18da177464485d90ada17743178e832a1615fc3d3952b16a9176631785d8991327344eb89cb23ba5432636c65b0c5e292c52d8a41261e26d22c1c19f0c5e087c216843d0886111407680eb090a00d42e092e70b764cc413a944d29b9067e10f819f0b0630ce5cd85610a4611125cdc5230f9f110c22280ed01d61214a448035077e0ec497393310542163a2c1c21f033e160c29187ce96ab26c48bc8a408f9f110c22280ed01d6522401b8035050a4cc40d68351072a159a2ecca5b22f226f22c1c19f043e160c2ec85230f9d2d263d5873e954715b4117857e947f01841f747cf885a110c22280ed01d61214a44803505ba4b9c51f87cf191128fe32a94da8bb3087c21e842d0886111407680eb090a00d4973942b266209d42ec4583833e087c21e8443090a522497382dd0b06196c31787c70e7a28fc63694f5191528fe1c7880d83be159a3e7c2752661160e2ef85dd19d9067e317821f085a067c2c185b70b861f3c40689bb14a251bca7b480d8b8618bc4068ead1366285c27594f6901b18bc51f89b109ce53da3e7c65b0c5e26f4533913f16a91f16a46943a8d2718dc31c8c328b07087c69f819f0cb618bc21686930b061f143e7843d19c6177c2db87f52a1235023e7c62f043e10b421e8443088a12141d885b70b861f3c2508f050a5a1e44406880b214633c2405c5eb0c7619a23e7cd2f19b632a42f583c9092241ba3e2c7c50c5e087c86f842d087a110c22280ed077a16dc2e18b490f9e177ca8a84eb195e2a8c40547cf894218bc66f880b0bd61f3c4874b4999a62d0e2ef94da8f8b087c21684e71d5a10f422283bf076216dc2c782230f8a4be43f287bf19ae525c2f594870f9f0dfc18193268b071a4c0cf821f085a10f42218445090a0ec42db85c30f9e2eec5e28ba30b062e5429683c920e51f3ea5d84e71d5a4be45cd8bb70fca177ca894693833e196c10f89d7087a170c3498cf7198634dc6a385df0792139425093148d27087c21e844507620efc2c782230b86196c3e78ce5196a177c27586928f9f10f410f84e70cb611141df83b10b1e088c3e785df0d2718bc34947cfa92e0c14606478f860a471a3bcc3d126211a6ea838779097d067e3c7821f085a067c5a487cf0cb618bc34d95230bba1fd43c48f0514a11a6e250865b0c5e18d47568b430bba15b486387dd2a2a1a6c25e87ab1a412d0e32d862f169617843fa95150f7a50eca5347cf948e196c3178635168617742b690c70fba545425d87ab0f9e12f4690c31526b12d0e5a18d210bc2139ca8a4b499692546432d862f21164c145e2508b9d5a27325a4d5190cb618bc5d994711775067e21689d71692299c250865b0c5e0ce452d85dd276e517c86387dd0fea0b0409b87e70f12140c96c847f0386067c36f879929fa17e25a4c65b0c5e349469b8d2b1692139c2ee82310d251e3e10f878f1a7f0beca44843d08851e3e10f8d3f0f1e10f41468339085a422c79c92db1a7a499467152db9e720a3432d862f25b64c149328cdaa5b718bc694938b19d5422e845909929b5422e31a84e725ba422c2ee9514a11733543e2c5df2a291e3e69f821f087a437c2168443088a50ac07683bd0f8a2eec3c78aa384ea4fc23e2c62f15462efc5ce8bb309424b6c2758b8f09b64fc46d085bd04ea1f145e04aa38c6a139c845856d25ba2a8c5cd508b89ce18d496e8bb49a7f087c4eb843d0cb618bc86f842d0886111423583bd1a7e354467b8f390fba1eac9cf923c9a7f0ce484590991a7e53d4672508ba11654ba890c1390981422e14685dd09ce196c317945f0fba4edc87e87e7058244842fc87c922f646fc104908aaa5f139c32d8ced0bbe4cb431984d88f83139c3e052db8bba) (ReplayFast.packedGroup 6 0x4b9c3e7819f18d2178c643419f8a5a469ca0d87e50fce0d7c3d487190f16067c91383030c2a0c5c6168c090af623023e7c6350cba2e6a2dacd231a76338432e85e3173618cc31a92b11a890efe4058aa316f2111422187cf07620efc2c780eb2562522431082a10b69202e5bc8aa3088a00dc22183bd006a03ac86f81ad291e30ca3fbc22f13391e4652b85e51371097612e80bb1546437c2928b928b9f08c41178a7484bb02ec2908aa316f2110c67e825c8b6b00d4645425d95462de422283bf006e110c24280ed0b9e437c216825d17762e8c5e28bd90bbe14b46698d3f17a509765518b790886121412e92e70c62111401a80eb01da173c216933104ea16d4a2f8f39294652946758d3d168614b457645b595462de4221848504ba4b9c0758445006a03b499883b1077e16d2349c333073509765518b790b9e111401a844301d606b42b08f39006e03b41df848521be028c216910104ba0d5c3c886310cb61f1c349880714ce297c296880a8f2334bc3c88d368f9308c41178a7c8b9f2a8c5bc844319fa2a8c5bc895b0176173c290844301da111401b848525ce0914a1583bf006a03ac86f80a3085a06b4880825d06ae31b43e4879117822edc29687f68f931f245834c6d979e1e445e445b58b1e0a84303425d986618842da825d1ec60b5c1a84c3386a60d3c607c2d3050928163158eb092b72a8c05d8a050a4a110c24292e718da14941228443090a4b9c222803701da0a141df803501d6437c05181ad22020d4c1ab862104ba149424292e728ca18ac32d8c0f22f2256a607c62b0fba1f9c8d3864f0c6e352a502caa316f2110c67e85cf817614845518b79088a110c07580ed085a173c2b685dd006a18ac5a145cf95462de42e749278922156a2e7c42d0b9e28145038a0f140627fc2db852d0bbe334c50445cf888a00d422180eb01da18ac32d842d266209d449385cf260e182c5cd45cf8bbe195451785b70b8628a450885cf1cd52e6e31591ae924f289452589272a1d2de629280ba96ab08c45394b43a66209d49834b1f8c564b7a576c61521452a8e28e80ba8f9318aca69822b152d1e3602f83ec8d27196c6718d4129be351a33fc6350d25173e2f587e3211e520c4ef450f84522b72281c5dd0bc226d221ed34b13cd067e296878d10124bf488f819d25fd02ee0cf80bb1471087e1af9088817702ec2e0843d0176067c672821f0cfe16ec281421f99ca10f405d819f043e16ec318842d0a1e17a42e7945706ae18c432d93b718e22ce456485e10dfb0b9484445cfa76e344c6388d0d18262ce41af91288a1f50e45bc8503947a18c421695170bc21bf221ec43d0176067c10f842d08862bb42dd85c10b9e171c2818443090a16ec97385c10a1e2bb421686fd8c62196c37e94f90c6234348bc8b3a8f2317aca1d913b26cd1bf63188d1322f22d022e7c21f088602ec2228035033e143c2dd8aed01d603b421685c70a0618c49988275289a4c1c2b78d0c8a1f177c2ee8cc88a072ec45d48b9928562eac5c5943b079652e205dc19f043e437c21685030cfe02ec122850f08c2148c2db8561088e522416e87c90f221bf467f8d1f167e34242e78d168f23088c88446fd8c62196c37e85e10fba1e4487e94ec8dfb2d045388b0d0dfa2cea470cb5505091f265d28bb115f22e9c5d585cf8bc2173a122c443088a121497385608177140c0cf821f01760914318850f0f9234448bc8b3e8f93087c287819f0c62196c47086390c9e1f943d487c90bc21f1a3e4cb3914e21774551450fa9165352122c0bb0a0619fc0cf821f085a2e94a408baf17622ea42ee8523174e14b46698bab0b7a2e2c27894cc8177140c33f819f043e437c221844501da121401b8035004a0efc1d892e7050a272405d8d1125ce2cfc3189178817712149739465085a03b44e480eb0cb602ec0d683530606188412e87c90c621f7487e83170632159c11881f5276102ee24289c901b64b9c05d8245163e18e424292e70a1d2c7e6098c1b1806303c6088b0d046214b47ee8fcf08aa3992470c631182645e4586450f8c62519428747c996722d043e48b3a8f23306c60a8c0f1822173e2968cd28a07067c10f8ce50a061e4463b8c89033e2f9c9d38c730ade18e410f8c710bba30cc21e85cf163d1e462818ce5033e087c5a19529087a110c222848525620efc1d892d70c66163c1ab822329120b74470879118312d0e6728503033e087c619843d085a2d0c68885dd29fd2d0e9d3951d0c722d0c2f492e096874b5c5bc83570f23522416e86958d2a193a281c21f033e33942818791043e10f4a944791885a11141df83b10ac216dc2e1858f1736088c3c88cff1a3e34246678d170a5a177c66947918c62196c3c891a70fca1c643c583170c322d0c2ef87c6968733149138cc68f23196c6858cd11a3232942ef863709e24cb2281c19f147633943c88503033e148c69047c98c6a17749f5943a8f23067c51a4503833e339410f8b430a0631e463b86350bba18c4287c65b235d140e2ee86310cb6140c67f8d1f1a1214b43fa908f287e3062281ca31085a140c287452b86be2382281c56d0bba18c432d9307276e1f7416087e70a06469c68545038c621f743f38339234e18c43fd87910f8e1cf43ee90fd0b2246bc30687c90a0614ac2fc47c98f9a1cdc3e486d90c1a183c31c85030a12))))) (q (q (q (ReplayFast.packedGroup 6 0xb2414354818ac21102a32c0ed28c951c61728272a2ab03a48aa546f9bde4a52a32c0db060149fe024927ea89b074c09481628faf00cc3eb5449876200e2789c4450ae60ec42c74eaf804600dca75487d9e263abc43e8d8ca877464c00787a4a8730bec1584f13a866368c0b98f12a867059c0b48db8a0eb11dc83a53b5832601bc9da542b85f60aa41ce942785a60a2a13dc5d104f50ef61de843ea837122426d533180de04b4a544c11982213c4998471b8e360c5aa02c63129014fee16b825ea7e34c6478284d8a7d70b6c301535b890e10225b0d35b16c14c2631e930898bf317c1ac8c3892830cf44a049698c5625a42f09490a05337e481284112051414681a90510cce414a9dbd4ed23ca4c22998cbf517f2139c5ff4f2f957a2b3c2728ae29ddf3cbc7774bf1a6622fc25edc35b17b544a631791289b830ebc9ef4c7798ee37049fd8f92a73f08a41375399845246829c5c1dd09b52b46568882915b544a61ad9128a6b7354c13b8c5ea0c318aca6b4b219646139c590504b96522d442728b3e9e9703ac2044def81b2036c301490f8c56243a63bcc771bdd351e16c825e9937351c4b284f51935351e27784e712cd342e0349426988307846844bf198820d8c5f84d098922158a682cff51f8209a4703496b9a1625ac8308d0899fb412c8248ff5206a411470390531e960b142ca81c121b93206198819a98ef09b41338dd298c7351c9ad8d04983333f460c4c6198c2319463b84e51901318663084eb09ce318a6a3ccc31a3e13946a3535b89d6139c65a4f2fa6b63cba9c2d03520360e247bd535b82d2384a6f7cfe327f637ba61ec31307651ae603586b897cf30f41b18be6a6630d7c1ad8be2a64f1c9c404531b824a049c314531789620f02888d11129054c5612790eea61f18a4983c12b09bd3506571824f1a814c16a42917ea5ff0074015806d00e60fc4215497592aa13dc5c5494992ea13ac277894892eb2c8427b894a92d325d427584ef12d125d665084f712e94bee1e68b30862b0c5426152eb930613b466145858b0a0c5a970c4df2532136296fc56d27250efe11883bea5bb036406b8382a5b715b42e95271859a0e0a932c35f0715447e1e8911e9d030dc4952470d9d023f3214fc70d053d493e3af876ca23f0f3464c4bd586ee17fc33d4bb986ee2ee41a647899efe2f52349c65b0f11067e0cf857e8abb1f8c3f6908f0f46447c2ae835703be1a4a401c635100547ae8f5857e913322649ac523d82ca0cd2913c105092d47ae3d69432a3bb52e489d478f8c721e3a59ec5e50bba2cf28e3c30529552d561178b54a35f05a4795479d8f3a15728bcc6b70ebe40aa89fd43f22234444a76513b8ada1752749c22f1d252cc632d8b308e1b1c343d8493f845624fa749d4ed10c23a4a890c65d0cb62d1a88bc231221f2264749510b8cba196c69351098fbe15b49cc50f7a22e4c9418c50f1849e1662863c867062d11662a98458a1430434048469b89ca1a6a84bc6412691422e31694d2a0e7196c31790c32479418e26e84df090e153a830c4f319453f462768b8e9f9f17a41ab86d49f1312c4a5f4f818c563e227bfc483088521ee30c8aec90bf04e443d885e9efb0d4c98d834e90170c14114880a9eb31f1c403866897870dc45e14f318cb2196c6a94f0589061102758c65b0f8d3ab631c8b6e9cd70c145eb4e6584224d7a6a7c4ef2241352e3238b849a8b196c2ec4d3f8c724bec4144ccda1e219325d0cba10bce177c59e4ba1999a17845954b03a62e2e845814d33804600dc1f547cf8cb61f3a5e5cbcb0e420c5c309860f25bd33862509384969f2d3c2ef85e116592d3e67085e7169d342e685896a9a47139c27584ef12cd348631c86371829344e86f84d89a1713a42768cb29a0b342c2788ca499fb309c2728bfe98df0c1431c832498c331846374cfb85ca0e2a5e2ccfb172a2f142728bae99f733eca2484f1171533ee5c784eb174d31862788c60982330442758bf892d725fc4b584e512ed208e031882299eb30d41a64ce5a256163a669c483090a540a5d0c5e7174133161a78351014230d2644c09f01420d42638c4a9297d31b663690610ab23e02636c5550aa63df2634cf7f20be155c8314c35861e0c4401c42218aea08825e1c351069e02843108bc297af18c48874bd5a1be110ca5884e297a753845c24bd186ae19f25e5c7ef25d52f0e1b8910106a22ee616a867a97270d3487b8628970b0dc433e47898fea1e2484b4b79876211025b8c30f0aea18a25afcb5f0bbe178459a4b5f96be179c67a4b5d96ba177c2f08b3296bb2d742f38cf2968750143354aed84520c5a551c223231d256e10a823c90174b4440347cf8cb2197469a46e5845253b22ecc639265916d61d88444885b12a480e43bfa34e097684d87e50c2e4b420cfc60f113102ee05d852104ba10b45bc819f077e16d412e8b79033e2e841df8bcb0bc62a8c221848510164b9c5e18bb90cba17645eb93a717a253cc5b845d98c562e1431a852d0cca526c33645b597aa16ec2ec419f95462de422283bd21be09741df819f203a18c46a68d3319e6178c32e87dd21fa30d437294ec833f0efc5518b790886202c12e85b519fa0974551819f1a6a349c66c86158cb218d42bdc5e31735067e12e865d033e33d46a785e3173618e461b419f9546110c242825d085a) (ReplayFast.packedGroup 6 0xd4c0ea834cab1307b42b35587926a28dc09c89d0ab0b075c28681ae975b2eb44eb4c7998f224725efc35b06be2f7a63cc99703c226320d5c12f0355313625e840f12c92f6e1af8bda9837306c626835918f1560e02a808cab03043c04854c988c2542a349c5df0d25441e25494c8a10f12b488390869f3f3e7ca1f512783fe06626f0c2bf22f936fe14a82911d6d35a61ad91269acf461ca6e4d659ace36fc6b2828f1ad136fe14882951b7d36f68c383f89acf359c6de82971bc155fe2578518aafb00dc01a8312aaf704fc0ae81969d2717747494cc5998a0a0467a4cc5807206a46625579855e55de08580b8aaeb15149255573a3861f52968d2d10c2e16020cfc5e3033d55c61c99240aadf134c215556d88923c129bdca5b045e26825dfc63926f653b22e7ca8f177e08ac57e450f8b9e143c5a5556b8c2e0c5aab4c6990f75559e1158af8a3e347c4a6e55578bca555a44ac6ab1129559605982b0aac7458c3a2556188de42a685494dc91b703e4a6e844d11b51b060e286c0aabf03fca524b318bba2cc2978c63925e155762a592b0a8db3444a368d3caab713acaad4cad995a51b464e555b89e2340aaacc3631885535651d813913a94e7e02694d4a26f041489b50f18c7e43c28d5d1ab273d2f4e0e881cb17a547a61ac9087071609d48f449138bd2244aaabc231033d4c4698892f6a2e3448c8b8555585020d4aaa9cdcb082e3f4a937c02324dd554602b80beaa9f08bc0cf554d8836409aa4bc48b292d54ae323854d0cf90ef625783bc8abb093c2ae41e78aae079a174d52b04da0ba21dfc6350bca0efa8bfc52d22fd552e28d81ac95e72c64579822f14d934fe2738d3eaa931c4c176425985860962a08c47d2821551e0798080aa8b06ec08186bea8070b541454f9fa8063e7aaa1cae7152a08c453e4bcd845208ac5e65541aa822db41148b10aa8308bc1158af091d317444744e8b9d1603baa95c0412a55502e020807e9e5b502c0bc816d1e5954fe0198142aa7b00c41f640a7807a029aa9dc2151e1554e6090953780be050aa9ad377050554ce241851527ad54c610b9220aa5f14c408a91db89fa06b2174d1db05d154b615c91588b47168c314552b84da01f2a94c6a30f0a13e2a91c03d00fd5476010951c86830c341a04899933222644ce5137857644dca1a551d806a0fb261ec037006a30f2a8cc1671c751d363a686b2aa2f293449a81e1141149de5108a170a5a2852636c10324ed31a66368c68aa2b27944cb824f1499352610b82d122dd343669c8d0d09ce3522a89d2d507f2543e00980192231543625484dc94a7283c52981e11275241e48393790b1d4a36209928caa170ec4782455b88fe11cc2ad550780ce01a4194468b8652541c033868a84bb0b64131419f84ba182c0cf425d84ba193a3c7c6310f1d54262368496aa0f0c9419481c523252d46241843e929b189c31084dc8e0b1c144a684e71295254659f8b5109d22542382c4f509de2cda19dc4b309bd083619d820d0e0a46faa58c56d0f5a1f0ca58857ea9ff0bec1ce4d13a17e344aa7bc0611cdd44263169108a76f18f49db5255856e4952a7acf391a9a53ce2f18cf2a3db01948f654f1a2460982a77c5ad2555538623d93e8a9bf11bc9f454dd88ea0eac1fb54db82522052a6cc1cd030a07ea361c03f0d85535e0e3815aa9ab0e942079441897a0f4a43bc0fd0101080e351807e81cf190c073820310c621dc43884f509ce5354a208824a9ab01bc03683310331534e198903490ef534ca1480e7109e191c319864d0fc6423c421943f10ed4fde18383408abb0c3419240e78aba191c07380e327ee4d1a2aec86329a653549a385290c8e190c31994d7104a20c4273855d0c99535ea6b806f00da009c00e814b0325535e9a381df0a5218cca60c85b09ce5302a6ac86329a6038c06a806f00da009c00e816509ea05240fd887ca9a7190c43854cd8c8e01cc03794bd895e151427154bba9064c9c877468d8cbe0c1c34654b99ba61654700414d829a166aa5bc30d06b20c92a58d13b044609d415454ab8c4e137aa23c5b11a8d4fbe23793eea86b0aeca23436d83820db2413c167104d41d62949074a5b7177496d513b8bba44ea9d0c5dd274142f60ee90bc81ef03dca1a4c538cb2314a62ec65918b9529e31894b6913b18c444e488180d22202280c65d0a0143d603490f48d53019c354517d80ce45f282ec06720b950661349418a29716548a583b4a94b106c021807ea69f05b49f78415219a055400b8005269d528e04b8914a93f014c88e4caf8c5a32ba9bec62d26f90bce17c82f301dd2ee633d82d517720d4409781aca5e34bc432752f38bfa4bcaa4dc53f2561525e167936086eb0dd41b980ee9a0f14dc650d49f194213c4683548f9dd2381c0b48f2ca91b14b43e84c9180aa023a60cc61f0c4204ca358c0f70d61130e25084c29823304460c4c5f98be3242a45cfeb04d237f2a43c5751d5d51260ae8132a76737bc303500b855e0ac417a828a9f63061426d4fa9839e3df214ec27705393e9e13b93992766175262ec65f0cb63172629c65d0cbe314a624c5e70bc231225f6c64917d939c604f80a106a539867308fb105223e9a72bd0091cae3e82737c0a32891398e731900b1ce20a547da4e639cc60a3c14b8e6e9cc7398c1488fa8a90b034c06f8300850f)) (q (ReplayFast.packedGroup 6 0x43c6b18e4501e24d3a6b8c0f1021e358c72281111c62420c71a803702da06e403280db0812102c62f8e47281639242ac869d0d4646543c986e92bc614cc6b88e3d0cca0e1c96e55eb88de11c47208c5f1c91420e04c816d03720af41348805210611c42398e3b1c7a39247258391248151660b2816d2437058c71651bf9c62391c0c9855909a6392423881bd0a650ba615a828f05d2486c8df522d838e070c0de8e2d1c5e38c49169217a42e358a8e5c47123953d760398f5ca14f44bc7194f5d890e077499c834928b10ef60298e3304ce38e47ae8e3b021e02440c78e3100d2015471f80251f06392c1628e451c5a06e404881651c8e040c85384190ab211cc721848126321924a518e2f2876125422493c5077a1372a1dc76f0ed61b34a1d50a788da026c0818427215602440468e3f26ae00947c18e4b265638d403482c51c76061c7238e2d0ab210640dc90a6a657109c2d6932b081157a600f80a301a6390c0468e45084e578472055e780da043c07755e583760ae43d255e381320afc8c555e1ab96040c6b3876f2b5a391aaeec6051c9554c615982b5056e0aec71b8e352a62392aae8c2b708de01ac082848b090a3924721809b2ba238c40de95d7a316461cae594dcaba3026c237806b2b9653748c3918b038e070c716922d1c5d485eae58e39020a09b402080810d3a458c90b8e352b6e574290bd5cb1c720414136804101021a9438a869d22c6485c2c895cf2ba3392c24294dd1c85573e71c826d020a0aec13282ed051e38da90bd1f31c861214ae48e4aa42b04341958d632b9609b402095d4a16b0e4471d46ed88e6392a11ad21501b6109c01b85ad08110476ae78e35056e043403590ab1c8e38fc1d28e3b242e42d4719803b040e099c722846f020a537c08e87510eae38bc8bd86ed227a095418f8e3d046a0e4c9948e36ab9f565c72582d90b52097c01195ceab2f17a4aeb8e2d2b2e38e4ae895dcab2f574495e8e3f08fa391c9f48757227a0434871809122ce38cc01195e10596565aaf0ce35058a1654103825b1c760c7c1cb8e3d2bbf073c95a55dd821a459c08688d51c7e11f401280911c8e102c9f48e45230e04143b784970936112477f85531e0a3922aebce4503060734aeb8e39256a576e1cb8e3aabb3199c83855d79c9611f4086818311aa38fc1d295cb07ee461c3b781cd020a126c2a881faabab03fc04055d3812257460c78e3aab9f42d471d55cd820a126aae5c4131c8d48a614792288f9745c471a820f0f96461cae4859104c1572620a95c788fa0feaae2d3e51c651c261608708ab870eac1d38e411c7e57062129582a84b0264a1255bf9c6e56f69948e2eab77099cadcce331c8a45c62ca847d020a56dc6b18e3b242e391c71895ad082645c43b740198b2a11f48c386f307f200641da55b7820a0b1413593f7882a5042607c1b927ed081615b80692232427c102820b051a303c71b55b58f321dcaad9ce2d2adb134c72454db9c62044c0dd928f1c794fde2698e2c8def38b49a686f6a7db4fb471e81c1038a38bca6d8e2ca7db120c788c67727d51d762378f110f961d748c3876b07f2489c1d1956c9e23120c0518071036a0aec082846f0bf219949f683f9230e1dbc913849b089215447828f11006a38bc0e081b7037e38f47188e2d05ae03bc6d081f102c54fb61d18f050a3e42fa992cd9f1c754c061368e32a5970e2471e5171a30e0fea8a5ce470826391283ccd631e77105c7234d9f9b3e38c49188185025238bc0e0924d1c79367e0db81bd037638bc7248e3d289a05940c384d31ac6391c72084171b3e461c8ca93ec9b3f133426a87131b3e45c471a4d9f89a63cec71b8e41289a061c6b18e47082e05946cf8e4b24820e1c1c88e3904d60bc26cfc07726e20024965407788fa16541058099058a01bc034914b07f209ac1348751230e1d6471c8e330d4e01dc8c5907902ca06147cb807f1c6238fc01d81b7037a06ec7178e491c7a027c09484d5099a0e4410a9337076600e203bc0fb00ee38c46cf8115246141e6a268e2f036e41ae83c8e309ebb043c71280908f9b0b1c239840909a616447248e470cce07242fc90710f2e1f32712c1871c7516962ca83a508fa0ff211ac209051e08d48df930127ed167e2d2859e9a47108c7c14cfb99f64c945764c9ba5e6181a627cc4f1c3610548354c4f881a104471249718cb6313a4b5c96b1936348c27b84f112e13c5e2ac85531eb924c6496893109ce24e259ac5e50bc62cd2681c4ef09ea340a62fc4cb09a2448a61fcf7b1b6205c47874bf197e2317a5f5cbeb06c630fa746c56b0b3539360b8817702f23a326cbc4af09b935f623892a092a335f40b58d96852b254414a828f1ca1254672682911e2d1c163828950ab632eb44bc55af82be065aaccc91f135e04e44d14c4f8cba197c627525ba6ae3bd277fd25b1dfe1144722525b88aa112c7214eaf81fe496cacc421b806e086c75783f08a8f151c27048278d9a209aad6c46f0ab2104c24d55ab804a10226f0c0991bc156a623992a0ab4f06e40ac55a580c20fc29c0c0f32701568e1d395a1889656642e8959f8eda1d7c21b559d80be052aacdc057029556662259508ab2f16f412f559582ba138a950c0ff25411a163748684ab27453c24b559184ca4de4157533b85824ceaac7d15120ba563600b83f6ab17) (q (ReplayFast.packedGroup 6 0x16549e18e34981f10348c4427b858209ea46cd05d07ed06ce0d98691804a50f471c9531023a38c408083b71c86026c1d78e3f1c8a11a477f846d1c8e156420c849511b21dac60787a483674d6c0d985ad1c6909660da82b3057645220d9c48709a638b4265935b0b22047471881b51c8a1a441dc85a72196392c16294a31a8609647178e3d077a0d1c097808d27aa06ca8a4d5e71c7109669ad859109a638b40dc82591c7a0ee4a1294a31c6e3d7471746919c8a11cc3484259863e463412c46919f06392a2a3c11d271638c20dac5471ac606d42058e4501ae391cac184191c7d151e0da8e450433107c72341d3a94a38fa0dace47043238d472281b508e239240ee8e3d03b638b40e88e3103ae4cd43488e4108da390c1dc855902de4ae43698775093a11242a341b59c8a06d48a48e3103a638f40ec81d503ba38b499a8e492716464c36982358eea1ffa0e9ce45077208d40e991491c62086471a8069036a0b0c8b58e2d03b6472c724516b843238d472283b90586350a0e9ce450772086471a8097019238bc0e981d51c5a350c71e51499c8a0ee410c8e35036a04740e681cb039e358c7168e2f266a38f404b82c3063e57dc8be4c95abba38e21dcc0ff020645aa11ac5910d22390411a8d63084e047471886911c82391410c8e3501d6035c2049319004a0ebc1dc8e4308d2022c04d935702ca057c71690f51c7a07540ee8e2f0a32392427f8c94846b4a2c10c8e350586094c1268e3d2bf6452411a528b8b221a4472080eb2516569e9558e3ea51757dc72282191c6a01a40da8043294a57d434e824f0d921e9404b800f1c5e054c0e98e2c8d23569c34847f9881a4a2a348ce450ff238b40e68e3103b639242ab8e470ace1a44209815f12cd569e72287f91c5a074c7178097036a086471a8069039a38c408181d91c7a0b0c0ed8e490816472a348c7f91c5a076c72481d90d2238f24c5c74f07f51fe67238e4508de086471a898b1c6204740e581cf1ac638bc71e80ff0ff1262e72281032ba605bc10c8e352b4e262caf655fd82ca02428a4d149010557ee0e781d91c6205b471655f5abee086471a8069036a45cc04b8e2f03a6075437b8e3cabdb0c7c71e54af85164a4e2238339252548a608080fd22d738c408e8d62931706d40ec81d5295e38b211ac1cf03b20754718916b1c59086610c82351ac50866afb898b0432073471880fb00ca076c72481d91c7a48a40da807d232a352471b95e3244311c4722498b81d20104ae24219a45238b410c8e4b046a358cafb95ed131525062d6825e8433488411a82191ac638b40ef816d0326250210cc20f042e38dc10c92291c62072c0e78e2f06aa38f419e86052be738dc7198e3905560a3c536498b81d245bc71881cf1c7a072c71792290432085c4c58e36a95f4cd48c94235a45203a48b78d49043238dc11a81dd03ae38f4717898b86aa0cf44c5423581d245bc06b802322ce08d4a57522981ae03a4af98e2d2bea48a48b780231c4b38948b355f581ae03a40b295f71ac6459c011916eabe7035c074916f004657cc0b291672bee358aaf9c0e904c616b407482630b523904074916f0046035c914808d1a9238dc04c81b51c9611f4160840b023a57d4718538b82de391a915c47d1c9548a6074826301d245bc1078e331c7648a42dd8330a453358c71d826d1c720e5c1c895f31c6148860749220a3f707649c549419ac606d41078e33008257ec4a08e3d039e07640ea8e311c5a4cd407d91fa9283358c10795fb042e38dc10c8357245238c40e58e2f06aa2502914c2171c6e358c10795fb1c66010407d807d0d4a1c549159228abf738cc13692288d23035c07481652bee358c8b380230d2257e68b78e348d23391cafb8d63023a38c40b78e2d03a638bc06b82c302f2358c0b288d51c7e02442138e411c8a040c34855f79c8e4d340bc81cd1c6157b66a48e3705820264074916f041e38cc0118263036a035caf6808d046a102c720847d2beb563c0818e44abdb358c402847d2bd957ce6b180fb1c7a06d4074806527ca35241318e331c6e16b42d48e411c9611f4af191951e76502a8b5d16b1c5d57c66a480991c6d57be07f91ecabdb16b47204d718582392c15a8e390b5235c2af5cd491c6d574ead687750da5565e0889222a7d311b41d38436a27311bc3b7918727d1047689c8e412b2e392c08e9228a33f11bc722411d823a467c7165139884e44e2a25d2b3081148a63028e38a2730434ae950db85b63e0c244803101dd1f3619e81a28d6b392c23981050b220acc07684030f9a38b403381c51a8638d41688e3726ea1e642fa85f90ba2199c7218e490d6a437a6a1c1c500ce0c7c37a918b0d121bcc00a825a8deb003c00886f49a0f041415982d705a638d471b91712b7638cc8bb90db24511f3620387cc8d6b101c68384d31c5a3c142c885151c5e350c71c8e4701320acc22486b51c89350e15982cb059a38d471e820b063e350a35ac1bf00ce041435a943109e6528a6a1c25b0d9e44e2683ce4b08fa11fc23c8e411c92390c72384032896437c29285370a8a16ec63185ed1a0e32fc6a184e51a350bb615a828f05d9420e722846f08e255b47204d71821e358c0888e311c8a03c406c90831c6a35c4af5825e9ae303c40878d631c8a044471890831c6a0364af68e411ae2097aaf6c1111c62) (ReplayFast.packedGroup 6 0x6d419080ef01e2032c71a81291c5e032423c85011c8216542d28e31036e14d22d2c0f1023a0cac2cfd5cb2822358a280c59f0cca0db47258479005a009c0da832101de03c40658e3500d204a47178097025603248728e49038614022cfc36d1c9611e40168027036a0c8407780f1063a38f40658e3500d204a471780970256032408a859f1c8243941c28e490672070c8af93ce8b3f0db472580cb1c6a165421d802d004e06d419080ef01e2032c71a81291c5e032423a8535036e38c408e832b2b961a0c6b14535a296544a280c4ff24321e5c29a443b805a009c0da832101de03c418e8e3d019638d403481291c5e025c096812b019200d421d8e412196102c21184271c7e39146b18e47008609ac71d8e3907224d9496e8e31036e4174658869d1c921e9433b86ec887700b401381b5064203bc078831d1c7a032c71a8069025238bc04b80c9022a00d41b68e4b0b2a56ec23e8e392bce4d946b18e311c8a06dc71d921921ba4a5c8b692931c850db60168321004e06d4077831d1c7a04b4095859f06da38dc301812b025a167c01a80330ce618a4142857705fa1624158436d806a04a4095812d064200b401381b501de032c71a859f2c0e03c418e8e3d00d238bc04b80c904ea10ec33b8e49038648643cb836d26de390a21dc1b51fc90db60e184ff27d6199429a4321863a38f40658e3500d204a4717809702560324235960306420db421d8e410b4a392c24584850a0239122d2d5bb1c7238ec1a9929688770db40658e352c060c8471b820b08d6036c18e8e3d00d204a47178097019204542438481091239247218e4b038613fc2e886bf0dba1d8c19c843b2b86358c1358e3b252e38e21b6d603064238dc0948e2f025a0db472084870902122472485191c86392c27f85d115ad0db672280cb1c6a580c1908e3708d601a40948e2f012e03241b68e4b09161214280ce491c86070caeb436d841611ac0948e2f01920ed42ca86f9284a1d640e1836d1c920eac1fcc4831c850c8623580c9264a0c84241803301760a2a1b6c46b2b960fe2190c1291c5e025c064846b019638d4034921922da0c84725918b230e04540198e4305160ce49e78e49090e39042ca83ab22960fe2190c1150066122c2428e491c861b849e7431d825238bc095811500660d5c2d2960922da0c74245848520f2392218ec5a5025a04ac2cf960922da04a471781c106ae04ac08a80350066582c18e8e430b6642fc71b84fd0f990c7601a85a52c16580c0948e2f012e03240e080cb1c6a01a4095812d2c0e469438396090e6e45b41ab8115006635542d986031c6e1994338820b067a0db413c86290e06068c190831d0ad21784280560b825238bc01a812b2c1245b41ab8115006639249b790799c864f3c19e9078ac0f581c72484772c02390ab04d603025238bc0e080cb1c6a01a404b80c921064862b03ce4508de58162698e408b4b1694b01c3b91c8941e62d98e368b4b392c0948e2f0382032c71a8069012e0324874921923161e5c8c3815d2c0639042d293711c7e102c6489078ac0704a471781c109a63924723866720e23912874c12b025211fc23e8e4921ca39022d9c34f051516be2d785b30c511b8619c828a8b4719242d140c981920acc065c03322dd03261598027005a00cc0da8e35056e0af471c8e3701921d4c14240c99c6a0af471b82b300660a2c1628e4b090a390c2448e410756122c72480271c8a0af471b82b71c720b0c71e80cb0192045401a8021005a0ce461a83491c5e13fc9e786db0dc21d8c8158e3f21d238cc103868700824af46b15601890a4dbaaffc0cd1b3d567e205855308e21dd4ae64d7d8902569c6be8d629d37071c0e181c91c5a38bc71e8d7d02ca3a6a6bec0431983154c6be4cb180ca154c23883b90f4a1dac400928b0892138427e80d08d1f317c7248e470aa6392c10b8e370582026423983b9006e008c347840929de102c2138e3f1ac6019465390df095e448c26b8e2d269a071c89a94a4994f11cc7218eff251617441d3959e8d1f392c71b82c101320ee406d84810802390c2e8852f011a358a297c55308e6019420f8cb123fa146c6608ca7093614bc34755fb837a472aafbc5d11c6d57d62398e44abdb0ee4ae9c21900fd56a623982c7231554be0348e3701321a743d28e3b20d738f40e28e2d037641aa43bc26b10ed537e720840b1c8e44e43ff54db8ede1ffa6dece3f1c820e94237806b0146102c1dc81b50906181472594db1c6210ac036810f2bce480490382cd1c6a38dc71e8595037636f4af154db823a10aa95cc79b0eb238fc95c94df1c814ae6205855907724ae47248471037a4f5624a8449259745ac27052b99c7e156421392b91ac6392c02181792b514ae6205855903be0ee4244807305ba109c2d392ab1ac6044c71f8179294a1a8c35386e90eea4a2c05194db251e4b2c0f4528b8772390c77f846d0929463624481b5059e579c00f943ca313026c23883b9023a38c403681b502de43d471e89151c72043c86d491582de01a404d81bd08e215641dc81b5056e1afc48a91510f3654bc717516b89fa14c28a4c2db023a38c403681b5021e0e44af483830bfa03ba1fdce35040e39041da86f90eb211f42ca914b07f5417607d817900fd262e20a847d20ba16444c5505d882a11f482e898b8772391c2a9898aa0bb)))) (q (q (ReplayFast.packedGroup 6 0x8169c59150833b00cc04c8e37033a500a101d229003238b40e380071c8203242ca95bb018d06760628e2f003238b408a8339069238f418f94d70e6a0da2096d229003238b40e380071c82031471780c9006a00cc13580c70b2a392c0968099013638dc72182d502af121414581a9088d04b600c8e2d0192071c08a934d22a1031e96a950f07f9031600c819d18320cec003c1571ac6031c2c88007003238b40648035004e00b41018e35063e38f471d812d018a071c0dc81bf02a239247188e2f090e0e4c097813126524d9471b8e39041609ac12b91690d3a0db4041412d803238b400382031c6a38ec18f8e3d02ae358c09680c70b22019c06480350042009c01681b506aa081471c83911c8a0e0c1bd83b90cca191461a85a10b4e18a472581311c5e025c35e4205819248a409680c70b22055c6b1826b284a38dc00c8e2d000e0c7c71e8205076a025c1c395bc876b48a410282f100223efc3894355859a0b4c71c8e37245209aca1242038b5a031a0abc0c70806055c00c8035004206cc04680db21aa12cc26e415b9c8a11c472441578032151c716412d818e169cafa8e4a818f391401a80c70812102c00c8e2d0772055c724815b1ac64d3409680cf037e38bc2118e3f294a1a9c3ba849708924f1477f41d380860ee475784971c8611249e2412d806a00640ad8d63269a0ee47168115232604b486684730d46392ca528d231c7d056e01a80c708f9055e1dc8035018e102420580191c5a019c06481c708e204b46b1811d0a8e38c4a1d87fe825b00d406384090816006471680c9022a04b48c99151219a000c101412d80324d32063c0191c5a032408a846b090e12047248e431c8a071c04d83b922a238b42a3934d1ac5001e00c8e2d01920454003846b090e12047248e431c8a071c04d83b90d11001e7228035018e10242c880191c5a03241dc815b1c92391c13c8d6303a6055c9a6841f1c721b44866812d227a1a8c71a807f000e096a13cc11d036605bc71841d39c8e006406481570da243349a6913d083e1a8c0e983211c69056e1dc8035018e10242c884b3003238b40648115038e11c434480970dea38bc71a812f0b5d031e00c815b219a1a8c1aa8d63018e38d40968e391c8a4d340e9d229294a53bc71f412d806609e4165812c818f0d546b1815b219a1a8c368913d0816032419081d31c72031c13c435582b61b4c3ba840b023a10947188e451c7e391c2ac928b257238e413c918d0dd9074e00c8423269a074c722432184d621dc003825482b70064716815b037238c408e8d6302af00647168115269a055a0adc0191c5a04540ad4279803238b403380c9022a09e416682c91c7a38dc0e2809922ea580c8c5431d8d9e4aea13cc0191c5a032408a8035004e00b40da80ef2bce03c40888d631c6205b40dc815322fa433404b80030d4638bc03f812f02620db2096d5f51c9616c412f40cb8066098200cc0c9022a00d40948e2f012e032c18e80191c960b3c16d82d505b238e471e8e371c6a48a419e8069025a39042698e492c02390c9e7847722bd04b606580191c960b6471a82d51c6e082c064802101b20b3c71c832100d204a471782db1c7a0cf4914812b06aa0c7404b812d022a00ccaf983b503461b7c8b68707243209e423d828d1c92090426a9282876b032c00c8e4b05b238d41678e39019201a4914831d025238bc04b83b5233e1ada1dac4fd0196006472582cf05b604ac09482d506aa38bc71e8e37067a008406c8e3905b238d419095f31c76082c06483b51ac603b401a803322f61d1c13c827d051a090422385790b1a390c71f83ab0862104402183d4876b061c8b3432184d638946b140198196006471c82cb1c6a01a418e81291c5e025c064832121d2580c35b4321825238bc06580191c720b3471e82c91c6e0cf41658e3504160c7407680c9022a00d48bd86d904fa068c2e884fd088e390a00cc0191c6a04ac09680330b46098200cc0cb01b2008400c826b2b76358c3f48e40803348a418e80cb01da04a47178097019200d400c8e4908fe0c846b183b51c8210ec2c8847d884e102221dc11d1c6201a491491a50e2a509471b82d30ffa38f21dad2290b2a206cadc4321863a01a40948e2f012e03248c59187234a44f41908e410b2a4fcc1da4321863a04a471780970192032c076812d025600d4190836d8816432a190d20523da164402195a6803343a40349229063a032c0948e2f012e03248d28715227a0c8471e80191ac604743fe8e3080330c7403481291c5e025c064918b09a6390479d801886430b4c71b820b076a581218ec0cb01da03640948e2f0192009c01680c5038606dc0e08e491c6238f4947811d26ca0b5c7258d631c7238d413584d31c823ceca0840cb825238bc23e8e410196070cab640cb805a009c0da832101de1404718832b06da392cacb8e3908e610ec078831d1c7a032c71a81291c5e025c29a82048a030db472590e9025238bc0db85350a02390c21d802d004e06d419080ef01e2032c71a8069012e032408a8035006648648b69425295e38da29ac47d1c820c840948e2f012e04ac06480350b221024872840b2556109c7238e491c7e39146588d6288fb0db4725843b005a009c0da832101de03c40658e35025238bc04b80c90b2a11f42d28e31036e4b549fa450186da392c21d802d004e) (ReplayFast.packedGroup 6 0x51942358065000e06d41de8e3506d638cc71d8397072238c471e81bb1a92516471b940b232a578a1dec11d1ac6105423582c51c760e5c1c88e311c7a06ec86e8e43090639243ff866723ee1dca1b5d1e326f108063848e490ba20fe20cec4152ba9031672280c50c0a392c0ce8e350b2a39042c882012632390c23c8073023a358c0da83b906d60b249038301090e0a847248e3304d201041b68e46876b5164718436d883e154c94f95d486d70ee43028e4b033a38d42ca8e410b22080498c8e4301360b1408e8d631c6e17441438e3f075e4d6c724852f1c8d0a1e23c841b2b450806205819d1c6a03143028e4b058a06d403984231c8a38fc1b59207040238dc724809904f108060da8073240e38dc08e8d63008639141dc8e47033a38d42398201014603bc26982cd269a54bc03f42019c8a11cc1dc811d1ac606d47218eff194e0e9c2e885510ab210dc7188761040246540b294a4818b067471a8591023a358c0da860505ee0bec7258e45058a16547208073050e102c2118e471c7e010c1b5920701de38dc06280a3194e0e542ac8e3086d7121c2408e491c86026c13c4287877206d4afa8387023a358c03281b32632121c7218e49013642d471e86670392486435f87370e720dac99d8339050e38da062c11d1ac6102c7228e47077211cca97905d018909e62118e3f1c8e102c08e8d631d3632c20d9c07301de00c4204419d8b224f0a08ece45076a38b40ce8e4b023a390421385a71f064c6401b86911c86511c7248e352312391a08ec1b31c7254c472283b9023a38c41da8e2d1c8e096623781b902de104c12c80132b1d06760d98e392a6239141dc811d1c620ed471681b900ce11cc0ce8e411c8e05bca1d95ac84b305bc209836c833b391423985e9036638e4a9883b9076a38b421382591c6a09e404c809b012e38dc7218e2f263216446a18e3d1eba067213cc427076a38b41de8e4904f2391a1dece45077211cc1da8e2d00ce06cc71c9531023a38c40dc86bf0f3617a412c8e350aae50c422483bd2596390a1dec1b31c7239141da8e2d023a38c448a8e4684b339142d6868f04c106ce08e8e312bd209640d98e4a84b3391408e8e31036a46341fd8e412bc2390a0d9d2bd1c7e043c08e8e312bd239141fe808d2bfa009472385590832096472081b32656159c1de42599c8a391c20c84730772047471883b51c5a06e41fa95e1074a236412c84da87fb4af471f8e45023a38c42138e4129be57847248dbd1c850966721848304b10ef655c83bd1c690fee24282cf2bcd0ed671d8007036a061c0b1436d837223621aace411c6a0db4719835507f6392a1b6c2b700d60ee423591711c9612142458e431c92026c1d595cb22c2001c0da81bd038e38c4716811d1ac653743ac86a701060da60b2816286ab0b74ae89216842f0b7472584851c86122c72495cb0756026c03583b908d6083c10b8e331c6e0ad4916916086771a3c4a0432198be098218ec04101e241740408e3104da044471c4205800e05948cc934c840709ac9148007036a4654041816502c64d320abd229093504c671f8043083e09ac7578e430d4e1dd434e86c9083e09ac003848126324aac71f959f1c92134c716934d0262464c40a93348263033c0df81d31c5d04b671681c50ded032e9b48e2e81930b642d493aa818f0ebc69140c5abb638c200cc1bd26d9001e0038e41233e391400c81311c61006610180cb018e392c0ab812d1c92580c0628e35000e390400c8e2d00ce0324013802d023a525cae58d631c7249ac10287570eb244f4353832102a2020a102c0071c82031471a95cb005a009c0638e4b025a3924a4b8e39040604746b192550b22006471680c900ce032cb01815724d653749f68e428407031c72580c51c6a04b47248027005a04c4718811d292e358c1358e388263032c0638e4b02ae580c00c8e2d019204540dc8204818f04b472480cb2c06001c72080191c5a032408a8021005a06d40988e391c8a031c71881b9269e358caf3810f0906459c721816501364542063c0c7019604b47248027026238e472280191c5a031471a96030192001c72085951a8638f4016811d26c20e54ae58d63090651949b882691c861d5c7198799054257dc2fa40c79c8a001c72080c51c6a1654b0180191c5a032406381b91c6204742cf4131800e39040628e350b2a580c00c8e2d019256ec06381b91c6204746b195b71c89032e0628e35000e390400c8e2d0192580c0658e4b0b2a350c71e82cd1c72341c72240cb818a38d400c8e2d0192045416d82d51c7a38dc0e2831f2421031606580c51c5e04c409785a2833b4e948cd412d825a38d400c80070a5203147178131006650dc130412d803238b40ce831f025a38f20cec0071c8206747258595003238b40e380c9022a580c37a8688825b04b471c80071c8206747258595040614a40628e2f003238b40648115036a38ec1c89329070638dca8180992c06071c91e915084070064716811505920b3471b8e3d063e0c74a6b419d825a38e400c8e2d038e032408a81b5059e580c0ab91510d1206740b2831f1c6238f41ca92b482af031471780350066026404d8e3702ae390a0cec12d1c72580c00c8e2d038e032408a91510d1205b4a8c831f1ac6452471e412d803238b40e380c9022a48a40968d63023a38c41018e4b033a)) (q (ReplayFast.packedGroup 6 0x85c720420b9c8a056c0628e4100e601dc0408e35056e04746b1826b2452001c0da820b1c6e028413d8e3f0086106c12091ed0d3a1a9404d801122d21e4c38a8e4304aa120499c80ef1c7a0b5418f8e4b1c7638b4a1a816324620d7c8df427b841638dc0508e4502b60314720807300ee020471a82b7023a358c9148065036a0ebc13d918b0136390c240933901de38f416a86b5018a390404d8e4309024aaa13dc20b1c6e028472280c51c8201cc03b81b504f609f4204933901de38f416a86b484fb04746b1806500ee48a40408e35056e031472084811c8609ac2438e4926da1c3c178838701da06d41438e3d04fa19941c1427d80ee020471a82b7245204746b1806502b6031472084811c86026c35f879b1c8a121c13e8e48850f01dc0408e35056e48a408e8d6300ca056c0628e410902390c04d86bf0f36121c7248e450912392c333827da0e2391a105ce4502b603147208077010238d415b811d1ac609ac9148065036a0264105942526ea462c2c887070f3246541208e3f075e09ec98c93dd0812390c72580ed0ba244dc13e85f7070e0d6c92f8e3c84f704746b18077010238d420582028483010c20d95d4842f07140e495b282b739149108e4900ee020471a82b7245204746b1826b02b604b471e80c51c8201cc239846d1c96390c051928e82b7031472084d302b5054600381b502ca054490d40c59c8a0fd403b80811c6a0adc08e8d6304d648a40da95b706aa10542378e4b018a38dc05082d501de01bc716827b1022085a062c0811c6a04746b1807704d60adc2379229082a1a0c2c895b71c960fd41aa80c51c7a0b6c120827b1c5a4a9c04f8e2f03863c44724427b800e06d40df81c71c5e392413cc50d035909060408e35013211bc08e8d63082a01dc15b826b2452085e032926a818b020471a809908de04746b1841500ee0adc135922900ca49ac23781c51c5a01dc0408e35056e48a4992408180ee48a408e8d6300ca031415982d905a20b5c7258e371c7a02647228473042e390420a80811c66083c3e582410b2217e42fa86670ba2392472193330eba303c71f4241823a358c03b9229018a0b4471b8e45042e390420a8081264238ca10bc2171c8a03141688e3705b2392c0768077245204746b194ef0b5a38fc98c82871c85085e06282d91c9601dc72282d11c6e02641599229023a358c20580811c6609ec10b82791c81085e10b85912641085e10b824084f701dc06282b305a238dc722809904f2390413d82c884f316b413c83211c910b2608e83f508550206020826d01021a9438a82ec84f704746b1826d1c66083c99940c5818a3912100c2c91c75031603b811d1ac6031472082010b2216a472582bb042e090413695c4848348a408e8d63033a00ec004804300821f6c71f8e330eae1634107871523c2090210bc11d1ac61a748b195c884030314720807705ba04746b181b526e638cc020826d033a1a9438a95cf04be085c9d540c58b5a0cec2d681b509124eaa03bce3900ee031471a85ad278503167228e3900ee01cc0da836b018a11cc2368e4b1c860b3c05180ee818b38e4aee8e39018a080471b82bd1c8a0ee408e8d6300ca0c0404c918b0de64aec35f879b06d601dc03981b504f6390c05180ef059a38f418f8e2d09a6391caec8e4884f738e406282011c6e0af472283b9023a358c032827b06030dac1008e37041638ec71c807700e603140da80cf20d60b341c880ef0c0a0c040518e4b051a390c2e8870886d7080471b82bd023a358c71d8e45077238e403b80c500ca11ac2438481091239247218e4b04f60b26aff81c71c5909ee2e88099106d080608e8d63040238ec1348e331c8a0ee471c807700e601940da920705924204243848109120e5c1c88e3f1c92390c7258e311c7a106c04d82c50376472a100ce45077238e403b8073018a06d471d827b240e08042358487090212247198e491c86392c103809b27ce0b1489e83f9223109ee71d8e45077238e403b8073018a04746b18065036a38dc04c82bd22ee1bcc89e836b04f603bc2358487234a39241fcd5ff279a38b213dce370146226c13d8e4286d738dc04c83b9023a358c03282cf059a392c71e906b2b5109ee2d38e4b0ba22282100ce451c7201dc039811d1ac606d49039081090238fc72180c98086106c757407784023904062811d1ac606d472283b9082a11bc03b8e4323e6461c3b780c91c6e02849008e350c0a125c7259357058a0fe484082691c65032672080c5023a358c72280771c8611bc1dc80c904f638d415e836b21ba4c94716427b840206d403882cb1d15032603b8e431c8204746b18e45082a08040da827b1c6a0b2c9d580c9240216f44748e4a84f7031408e8d6323e61d448bd820b057a43743028e3b1c9641ac13d82cd23ad0dae237811d1ac60ee40328e3b072238f4835831f2bc61bcc95d4077840206d405192011c6a3914720811d1ac6181472582c507f209a4719807705f6369c87d40778c0a392c722811d1ac60b141fc82691c660b2471b898b1c9238ec237841507720314a648e3f074a3e5c03b934c85930b249ff42019c8203141b586051c96391410083bd1c690806146846b023a358c16283f904d238cc1508e371316082c10043f9823a358c1dc93f6877b352489682ae86d703143028e4b023a358c72284150772) (q (ReplayFast.packedGroup 6 0x774395420b8bc6177466c42098bba4422100cbb5151a2bec9e98bb683a7184484d41b583a606d48fe41d38c6e18d4307860b1a4a34c41008d2b177a2b6c11783170e3a1eb42c081d30b7a32aa102c8610b01080e258840709bd080631a86370b6e34c20dac1b50c6a18dc6988d350b6e18d45de8d2b0c6a2b6c2ee860f045e443a0e9c3cd0a4234020e4c1f30acd06d631b85fb1485056e01a8e2282af523c0ab8e9702ee366a0abc17102d636020a9c2fb07310546627841b1c4104b67968c3e823b1b1409e40cba1821b92062c101213d020623881c90f4901f616d936280ef048c0d6401182064aa2007c96b1dd1001e0088e35010238b40038077001e44b47198d712bd5003e08e800f00f900560c9832e8023001c15b82c51929003e0038077022254c471c4007810201dc078811d1ac6001c00780c5065611c423980111c92392c71a812d1c7655c471e400f802a38e408e8d6304d6003c71a40c5823a005403ec11300ed003e00a8e39000e04746b1800f2601005600395f52bb900468cf8e4108e211cc7248e4b0b620c82007c20f00ee036412f93db0b5248ac7204007801e004471a8007010238b403b80f101b204746b18263225e38cc1368e39022216b47228e31269e3902003c00f010238b408e8d63000e05940b68e3b249a38c2003c07700fa080434e8701010238b40df8e2f001e004471a8015018a38e407880d9023a358c00381b526d238dc853820905d101f600780111c6a005403b80f1023a358c032815322e500560038099012e074a008c00f010238b403b80f101b204746b18007036a00440ad8e33040e01f434e87011c7605440ab8e3905d238dc00a83931c62201404b80ca802b04746b181b502b638cc103807701e20364007801100fa1a748b4825502a21c040ab8e3905d238dc12b80811c5a00549948881037e38ba0a8c0811c5a056c7198207002201f434e916904aa38ec007807701e204746b1806502da054471887a50726005203ec15b1c6604746b180410022020403b80f1269a01f20adc081023a358c9a6815a83a738bc9b48e3682b7004403b80f102ae38e40e983870d42004403b80f1023a358c03e82010006056a0e9c1571c72004400780811c5a01dc08e8d63002a056c0e381b91c9238c419582010d4e1dd40e98e412b6e490472541d380ee020471681b91c620cac0e38e49037e38bc00880d501a604746b180070996080c10281d31c7d081603083af0072134410a420380ee020471681b91c620cac08e82191ac5080603b80811c5a06e4718832b01e204746b182190105056e0ab8e39010238b408e8d0b1ac5055e008800f1c760e4400a80c5810238b403b81111c6206e4078811d1ac60194a114011801e0204716807701e204746b1806504d638e471d811107223914718816d037200543d2869d002200148a840158132025cadf401180ee03c408e95d31ac5003e0408e2d00ee03c406d811d1ac6019471e81c5002238e40888e451c6205b400a8e35063e451c0078e32802b004471c8e3d023a358c8968e33008201dc0408e2d022238c40b68e45038a03c40328d491c6e578c8ca95ec802304746b1801104da09ac0ad8e33041e38d2008c07701e204746b18065010238b471e81c50022462c37986cd018a38d418f8201002a4f02062c11d1ac603140a9c0411c66083c03b80d922dd03160408e2d1c7a071408e8d6300ca01dc07880110f4a1a740a98e3f01b2001c0da917328b238c49f280c51c65054e08e8d630086055a008ce3d010238b403b80d901aa001c04c809b0006004471b8e4302a638cc10894f71c7e056c0ab869d22d208049f28e3484030c7c12a415b80ee036408e8d6304d657e20abc07701e204746b18007036a090403e832b0769054e0408e2d1c7a04746b1826d2be238d418f8882818b01dc06d921529de3902007c00f0f4a462c8be869d0de6001400a94a500fe096c71f84150b224aac720400f80ee39140408e2d01e204746b18099001e38dc0a99081219a38fc35194a4810301dc08e8d630102044471880c502f2391a098c5570a65031604080c51c6a4f0c3248130818b01dc04081111c62055c72084d31c9206f472284711c8e156408e8d63083e470406280f100ca056c101840315722fe4471820084072b7c61188690403092c3d2415b80ee02040888e311c8a055c7208e470ab2134c8e08e49018a03c408e8d6300ca16446be8e43003209341298a9c82af03148b180811c8a04746b1841526e25772098c0c522c601dc0408e4501b204746b193c30b224f442678e41210647ba062ce4700ee04746b18081018a38d434e8e45083e0c748968e32818b1dfc34e8077010204447188e4501e204746b180c504d238cc71d8e47083e05e42ac905d294a13e401d8e3f097242042c68e37248a0af4720846f1b3e1ae2062c077010204447188e4501e204746b18e47083e05e40414081823a01dc0038113246238ea03bc07724520314720815b0416020424382011c91020672280c51c8201cc08e8d6300ee020471a826b245206d410b8e3d267238dc098859122ee45a434e8e47040a49b2098ce45018a390408e8d6300ee020471a826b2452055c723934d083e020c955813082af39140ad80c51c82020471a8077023a358c2698e471c92107c2a982030ede055a10bc20b018a) (ReplayFast.packedGroup 6 0x22fc07288eb1152018c443884f00c601cc037802b003a505c7a893470a52207c29d852311da44fc111822f29d62392412c65d0fb91ae629186b8903b039c039806f281a136a3f0d27d0f951b3e2f186ce8d73170c97f40d5a44a0352072cab701ab239c07280d5104a148447380e501aa1f8441240d58d72038c06a806f00da449a35cc5210d71039607288e7103a12e435c40e580de01b40728135032e12e49d6482b81f603f48e446b980de290a072c0e511ce12e403786b9148620ba35cd3470a5201cc0378f510972145c431853b148601cc0388027003a05244188ee51d961ae441585952609239e037806d025a038c06a9262870738ac7dd40e5909e039407185c721620e0c71685bb11ce0d7ca5a48e780c601c4473931f110d38b62e394e89c5716547e24e258bbe2812711c26d1bbd1ae603980710d724a02710c629069654d21ccc37119120e6270fc6370c722a82441c2d3110538663dc90f09c2f2dc463a4e15a3ca0ca221dc43b06ea4afa6f0c44d0fa90fce9d083f325b5173e028808c8a1f143c2e74dbf8a4645726dec5d1202d36be04f947e95fb2be457a84e515f936b633c83849b57025404d8e588033155c00c45f99b3e56d423982bb0bf1366e08b8d9a9b4f11b42268495229e02aa25bc877099112d631484b7096a00e21b5ce5306d6395422a8f3c9b3f11cc24d4d9b838a3782093c12724ad35f692b959d0b1d35c62338f4c9ac701641214d5583e6044a6a1cd43036e06fc7864d439e823c1a673c4850881325e050940893fb025c8ff401988da040c00c9242835707541a381aa93e3325c66583cd19cd238e4f888e313f916062b5822f0b0122de45b864c9a6b0dc41a64d31895a4244a414ab9957242ea591c4eb09ce2c8a692cdbf000d348e33d94970cf9342e8679246954b026415a918a953b2a7455284e715311ff63fe920929b9341e2f282e5045608625d3cba719d6179c5ab4ba78bca178c5994b8b890a4f5a22cd0a3086211622d4c5a90719255e2e3898e92ab17049d8485390a62062274c95509d23f445d3495592a6255c272895489d313cc2748b8a99b317044e74b318c5a2cc2658c1d7035d32ae27484e51251329e32383af11021022459c62b116532761d7935a988b2f6c6224c95821a4872645c01f2a79319e2ef8a2298bf1e6c37581e4989f13ac5194c3f8ade43c2607c33103292f2e39087ef22812ef622b93809773161c3144bb59b0605c474c4bad82de35d21c0c381059a533a5a4c38d236a469a56fca3d09d6288256dcbad14792aee01a80250295290e00e802700da290a55cd35b1ea12ade3258330956b01842c6924493e3238c4f84a438296065a4a0c09709fe11dc06848e391c62504507498ba1da56724a0c36313b52456079939c91ef535449c434186b20d02399c22f0e6523a632585c891c70d648ef48d98bba27aa161c2c3057e3f7a450c30713b1226e2ef89d288a7108c26d444f889e114c22b8e86910718843138f5a9103152c9a24877827e050401c483799124402379c1b70de51de62f187788b3318ec2cc431d82420c7212cc10304b1204608195ac853b178414e480588e6489a358c1c10d611ff623a8e2a8ff3112c9f447e988de1fe20dac55103691f36152911a8f9703cca91479d85f60aa23b0c03d2a8d1d76323955c8eb31964a49475786ee2ee239bc06d293d186e317861a8e6b103447b47338bba443a389c63117951c3e2f190728d5306e435447098bc2445a383c51b19151c0e0b594328e0317748ee46f982123d3237bc10901711bd602e911c8de703d40f240a78522029a13cc1d7024609e2376c515217d1b8616a92e482a3054462784170826103c70c415182a21b8420e84191c3d1b86832841f1c2905460a890668dbf49e482146dd85ae098a367c3d109ce4c42362c7270649157631f855c8a93152495846bd85f614bca1c46b98bd24c1235ac14107c21322352d3d3169246f2350c62b29211a462b590f08d1f13b477b4689a54a01f48fe46838c5a15ac2f190c3272518465818b1e82a3054483d460184624c722ccc56f0bd616622fbc1bd0376200a2d9c62d0c5e32721dcc12b06250a561dc82951c9d16c63eb92568b5f55f495945ad89be0484970416d9ec23c740b68dd28b53445419245a58c722e6a1ccc37107322e122d1c6fb04e1168611785328b3f197c18687d88aff1edc87843158eee18c418a87d88afb11bc24b454780920f4c3a680a88a6718c43ef86630f5a1c8429945358bca08c43d487190a6755ac2bf452f847e474c12145139f263edc18f8f188a1b11bc9a7450183720792240c139140111f62ee92fa88770dd4a9592f287fb180433c43fb8c6e463a1ccc39b0732525c33d43f99c32113470b436b9ca63cca1aac35506d62b021dcc0a5052a3c5414b8f20876b02941488e5686d72adc1aa83c915750d5655a8ab6867f042405e433b8a3e111c234432ba4a219f2190c4e108550c760c092332a56058a180c35906c6319a178c17518da45148fa42ed88ee4d02174c7dd0c2215f2168c12729510b3e2ea8733067d0b2690f93eb06990a7e09181cb03590a1e084827d80ae02e213dca5303fa3dea12dc52d0f39095e2738b1e84ab095412b8daf04d23d7a12bc26d04ce36b212acf551b5609ac7a9424d8692144a125c053011d086614f857e842f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cce9e1825d0c0d207616e8605103a0e2a16bc26304ba0b5c95f4f2d880e1722790c6390c9a1f9438c8f151e424ec441f89ce9e4314946cf4f158bba3c3632d85a49e0f2c8c7bd4ee58bd24afa757d3bf064d1de63bc8a569883287449b8a4f188228aa6cfc65b0c72195458f4b938a9a2e4a5b3cb671826555c5864d95a9c6271259bc5df13592c6e6248b1a93b72cdc4ed46cf8ae23652346c6310d19086e27386ce820b04146cf40a781e6029a0e9c60903a504c62388130841f083c10d42bf82060afa0f3c10303cd143607d850c805707540154ea98a7a5622440c647110136ae04b8daa91070d144414e9b8cb64bb2174c62d05d13a6623695a08433179410c4e9780ce50ea1b6c0ff06d91d5e07487568413196c10441d38cc2074a1dac2dd07693a5608095e4802306f40084131837a04c210dc02304353a2e318951a857f11bc94641e7837a079a106c2bf04191b0e0bb86c29d0f197c7544e799642412a34dc5dd0d35231e64488c69177322445d4e75940e24cc0f08a4a966f27940f089229647516c4e64b2196422c8c2788b368ef328ac3bc8a3892f313ac27b89789cdf0f346014e598b4a308272bc4030c9212a42d6930a99c32064989922f19c134c62f58d309cab07749064e5396d6139c5b34e4f8a9a492a725c6390c6e30aa6edd0991a7506966ed879c82c31d4c150958a82670c442598161034a04ca724c64701de4a9c2a684dc9c8f07c417f808702253916a9588b9257d2aa632f865b1551390e1bc952a9c83308c2738c149c7f26442ef899c9a07277c2ef89ea92e7340c4b94e3d806a12c497045f9820a17e23c8c5030f21343e32c8e3c986f196432d8c36967b2cf459c85e11a1d38f632d8a649c7705746ca4e398ade12843c74b2582120ab2401c7f5211e50fc1af8555241d0fe61fc8b24818b34c41af80c5100538de9c48c6e921b075c4864e358e2e1c8c8774e339bb60aa2062c5ef095a1fbc3a08d3108fe52cc93281bd018938c6085827c9c5f099412f82cb055138b64d585e7142138ae4db85e71451385e78280ba9bb7539c1564daf9c0e3ba40b98f7a9b2b15cc55c41ff81b603ac0ff4d7fa1f24c6a677c5df086253e24bec5e30bba33ba4b9c97d09ce25ca62bc65f18ad35be961957e9ac72d545464d6181ae036c2a74d358552358c1564d23a132293a4a9c4ef09d6254a666c6350a5a333203ec1f300f933d66b0932c98af196c62b4c45a90651e49324aa3860a2a8a61dc72318dd3006a46931306ae077ca7f4be58bba52c25edc52d0cd90c065ed8be517b60c0461d4bdb988a0d645ed8c00998b0ab410a8d62996f28644c789dd138a3a4c50e4ca385fe181a1fdc30507f516ce2d98a1e964b2c942f08cb68b6716cc50c8ca30bc614945084cb9878604d49854ca394322714aa7898e9937191c9744c979102136263ac7a70f7a44ea61ac0d9215d2f4606d80eb03f12e4e2a580ee964f0e54472490b964e242c226844b1ce9242e81d84551cf1009e013890b089611546b74b279cf6411c228903c87fb191c2a583fc956f30f41f6443b8eba10ea521c67b0c4234d2486d2c1035a0c445c948ed821602f22e2c8610b0116ce2d98a190b8a01b43ee90fd138a263c11794ed13b9007600e8c9691d700746d744b5803a12d21ccc01d073112de00e84b691cf007470b46f5803a1bd2472c01d1a4521de00e88768d13007434442d1803a0b4221dc01d0875237600e90da919b0074a7b407d803a01f2465c01d1935231e00e8cc49183007497a48bf803a31d245dc01d19e90bce00e82f286eb00741ba48b9803a4bca457c01d292d22ae00e8e6e9153007461a48a7803a4e42446c01d240d21c600e936090c7007499c485b803a4d923a9c01d0ea5215600e92d2909300749474843803a43ea077c01d01dd00e600e80388957007425548338bd220761ab92be902f1efc3da47ab803a14ec95291fd06f2072497944e3a7ba138a367c3d10d9e182c30688cb11811de63bc92f68d7308bc2b583052a3640622e2c5dd143916fe145940305a619ea1fcc5e50bba2c9a1f9c64717a1052617e860680e710c41f9407182564662037cca3223e32e2036c65b1439018e2a284dc80570d240d74029872a577a013c3f91ad500760398063281e01cc03187ab11ba1eac03886b9003a00ac039939b004e505c0a4802900de01b42df85c5111a22e44868139045e35e474781711d891eae03880730b22171c3d540718d72007401580732736009ca0b8149275a01c235cc07300564e6c35c47ab80c64fe2014c0730052007412185c510a90e962088ffe81cf0e941e940e3860a04d49c140d58f562092039c83310aa035440e94cd01aa039c431941301c622ec45588a7115e139c25687e50eee20a41e1807300da10aa071c0e310e1145e1b894fe81c7210c8a080d50a2e20743f2871901c621248d08817045e18e431b88c70b72233240bc7e50e3250a4431806f00da468c09a819303be530228bc81701aa039c0b2941301aa145a41dcdb11c12155c702451790c621c49d6885b0a2e20ea071c0e3004e53340d68647005601cc03794ab21cd221e7648d7f04d23ada427cf991fce09b46ed483188223e2a038c071282a3b5a417d1af1dbd208e6ca82671b25207e0bb81711d291ae62e3882281cb11bc1fb40d58a421ae2015c06301aa) (ReplayFast.packedGroup 6 0x1d043f2872f09ce128c8f4859f044612845df89ca894727044fc89f3060a4182103c0c50336081c25185230b86149431c865b0b6e2e6c2f08b210a3e196c4db89a31c7226c2251c5250c72196c5cd85e1135d081e240819b018a18e4406864f0fc6423c291822d094617b41038bc728fa520a103c20709d617be2e18a168bdb148c31c864f0fd61ee42db875d1c86140c1118bbf151e2f0445a856f0ea643cc87844a38902066c40680c5045a18e432787e3211e139c4e2820713ae0d7ca46851f1395081e31c864f0fca1c645df883f026e04ec2db84a3177e0c1431c864f0fde1d043f18723211e1f9438c835f24ca2d24a4190ef1a6217dc34a81010bde17b410388692231128e2db86390c9e0c143f1872302ca21e4530890f09462684112824f0d15271632585c30c72193c3f591a90c8e16dc5ea851f04c60cc42818223177e261c4e589c513a2093c69f8ff3083609c2281c50310bb028404e82ae8a07191c3ae8e4317aa1d4cab280ee895b4ef46e9422d8a4a05942db851f0c72193c3f1872310ba272451b899314620c145df890f044a08b412784a70959031606286390cb6140c5cd40c5818a203431c864f0fde1d043f2872f0cb62e6c2ee89f7144a47a2062c19b0a46066c406828d0c72193c3f187230fca1c642928a231e1a177451489cf018a33e452d40c58c720c14a838a4b10ca296c27380c4945321fc323875d1c862f543a980ef01660ac4512c223177e273a511c65b0b4a177451a4a0f816611a24ffc18709b520360cd8523101a066c31c8a2513fe283c3278a23145127fe292864b0c7216dc4ff8a290c9a170c6304a298fd61ee4a888c3f131927fe32385e9257e19e41ab85291452196c31c864f17361f942e5878b13fe4ab45bf49ff8fc61c8ca8889ff18dd28a631c8b7d18e62ab4327824f18761f8a512c51f0335288e2f59510901b196c31c8b9b0bba281a2e6c56f0bd643c20cdc6390b9a193c3f787410fc6423c0cd8d4f101a3114517480d8a764a941ab880d25e1072675491fd0c8e14ec952949b065617fc2b381c910c61eac42a939690b353f42b785eb1c321faa2e6c65b0c7217345cd419b8cb616942ef819b144912b6252868a8337196c0cd85a50bbe13c46f185c31421066e0cd865b0c722c7c2f08b36833718e46cf865b090205940cd8b1f0bbe271c25687e30e461f9438c865b0c720c145df883f009616dc511813710b2264451482250ade3a2c12784a30d15066e3258d9f0662120431c865b0a3a353c58f89c7095a1f9438c8bbf107e088c09a8f13261641242e590530c0a0ac48ae86f90335378e6a78f15144d27fe127898c8b9b177c4ff459f8c7218ac84385cd0b3d2c5e2ef8b169a9f196c2ef85a499f30d7c34a45d19c06382c2e88de298f303fc03f4c678c7238dc7fa83572786098c61a9384960f4ef495e82b0926f39c443b8931861e0a0427ac3532b1601da240c931126e24c424084ef1472120427a89310a42293a498c931160e248a620c3c316612c1e498848109de278424084f509ee24c458385210a4a196c5fc8c0507be177c72b8b9b0c6e308a583c48109ea13dc49885210cb630845fc85dd16622e6c1e186371cae308a529c6a1166230c24d4c65b173524c62408a531262148449086390c9e1f9438c8305107e26a49d8864b247624b42dc84bb121e24d24d4c6390c9e1f9438c883f177e1f8c39183052a0e26a2498ca530c961204498865b0a4a1694495c5df1255294e32d848109de294c583852318ce1692583c52114a7120427a84ef1466120427a865b0a4a16942ef8a249353012c32787e50f7e196c315856d25c633e411387d902360ea493391f4890312044d489ea93b70a0445d49a9890226a431c864d0fda1e8c3f2871913a653b441f899d045e46c452b85250b86148462049a98902282a4b0c22f29d912062408923090225844df84811a9e27824b0c52103fa192c19a848113b63dea419c9bf13ce26242b685dd045e47aa39dc571220d1a5631c94ed0d2a099c63744819e423cec2404711a17e02ea240c71109021cec4c386390c9a1fac3dc94530ade43c4698882b8bd247f44eb473b8c7219343f587b90fca1c6441f85b70e761484ac3856f21e234c42f4882b23fa56c2415d1c723fa28f239dc7190a4224748e38992890318e432687e50e32270c290883f0e7612044b047118c7219343f787410fd61ee432583350e2220ac4d48833164646f41c694b30b6e2c041ab8b070ade3b94878483383fa18e432687ef0e821f9438c864b066a53b42db8833071e099c1368f611b620984011808e935307f463c8f7a905718e432687e50e3226344e186e513511c460fe864b066a1c44111882b177e3c1a415c711044618e432687e50e3253b44e1471183fa18e432687eb0f72192c19a85b70e22051c7748f7b2b0e31e42b7824f21e23fd42f493c30c0d1c462db81fd0af218e432687ef0e82192c19a8e250e22294c591838f10563d5a529c1fd0c7219343f787410fca1c64325833529da3cf4419c6390c9a1fac3dc95170ade34c412790f114a620cc71b4f3d871e20ae16e8267055235247b0471183fa18e432687ef0e821f9438c864b066a31e44c38f57051a18e441f838f071a012c16e82b905520ac46a492371ec236c4103882b0e213896292865b1c4a27fa79dc5c31e41)) (q (ReplayFast.packedGroup 6 0x18f433586c51011283e656955b28d9282e32c8f5893f327e42f185e5165527ee1e58c1293ef55e415449f393e627dc68849f99672179c664435b97e213ac60d8be706b60d7c5ee49f787920f3467549f387960f3466749ef80962fc2354c6a91c25276631694d0840f081c6d849c5a89a47441a749c1a566137a49ac10908d1138e2718ea4921f16342e447fb8ff6137236fc0d70709174636f85d08ba7174c487841d083e4092487cdf9083237ca2e9c5d31bf5233e86f92e1006a344a3c4c789006a1112465c53d0a72210a45ac92511670d8c49d42e985d22baa354d05f0836416220ac4150d52104420d905a882b415c706841520a921e61278934908f3bc477a84111df5210620d8415204520ce81c8d8a905f3bfc92d8ef2901b35e41338d7a8ff703ac92447ef83a246723eec19527c11f0e79f933f1b451eae2ba858e8d53383c2068e1086db0db435446958d2a374a3d0c2d9196d1e3e0a88cb68ef33fd40b88f1c8ed357bc8f680f31cf51b7e36f8ddd083a3ffa36fc41f0832375a354d0452842381a34acfef082a3fca346ce6f180d1a2e345941d1b9a09ac7da468b9fd2388c7ce46879b9a3f6c20a8fd48ca34324134860d88363f322fbc1f7117117b62f6826b105d17b676b81691e3d174eaa6902c8ba3377c800841b200d16e623c86a8840f081c7bc459f81ea456215ec2bd058a37b2271c4e304d61742271d0091b7a407a260c4c11bba104c6ec44c1882e107c80144819bbe401420a9006874b0e9424042a185423992240cddd1bae10346ec43a5874a106c20a8ffc874b0e94801447d807e00f400344599be610346fa41e981f607a21e3c41d082e4b241368fc885b31b7c16c8eab1c090db61b68e05082638021b6c4171df90d06826841f1c110c2631283c085d32b142188ad885b338a42068dfe845b03b48c8420788363dca0e4c62d08f906d660b8acd049e345209dc6fb04e503162788d090f421942025c0c5009627aa09bc47106d9031609b85230902012c09b813b0cb6340c2db81c91736233c062416185b219ea09dc481009604dc09d81b502c1072635089ee836b148c09b4161840e196c315816116ce2e6c3ef860b0c1e1f0c0e491fd0a3617a40da85d30862301c5b287091615072610386a114a630c41e88c0c82c3081c35081c913dd04ee29081378096279422c82e90096196c3258137027628145cd8c1109ce16e4690413b809617844d2413788b2012c09b84e713c104de02589bf009608b422c82e90ca61f8c3f2877713c213044208845027604dc2e189dd068212fc1e183c70b6e27a42b7890f06060c2434386db02c218dc3464161908e194c3f687a30fca1e2c3bb89d90a3e278c67089ef0c8e140c3ae8e4302c251ac50788ca8683128428f89e285d31164025865b0c960d041748e530bba168454e44598a4a08b21a0c04b106508b6116865b0096116427183410bbe012c5cd86370b6e390222cc04b045a138c2cf8459180a13c49868bf288b3147432d85df17361834986930b0786279432d862b0bbe1fec3b484f108b22fda2cfc65b026a167c2ef8c0509e2170c5f9459f91662dac27885c316c5138e025865b1a0628121a0cc0309ce3012174d525182508b6025865b040e2814174862b0cb61f743f3864f0c6e192c11685b285d3196c31582070fbe1eb42788e5925be3012116c65b0b7a30ac5b785a11541081e2ee85df180d03163d592a50a765624929404b818a012c4e986390c9e1f9438c811f93721b944ce404b8096148c31c80c5040e193c3f187230fca1cbc4e98bbf04460c149c1804b045a149451c8a4f09ce0ba44fd865f06b20d04775811f1d5d0ba606284810096274c2928a39149e139c1828639040e4e0c09b886d0c9e1fbc3a087ed0f461f8c391908f177e088c0b2850314ca520c932930929660aec2ad8812845b031452b86390c9e1f9438c89d312c22672112c18100c712bc32380628337197c2d2404b818a081c025819b044a18e432787e50e32274c18287e30e4616dc4ce8a5d0d2a4c541ab92a514c9089631c864f0fca1c644e98a2b107e1ea43f3877914ae28e425e85e305d1066e290804b8336031410386390c9e1f9438c89d30b3e1984116883f177e012c11183050fc61c8c240816510da293c51c811f026e16dc522899d14ba1a54112824f262a170c257835706521a2c53292bf029e0e8c323854509c5167e0628a2b018a081c11689d3177e088c31c864f0fca1c6441f81350b3e4c2c1e187eb0eb6192c5278a1d09e212442db8421133a0cc41348c66833717b40628a4f033628e22f6c0c50a3a169432e8a448b3f0f7c251c58f0c461322116c0c5045a128c06289d30c72193c3f2871919d2258456144a38bc6295a116c6390c9e1f9438c89d3107e04d41168779149e139c51c422d8c72193c3f287a90fce147498583c30b4a0ba48854207818a282a0cdc4e70c72031432589d3066233d208fc4e7094234fc3c783c30ad2163a062c80d033612040b28525040e0314291822d135e26cc31c864f0fc61c8c3f2865b09ce095c08f89a6845b196c0dbc5e10b49047e397835906823bac0db811e818b12040cd880d018a081c251822c823f1cbc31c830d0682167c193811f09424752251c6390cb6148c2db851f173618e432787e30e46128c4fa9515296d128e31c864f0fde) (q (ReplayFast.packedGroup 6 0x275c1dfc5ef00f22c6c3ad83bf0a2e178c4d6475ba34e1f9432c8caf134517be03c8a5b00f226d403c85ee8e27218496645ef946e1a822d2c4f1124d166603c8a5a8a2f553c4d144c58bca2c2c2f1896115ed12fe0438d54897729bc56044a3aafa4f1a210c0f91b4d0d6e02b835a862b12a425b424581da44920f1c90316b2371a0dacb09169d038e69987aa80f71be4a7f407980f601e44f080e300f201ec25f80e3009612eca1c85c322ba0bec0f180790b6e01eca4382610c9631dc19982450d4206d46684245894607d40c280630a4d06d62db8d191a3a318c127851b1a020914218884e81c738fc2db807b00f2348432787e30e461fac3dc804b097650e42e1915d05f6078c18a948704c2192c63b8333036a177c6498ccb09e2173466380e319a106d60da8ca1084231ba25dc07900f62e8425d84bf9e1a2b3225dc5c300f616dc03c81e3062a2e843508a3d1a42192c25d8b471cf112ee03d948701c6012a18ac0790b6e01eca43804b0c962eac5cc85c3178a146c5d289d301c6177c21887c51761078e03d8079290e012c0f1943922ba16dc025899305f6098434541e38b6e01ec03c8d210c9a1f9438c89af132501e603c81e309d6170c4ee41e380f601e42db948704c2012c0f182fb28724574345898883c7078c03c85b7062a170c4ef83c913b90c5618a87e50c9a117e31b89e8862b1c643bb84bf131221ec4d241e3937e01e62db807b290e0984025807908be078c18a8b0313a60beca1c85df22ba1a2c54444a38a2e50aa22fc07903c62c4c18ac4e71399078e03d8079290e261c2db89d1049e18e402589d303c619343f587b9187e166441541e393a616dc27585c3150e2e4412780e3172e469ca90859880f318e418280790c9e1f9438c94ed270619842db807b290e09840258e3f0dca078c2e184a3166e26e20f1c6390b6e13ac25d84bd0b860c54a4c8a1c80f301ec0f185b7290e0984025845f0b8601e46a2899c80f30e1c03c84a385f650e49de868a80f316944d589b300f226b222fc4eb09ce17ba03cc5a500f1078e2db807b290e012c0f185c31f02038c31c864d0fca1f8c3918777144226845308a2f0792093c2d284c518de26f4210c1f506ae53fa0f1c5b7009613ac2e18a1b131e2874071885915bd038e74091fd0bfe038c145879c81c714ec8fe8e81107217dc2b340c58a8a352a03cc3c900f101ee2e183f300961484325862b15ae225c2db94390f3a0bec9de8d4918ee0ccc389807b073a0d5c06280e309e22fcc5fd8bfd0f3e53f2071c62b180a2d6c612879f0c9d031631c83050c9e1f8c3918327029e038c0c9407b8df20a1c25140798ca61fb43d187eb0eb61f943b280c50922249c210845f037a01e403d81e2912f26fc290804b07e618e432787e50f7e1c4c5c485b70f3a14745e08275171a274c2ef8431283d1c4e56b804b0e260fca3cfc5df12751c4ea1c879d05f64ef46a4868a8c1312a432385be8b4b18e444b86e487e7148456b85b707e61c4c3cf85a5168e182431b8bdc968f193c3f2871915da184c5cd479f8a421c4c1f985b7178218dc31594fd17361f9c03684f10f3d1c4e1f98713140a1474890471387e62b5c3898b4696b718dc31c8c22968f0fcc589c62b0ca61f9475889d28f3f209428e8bb287e716dc56b852107e61e7c716852109e226ca3cfc5e717121e7c584c4f11c591e7e6028cdf0dca1e7ca7e43f395ae2c0c71686530fca1c645848521169e26b432987ed0f4616dc2ef8491124e14a45ad8b130ca61f8c391851d168e093c6668c6f07e62d7a584c5e70bc21b9460445a5936613c403685a516111c4e114871295af16dc70f8e3f1736197432d851d15ad2e767e08e0704da406a2fbc1ef0bed2e265ce84f117112f762d28c2309e22fea5e0cb9109e22f025c6cbb309e22e3249dceb10fc9131649d89d7098a28f248ad573122927262598647260e52fa4d7c9c9135e1b944f04bc7ab0604340ca4979852e3a121adc9f704fa0364145430186b60c0205ec0bd1bde2102277c979194a13bc4b64b0b8bc617945854a6f8bc617945374b7d988e179c58c4b1b8c6a19648d38b9b0fca2b0465785e314dd2c5e58d8c49162d2dbe7668d8304d23aea560ca770bce2b025b5d48b1f6d2d9e7f08fab04d237b25b2c3b3122512d646084b496c7312c2188c50969318145a4497b92f610c44b74b59920637641338df48def457437b81929693044c45c4b3599d634a42188d4c965b31d47c64b2bab1606b2489c215256d1cb613b872d12263a6a54eca9d1409053631f824f029a4f4a2dfd3770b7d2a7654e8b9a964308ac4ec484191da181a22cd029108211624f9c4af297d08662b5821880df27cc0374b1f8c5a48fa0b0c25f27f60582556d2991559091e84e82470cf52ab68cc867c85a300e4168812109b90676020819c9543349475a4a53966a294a305c60b13b12a7631b86391c810d661ac8bdf17d52a3e2f185e51659078650681e114a1299679c94f294a733b42f38b58918b196432e8d368eb33194661875917fd20c66da88c5083620c20ecd44d1efa07641a74a4f852a05a46b24a399f0e3e3c20d8db8946f179c5134a298332135c2154a2581da530a511c4b128d1187e68d8d170bd6347a1e0c61f0c3a0f02184c62706110d6662a8c8306b230a2362c025006e028c25a84428cd7) (ReplayFast.packedGroup 6 0x3ae475b8ec31d8e35e47608ebd012a267c4788b33066e0e4c07e8a8905be3aec040876a8e9f12142e181470dbe171c21588f7021a45748b38605004200941588e5d087e1f2474e882f1d8e1d3c76044858b86051c36f85e901b612242428bd10b8e1954a1c88f70c0a20bc00387c919d62ccc6798eb705222cb23a7c4ff19b511ee291851b1716159c37c8521028e1f3436f840b0aa218142e182b10b8e2b5c06388f70f923afc75b8ec31d8e35e4760847b01fa1d3ca6e47cd8c0a148429185670b864e549d78803047e171c2de92572b4a241c1088ce70f9a090c029842b09122d7cac481f31172487a5afd403243e3a0472183370096058c485815712dd2d6e23e92a096b300fc9504b57881e53843aa878509f52a8628a8b508c5f18b43174a4f949e240e4818aa08983008ca9f448189821202573c14720a22b6c77447c9aa862b9c5e687c916092b9e5738bcd16ad1f4631e8325264e1f425aac30506be43da5a7c305049e38543724b47849e2cde37282e523552c962f08fa696172c2c0a9455d86c61572167c363059d1a1e3438b21aaa6107c2098dc69637043485548c78476231a277c52109dd2c4e32791a716252c660a88a1e962718dc65e4b118d422882585c333066207c4a7f4b0993da297c127899e96070cc463b899e928b31dc4a24aff847608e401c43b984260ee2466c629042a04bc4664a0b8c76282a57bc0fb010522d645a892295e7170c579858f15eb4af43034af3a15a181a575c90729fd2ba608494e695c332ec66185eb197d2b7e3148589275d2b6609083b30de92b5e2148c90959b099c6f84ac3a0423fec1358e12958334bc60f824f15b12a3e26590ca8bcf2a3c2f348e789520f741f388e68b8b17149674ab38c6253ea554ca89249e40aa553d26f26652a8e06c80d706f52a46367858e951311b42258800950f14947a64a83820e11a22bec40d0af929fe364916308f656341e24a6f808601fcaaf80fb1ec921f60bb941902e23a42381c87d1c9a29bc38181751b2129be7268bad1aed29b65368f271e52394447d8f2494db05bc7b68e5b1ed223ec7b54a659bd6404c208901093bf0f1c4ef840f1be521e643c892294a73bbc5da817702d6367251bcd4927860aaa517cfa9069d12ae25584c89437104c6fc49df96b23eba12ec6dd04ba1b524dacacf15662bbc5558ae914fa44a4575489b9316226a4d9d3fb1a8e1b524d7c26527f60d324d6c395120d268e2ba82390b1d241e5928e32902f4ef4234425f842a24ea107c907041e097a2eac8170ba925f632c865d1a5525d63188a908c5f18bc3188ba892a708bc1158af4928f08bcab341138166044a49ecd6316aa08ac57d4903800e349414b8eda908f240c49e822f128d20ce4238832928314941f684c8927f15ac58f465f8cb227621e8c57913e20f4432f493ba6ee27da493cf171fb9240e118893e81cf558c073489b978e065a44bd3af24ad224607480eb0c0521ee84589d290c301541f74859a2ae0e6a427c33305b120ae37a8803806e52520cdc23f03351fde2f28b208f8b52740cb47c189d613c4519479f8ad63a2a0cfc19f0a4a1e7c78a87c50f3e177432d89e50f8227823e2c523033d1e7e4e989eb0fee2efa3b2c74324851d6e01a81ac8adb18e455186de833f15b40cf86df04462efc4ef456d938e067e2b686df0446067a2b6c9bf0c721b7c11189d30ada22421adc35b20151b7e0cd804a8bcf33742f38b4a8d73226c5cf465f8796327a32ad15d1e9a10aa30ac95312e905362b5814c8af715e453245178cb2200a262c65b19dd0fee0e18940877f040cafd421b874e3a620d2c2fb034908262b88e3a83a718c435c419b8436066c3ce9439077e13140e9827525ce17a42fd82091552387c2bd8ac2877f086c0cd879d04ea0efc262822f25ce17a42fd8b2d2a9e178c4be83fb1811131610d819b0f3a50e403c81d325ce17ec725807918ae19521dfc0790436066c3ce943905f60efc26285e90bf6274c5f287eb0c9e53f475644c5a5ce066a1dfc1d316ee2e7c5b6865f0c72226c5cd41d386e209fca7f8bd310aa17f4973419b877e086c03c860b0336074c25d861483a71314aa7419b843601e430581d309762a0c0cd8a8083a7086c03c83bf0c16131428b822b03a5145e57886390a2d1856aab8a6d033629aa28bcb9b03a6197c1158af2898b13145e58b0a877f01e410d860b077e12ec553819b153d0efe03c8615077e18e46038b112a822f842f38e86877f01e430a83bf17362d1c28b43bf877e185657f8b9f16da2ddc2f3819a8c17192c2ccc3711912191c3ae843b1c860e64421833303e20e7228bc65f16310efe5be864f060e1f9438c8aed1369086e10d83bf0a2e28bc4d085e32a9d0efe2cc821ba34e1f9438c86350cb2145c10d8b9b0bba178c3ad8ac284370efc28b8615043614748d387e3211e18d432c8b9b05f601e46ed86df0c16335236fc2fb0bbe182c693421ba34e1f9438c86350cb21b7c5cd85dd0bc6086c3adc96118111b7e31a865900f219565cd865514ad18561df86150c960ccc0a9835729ca0dfa30ac2fb03ea53fc1ab90f306fd145e28b89d68bdf03642f7421b95c22b0c10d8acc8bdf1b7c1ce45178bde145a305d0f322fd17be30a89c68a2f01e44e743bf80f217bc1df851714a6555caa78a7e83a7074c3058b9a8a2f)))) (q (q (ReplayFast.packedGroup 6 0x11c43be802b1fe20edc3de8e67020e042c6e98fe305760ad40688ff91fbe1dbc6739195048302cc23186e11fda31dc12047bd9fee3fcc23887bd0d661dd406847bd9fee1df40158ff1076e1ef46e9810f1fc60aec7fc8ce70a3e437a3dec02b1fe23fcc23888571fc604443de4857876e0d6415d80d11ff21dbc673919508921d8416f87d48f7b00ac7f880cd1fe611c41ac80f10f7a1a7435387930eea4f523decf61007a0d643ef402b9fe611c41ac87bd0ede1db48ca875f00563f8c0858111021e399c7b08dd3007a1f7e82e8ff480573fcc15c82bb056a3fac7fc8fdf0ece40ac27e84ff00563d1a3dec3591fe603c424a844d1cce042cae68fe28efb3fcc7fb84710102399c083810901a2374c7b08ff306b203c42d5868982f23fd22d5c0650ede1dac8ca8011000601fa068c3591fe603c424d40819fe63fdc238835901e202540408f1d00ce071c0684081812a3fcc7fb847101e2036c06c80d30b563d8408695971ba63f8c03287bd13fa02047a38feb0252374c01e8fe306b23fcc07887cd0f961a7c35386ab0eea1df434447cd82ca51323dec3591fe603c43b584950efb041422a8ff90ecf031c7f6474f9ba600f40328fe3012a3fcc238835901e203642268421092a4f8c14682910ed631dc7ef89fd01024d747a383491fd516ae7fb81bd012a3fcc238835901e216ac068c7a501a21dac27e8495089211343b345ab83be0d640328dd3084e159c46f43599fe6036c2058ff5083e10642098dd31fda3fbc0878107021a0ebc0638fe31cce3d847fc8559057616ac7fb8359037a432c3be84cf00ce3c722d5cff31fea107c6e9810f1fc6104c7f784191fda031c7fc82bb08e604347b08559020e399c04a80f109a63c74033816f0372456a1accff31fea10647f6841f1ba601542098fef075e034c454810d1ec2156406d92ab0b56031c08785670e9e0e7c7f592d706b11df67f98471012a03c4a1880d10892113427e876789c23fc23a7c0d701b2034c4548dac8e63107420b8fed0e1f031c7f7470b89a63fba358d38101ee0a341488f930d271b847ef468981560a449b48fde82e73d846e9816d02e6492476546158c82540c948867a8bef1dac8dd429d853a1cc438545d7847208ec25a44f79b2a284a275c27f0559121631e836317b5087e32c821e88f74ec40cf88f688bb1d3c26c438f8b8232da0fbc63f0c7630e209bc40b0b1e05442b98f8281ab18ac2e185b7162638b48d6406f81aa07bc291806f0dbe14841c785230a4207bc2b3806f0dbe325409b82230c9605447c18037004a11ec24281f303ee117430a84f7177e2572242c5670a4601bc0f786df192a148409b81511f0600dc01285a70912121223dc1510b4e122436f864b09d611ec242c6890c0a08f490f890688f707cc0fb845d866e40fa09bc01f00620fac7c1815081ab07bc42b852303de28440378567143a177c02585f7162101be0f785210a46159c2f48137044601bc64a80d50b82181411f890704ea28645968a1c81ab03541c7c58d07d10356242815080df148c51685210a4607bc1c7857900de501409b82230a3603543878a6281ab178c67f80d526b2346a1c7c9d50a4250140f7851b0a46159c52c838f0b6e117423d88f714be56242eb8a2d0792287a2ebc1f311fa333c45c8a63098a347a23dc521147607bc50f85230a42146c0f7838f08ba16dc09b85670bd20f2447a8cf108f61df43dd881909da103c4b7958903e622e46798cf70ade18ec2cb445d99fe336c1e48ca8871f146c523865d0a42501409b85230ace077c2f487cd11ee07d45068a3b094228b453185df08621f1c3fa87df0d261cf43de8767071e0e342eb86b108b91f3623d877d098628ea23dc223285904de23d87cd14b2148c29081ef08f61f34037851b0bd204dc5dd8ba300e6274a09bc5670a4614840f7847b0f9a287c03783e9026e267c1178fb91f963f342e483370826107c2d3818f1b8d04de290856703ea07dc0a388f701223af477c8ef51dee36141178233026d1f360f78567090a407491a874f89b612cc91844859f0648d43218035096248c426e447b8b82148c2db81ef0ace181450f847b0df2496458d82b113aa11f64cf8687045226ea23dc1ef0b1e15cc7c1910283df23c424285230a3611ec5c585670df207bc0b287cd0dbe14842a8874f0b860ac47d185c7018e10a4ace87c91b9e3f647eb8fdd08fa11d4950474f8ace07bc0f981f50e9e4a52478c5670a4611ec37c81ef03ea1f3430286df0b860ac42e387c91f6a267c50682e513751216291851b08f62e2c2b386f903de05943e686df0a4212143a786df0aa2170c7d185c7018e10a4ace87c920ea371c5ad8fd28e9f159c291847b0df21f343a7448582ca102c2a884fb0efe458c53f94dd090a1d3e30282b0890b170c2e387c91f7a061478d447b8ace07bc0f9958902ca148c3e686df0a3615442e1847b0b8e10ac32a818f0c0a0ac43e48fbb1f863ee45ab8fc088f7170c0f986df091211ec42e875301de0b54483447b89c207d419f85c70f9211ec675908b19e511ee198890a83df159c29185210f9a11ec24281470dbe146c3a788f110ba181415889070b8e16f4213810905aa099442a922303de0cdc0ab894491e3146c29185670a421f3423d874f09c2181419f85c3028e1b7c2a885c7084e23dc3e48007105e) (ReplayFast.packedGroup 6 0x33c7f784d31fea05bc78e40cf80063fb40838e6700923fcc22a87e90ea21aac3be404182ca0064020812b253101060018fed1fe6374c0208fef01b6035c06c816d10aa399c22a857c8083134c3bc40039fe6000c239846f0e1e3fe2015ce211fbd000e7fa80030082374c01581790ef205dc7b0914d1d95010600c86210c4e0d647f980d3021e043402a8fe31ec2156402084df075e1094454935b2262164433286770bf23fe2020c1071cce043c7f180550032188431383591fe6034c09584d325c23fbc043817f1d96011446d8ff1076222ac39b821d076a0aac4d5402b800600641ac8ff31ba601047b0855900563c7409584d323f23fbc02f93ef0f0a13e425c814a80573fcc0208f61000a1b4c3ba91ba800b01047b081b900320d647f980f102aa491c0028f47266e0e1c015404180320d6406d80d701b2215473387cb0d3a458c36480411e3a491c0d58f46808300641ac8ff301b604ac26992991fde07c407294dd25ba0e8c7f89261088d000e00c86250c42189c1ac8ff301b603640698feb0006399c0208f61021a21c46e98fe30572033c0e081c51e8e3c742698fef0f9a1f2c34e916301ca53741d18ff115422334224819c819f374c01e809500320d6407891ed18ee084c99940419fd6077c0208dd3021e0e7c7fa80411ba6043c7f18389057206ec0018e6706b23fcc06b8559019e05940ba816f1d96492478e40cf812a167c46b88d3097e2082020c1bb0006399c04a801906b23fcc0788065007a3fd42ac81790056417434e86a30d921e9437482c306ba1bcc9b58f471e3a0d2c961400386b23fcc0788107021604246e98fe31ec20e240dd8ff50056000c068402b8ab205e48cb905c80333fcc00c802b1cce033c7f6804108e611bc2368ff91fde3fc426584d108c64eea020c02b1cce3fd43578dd302123d840bc8ff30ab24a840678fed0056399c0848f610d5e374c00c8ff301a600fc0208ecb1f2610847fc85f71fde143478e84d5099a2b622fbc0cf0ecd1086002800900063fd43578dd30056399c0848f6102f23fcc2ac810b1fc600641ac82bb020a204c3b78f1d230e134c1fb8fee81a3019474a85f6819f3fd43578dd30056399c0848f6102f23fcc2ac810b1fc600641ac8a6f0d461a9c3748775020a3fe406880cf03d20e1c1c48feb0cee4b72015c6af1ba63fd400c8ff300563fb4210877911f61c2a210c6e101a6036c00c80d908423d844388fe30d5e374c1ac9381051a0a5c1488f9325ca3f7a015c6e101a6036c00c80d908423d844388fe30d5e374c1ac87bd00564e023efc46d1fe11ef637080d301b6006406c84211ec221c43578dd31fea3fcc3bc81771d96048426a84d3099a0ecc37a819d1fdd1b8600c8ff30892113422a8ff12a163fb2210c6af1ba600f47fa801906b23fcc2ac905d02f21a7c35186ab0dd21bcc7a387bd1fda1b84224844d08411ef63578dd31fea00f41ac905d0d3e1aac3b2d27f1fe51b167f884fd08da1d9481546af820e399c7f987bd1fda11543628fef1fea04347b0855900320d64078927f0d5e1acc3748775092a033c636816f0fb7134c78e47bd8d8a3fbc00c80db075e109454746c5820e399c7fa80191fe61b147f687bd08921134a858ff08f7b3fcc237810d1ec23fd41ac82bf0ede1db48c386ab24d21df60838e670dc303c405446c5821a3d840838e671fe6115489c82be8afb3fcc078857d0ede461c3f4419d9fc63e4c0ce91c301ed19ce7a38421aa663fc216fd1630fd100667f98ff7003209062a98ff480570a3414b82911f263f7c030907680333fcc7fb847106b200ac7f780191cce09047b0810d0222374c7f1803d02523fc4226874f08420b7c9f14129821a374c01e81111fc604a47f9847106b203c4339849527c61db463b86ab0faa0a3414886928ce73fcc06d844908aa2de47f64241812a01ac7f98359077e04a47f9847106b209046e9810f1fc60ad47ef80d10ede1db48c386ab0ce653747f846739fe603c406c836901ee3e4c972828d01590da6224845519ce0ec47f64241837a3fcc238835901e2036c120876f0f2a1254224844d08aa3fc47f6916b27ad090601e8359232a1f7a094cff902523f8c0888f6100d60d647f982410ffe1dbc3b583690f2617cc098436986b2461cae342419ec202547f98359077d04a604a806b1fe611c41ac80f101ae0aec08283bf0ede1dac7b091950f4a27f408681c71e8e374c78e87cb02520da200cc02b1fde01ac7fb83591fe6042c0848fe31ec209047f8809b00323fe415d83be80333fc41d581091ec2042c7f181071ba601ac7f98ff706b217a400c86731fd9006623880431512112c9f1876f0eda006413687490ebe0ad41ea8b2d0ff119ce7f883ab02123d840de810b1fc601ac7f9847106b203c43398fdf11e62a92339c05b1fe2042c0838ff30ce606741529076833b374c63b819d1f2519ce1d58ff308e20d6447c424182163f8c7f9847106b203c4120869d0d4e458c3ba8673092a04141d1844919ce3fe2120cff308e20d640788241093519ce1ac8ff308e20fda120c1091ec201ac7f9847106b21dbc3b5918704824b1c008424182163f8c0838dd31fe6036c15c82bb056a3fac7fc8fdf048211049dc803707461b14a0187db0ce61644164424182163f8c15a8fdf05763fe40838dd304823fca015cff31fee)) (q (ReplayFast.packedGroup 6 0x4940408ff50ab2040c2058155800a491c36987750939049e68587e8824b000c224845504fa399a07ec19f143d03361828e35107d02060668fed1fea05546e9841d0102012491a8a0f178a067c55e822f112e3e4a040c049246a3fd45e28135009248d47fa8d5d03ce020473c80030b6244cc7c9829b1ccd02060668fed1fea05546e9841d009248d44b58005051a020463080fd0b1e0824acd8bbd1ccd03f67fa8049246a25ac09a822306361c5c3919257024e049410494bf1822228c6314081819a3fb47fa81551ba610740218049246a25ac00282fb26fe3f8c0be80fd1e3a1b3c03f80810d3a49ec7a341e79cd630420d1c5cf1ba5033606680492b3905cea2a8f4682db1f2cacd8e66819b03347f78049000a048409190ed1e3a3d1c22492470da643343ba8ff502da374c8698f61057e3fca0b6c00527de3fca066c05f0092484c1d783eb089203347a3959d0066045409281211e3a05b42b88bec82db06fc1d78005263210249ad92591fe203b42358ff7248e13fc36586d90ebe068c21c833905163a92066c04900be5152040c1231af90126263816d1ba63fcc7fa804901023c740a184b9000a3fb428e955f0d3a1b240b98559019905ce00295292abd05b602481558006173a0a1c0030832107c7f68dd300be0232040cff51fe6020420c84c71fd902067fa8ff301023fbc02484b9000a134c7fb855312ce13e40be878329b63d82040cff51fe6000c0a180810ab2154c7b08ff703a205f40fd41438a3a12a47fa8ff308260fd40248f1d09b6137c294864701ce374c8698f610ab209645c78cb517f20d9418287d081cf00149f7850d219a03367b09247053e3d1a040cff51fe6104c02484b9000a259c27c817f0f0a4fbc6e94049819a3fbc292840b1fea3fcc25c8005000609f473380491fda0f642148dd327de020486687851fe213e42ac85531ec23fdc0e88aa103f63d1c0be92471e3901263f4804908aa039a066c52508163fcc25c80050006109c2118dd31fda1474021955f09c209f434f8ff112161d1c06641299cd6302a07bd55f08960e9ca00869e819f0a1c73340cd874e0f4a056d2471e8d020620b802b875611d447c87ca800b3fcc0158165246e00ac0028f6101023b2c02b8165000602b40e690b30a4207ea040c0811ba502b63bc8dd28157113485440a1a72a20aa015c00302ca00ac7f688d51ba63fd43bc81772a723b2a023c0f92b2602a2015c165000600ac205841b0122374a015ce6708aa0f0c0028f6102ca00ac0508029008d02860028f610032115407c84970eda1aac93f40479fd6027c05080a319123d1c7ef8469067a2342015c02b1ba63f8c733804708aa1ab43b787d501ee201414682911f261a4c7fc40479ba605948ca876118ee0204765805d02863b2c0908778805700ac733404185be1d12015c165000602442138ff511f63fba00cc47308e23fe44578ff6800b059400186891ba6001478e816723063b2a008c4550a8d00163448dd300063fd40ba80891d95000e06b80050022399c083800302ca05ca001c0111cce041c6e9810b1fc6000c7fb80051ec23fcc1ac802b1fbe00641528c7715ee08d4353402b80ca026415a83be8033004473381071ba601940858fe300063fdc0028f61037a3fcc2ab847100321894310862701e2036410e82831c420d147a38feb012e0e24a96401180063fdc0028f61037a3fcc2ab847106b203c404a802b092a1db43b587710d561ba40f381e5015205940008047007a00447c98dd321c63f8c17080ac80573fcc22a8fed00563fcc06d8449089a4f5c7f8400580063fdc00c80db01ae036442a81111cce3f8c0208ecb019a1b6c055828d052200147ef8f4703860874141811924b902ae06686ad01ae036406d88551cce04346e9803d00563fcc078907f1bc202ac7f68ff108924f5a066c0411d96035c06c80db10aa399c0868dd306b246543e5808182ee3fd2020c0d701b2036c42a8e67021a374c01e802b00063fdc00c86210c4e0d647f980d3024a0a7c7a381c30082020410986f50746090c11e85790b1a0a347f6845520fe1d341ea408181ae036406d88551cce02540868dd3007a04447f18ff300063fdc238835901e231dc7c987610ed20a5c34f82bb0d563fe46f080ab06d23fc2020c1111fc6035c06c80db10aa399c0868dd306b23fcc02e805f18ee3e4c7f68761052e470c83f402b89fa3fcc0018ff7048201047b08111021a00ac73380031fee033c06680810e9e3fbc0948ff0819f03c47f9835900063fdc23885310f2e1dc424d40419fe6000c7fb8471003203c406b8557037a010478e85310f361bac0f2816f1fe900ae7f980031fee11c400c80f101ae04247b085570056010609581bd02c614c40b28c5e80573fcc0018ff702123d842ab810b1fc6041c6e9835901e2036c78e816d0a021b9c37186eb232a29fc3ba8a6f1fde04147f692ab0b4e3fe2002c0190c4a188431380d9051a0a44015400380323fcc0018fed0082033c6e9955f0d3a1a9c8b186c90e861dd43f48fef09a63fd478e8005248e3fac7a386c1025e3b2c0aa8f61033b0a7c27e851520563fc20aac559151220547f840cf8082000c7f683591fe603c4083810d019e399c7b08fef09a63fd478e855903720d8476580510eca1ab43668783248e13e47a384b928a90106020810d1ec2) (q (ReplayFast.packedGroup 6 0x156440887710dd2079437981bd1e8e2a847fb40a78816000cac180e68107002476581190d3a1a7c36b86ab0342000c0e181c11fee3fac24188a710b6029a040c18311a9010e00281db03a23c742808f608033557c8f38a88801300ac040852100323c7409080091fda3fd40a28dd3083a010a040c0191e3a00247f68ff50056154400286a30f0a14840a28dd3083a13ec00c8f1d00561484090925700a3148c36f40199fe601446e9801902463d1c0048fed000a49f4aaf40518032000c0158009230606247b08ff302063fb4092805102463d1c2a8815480a300247f68ff508323fca00cc0091fda3fd40018019081610740d14019829e00ac00c8f470102020c6e980510a42052a041cf6100123fb47fa802b0aa2001403a803d03321a8c37486f32372399a040c0191e8e3fd40158551000a000c92386d3219a1e1c35184f90972010c8c28dd2808700140b6401980123fb400c8ff700860a7c28e81470312374c7f984710339010e00c85670055006604f806700323fbc0048fed0056000c24381d7102a01dc0778ff10a4213f4159809b028e010c7b081b91fe611b40819178808700247f6802b0aa206247f98aa91ba500f6021905c803300ac29080191cce00f40408f1c807b053c1fa80091fda00ac00284db0a6e14f403b8f47024e3fca00ccff31fea00247f6840f00561544237812501f244e424a40099fe600247f78ff5000a000c237841300321dbc3b59195007a3fc40418e670f96374c044918303123c747b081b903d1020e231827c803300247f7801901063fd4209846f00be00ac2a880050156374c07f8235092a399c22487cb07e21a8c3c2858d0dbe13ea055c0091fde3fd40019183031220447b040839fea104c2378003076252b47f8803d0ede020c6e9958303120f5c7b08f4d047a0afa041c02b0aa203fc11a823d092900f67fa84131acd00667f78ff5082611bc0158551000600641d885251fe23d3473380f90155006625c8fef1fea104c237802b0aa2001427c877f0f06458c3b794dd1fe200f429b8018807b531c2b3401989062d449ec84491cce03e424a400980be3fd40158551000a000c08a80091ba6109404590d32b3a05fc25c8f1d1fe6159c0a184f90efe3aa429b86c900ee02b2004cff30012399c01e81151fea00ac2a88005003211242268ff109c24a8423885371fed00660028ff5083e1f2c35387750d461ba434f86ab01e600ac2a8849508e211cc2368ff71ff23fc440a80a30d623d1c7f186f300323d82004cff5000a000c899827d08c611247f98ff108da06fc6e980ff083e08d43b7876d232a1d7ca05807f01063e4c00482a7054a10dc06384e2837f017c0018425011904560028003022a04840918f1d1e8e06fc10e8e670846464c3698775046a560c6e942359fe6000c13e8ff50056154407f841f02e508760908f1d02463d1c002821d081610943f08dd2843b048478e81231e8e06fc08a8ff50056154400291930d9a433437386a30de63d848698dd30f96079e20f8ff2833b00ac2a8800503cd05f6ae08dd282e7112423187df092904c607980050f96067435186851fed029e7ef80a71fc5039e7f98dd3083e3fd2068c1b90a0207a437140cf8f9603cc95140818242566a024c44908a24574733402b80923fcc7fa81311fda017c06885591ec242cc78e8ff31fea03442ac8f6102fa3fdc0988fed0102102c00282351fde10a46e980e727de13f486692471e8e14547f887fd0056112406740d182623fb47f980810092034410e8f1d02e611bc120c4231fdd087602f90b282e704c47f6805f009208d47f7821d037e05ca11ec44d1ccd08d60988fed0846020210ecff51fe60204205800521a207a434e821d18f2374a10ed1d901a304c47f68ff51fe60204205800500063d84068842501123fbc78e846f037207a43b5881083d3458c36483f7002e464a068cff31ec205f47fb81311fda3fd4040840b1ba603440ce8e6681a3040c0028003013a44cc13e844908c63fc404d846d092a1dbc3b691950ebe4174a0580091f2610dc15382a51d4a3f8c42480d11fd506760818005007a1f2c34f86a30d561ba405493430de61124339417d9fe611c47fa85530a5204c47f6805f010201240be8f6121663c7410e81e9033a374a0f4c40b03d108760e380050d921e4c92385311e8e13f414f41e981fe11c42a9920282fb14a40988fed010205f4229419d884a136a0becff31fea154c040840b000602246e987ff037a040c002876f0ee216ac8ca86e90f96020ca0581e91cce0b8c7c982a71fc504c67fa8ff30102102c0028003033a3fdc2a9847102fa3d840988f1d0112374c0f3d55f0d4e1dd40928800826306f408184710aa6001410e81310a6213f411a8f47248e1b4c3ba81e6846b00140918125035a12540ea876f1d2e3fac366836502b1087608187970ee2079e092849482fb3fcc0ce8ff708e23fd42a98005000605f478e81e7038e3d1c14f81cb09fa07ec29881890f2a374c8ca955e83cf3fcc0be8f1d010200149238127219a3fbc351955f084e374a0bec00302fa07340fd419d83ce3d848ec800301020f0c0f38f61043a3c747f980051ba6557c34e86c90e86067405641e78786020400181e71e3a0876044956e83cf3fcc7fa855902060204205812503ce3d1c09181d7102a1b140d641e79fe6) (ReplayFast.packedGroup 6 0x54247f840199fea000c20580091d96005c6e9803f00823fc400284bd01ee3fca001c0171ba6000c7f68019083a3fd200cc0031fda01047f8801908963fca00cc0050012000c9858ecb1fda3fd425e8965002e065c0ae95af00823fc400c8ff708ee0e9c6e9803f07a61d143a1843505da13f40d68f468033000c7f680171ba600440048ecb000a134c26581971fea132425e841d12c9000e7f980411fe200440638ff908f2005c6e98ff5083e000c7fb85530031000e00b80430022002c7b0800900060744269819703f5010e2a880171ba63fcc0208ff10022031c7fc847900123b2c01f800525423fd200bc01100aa004421380091d963fb40208ff11fe6112c7fa84bd0832005c40b8c92802f0024985401180223fbc0058f6100823fc40048ecb000a3fcc02190b71ba61a5401f80ff002d010e7f9800b1ec200447f780411fe215440218dbf1cce03e422695610816011a021cff300823fc47f784751ba61a5400cc00b1ec201047f880091d96001401f80ff003201fc7f686a70eea1254224803d889a1be4733401d89163c42008cfef00823fc478e8011003a53740248ff2803b0024765811700823fc41d58475000a000c3a887550ebe433421b83c5248e1b047fb8f471fd6027c4248ea5049a466c1a486750b7d00467f9844900823fc40058f61089a112c73386f91fd9002e00180111cce00f47f6800b08923d32005c0111cce007400580650959002e0058ff30aae040c0208ff108ee06f404d800522b60044733803d1fda010c02280c71ff20aec1608fe305463f7a022cff31fde0114024c4131fe901160208ff10756461c0728ff28087002c7f98557020601047f8876f217100f600e80111cce002c7f9855700823fc40028019095900760058ff30aae040c0208ff108ee0024765840b003a3fb402683a7089612543b7874928823fd200ec24108160044733800b1fe6155c08180411fe2000c1d5803d1fda03948c3801c807b01047f883ab00163fcc2ab810308ee112c24a876f230e039200ec76f0091002e0208ff1001611b47f9400b9fea3fdc0ef800b1ff200743988dd31fe600440408e66803b002c7fc80451fd606ec7fa8ff700823fc404d80091d96000c01e8dd3007e03ec82e804f0d460b0c374801d008615647f9403d80123b2c7fb800b1ff2000c0228feb0106029c04582c3003a075c7a3811903b63c740dd8ff503be00147f980110ab20bc473380d11fda00f47f740a79fee01ac7f780670fb5022e0228feb1fea06ec0208ff101361e94371800518da3fca005c00b0022399a027c065009d002e7fa8ff703be002c0f38dd301023fca005c0451fd60b1c0dd8ff500823fc404d80091d96002c6e98065007e03ec027d13520b9002e0058fed008a3fac1638ff51fee077c004803d1fde01ac7f980411fe2026c00181030ab255143ba804982e63d3201ec42509a61f72005c0451fd60b1c0dd8ff500823fc404d80091d96001425e803d1ba6012400580a71cce022c02780411fe20e9c0048ecb009a00141e9874b0d8e04f2053c451250901260208ff101363fd40228feb03760b1c01e8dd300123b2c024808b1cce03d422888950d6d022e20593bc80933fd40228feb0092020e0818ff2809301047f8809b03760b1c01e8dd3074e002476584bd009a462c3a4804907a500f6032841d01f644d401e404f88924572022cff500123b2c0028ff30ab201145ac8dd2808b00447338ff51fe615640818ff703be01047f880091d9602040278fef008a3fb422580830115011621480448117112c9cf404580220112027c003013a21247fc81dd00823fc4243804f01de218c15982cd1fbe3f8c082877304361e647f685f5075e109494440819fea0024205841327c202ac7f7404f8082000c85e81dd10c63a92022d3bd1ccd01060088e67008a013c0208ff701023d1c7fa80091d96001400180b908c63fcc7f684190aa612f427c80091d9604640028781228647d2022c041008a3fda020c0091d9602047a381190022399c7fa808b08c63fcc7f680411ba603fc36140418116004473384631fda3fcc2248ff500123b2c05380411fdd029e04580111cce00247658ff508c63fb425e8ff3083214942138a128117022c0128f0481170044733800301710106020939e810302047fb8815006a1bb2041c7490ede0afa040c0111cce3fcc0228ff50aa60024765915d08c63fb429284bd0a4628ca02ac0032b81011e7fa80091d9600140018183011601547f6930b189901167fa80091d96374c01f800519823fca00bd1f100fd00467f980f900123b2c02280051fea011c7f68419097a49fc00886ad002e0472023cff51fe603e40048ecb008a000c04083af01063fc4226846d0152011c359840b083e1dd46e9849900aa1fc42a9935b1fed020e04083af1fea3fcc0048ecb008a001405380831fee154c2388047254211246e984e100aa109444440838102029c7fa8ff30012000c0418f610ab204c46e98055084a022c055c4d30329020e04080a7075e000c0be80a300123b2c02280050f96033c22484e1154213f40418f4681033fd47f980f900123b2c0228fef082611bc023844d1fe20ec40558f6129923fcc7f7846f1fea104c00280031fee154c950849b1ba61dac53f80811e3902ae23780091d9601142098047089a3fc422480f9000a))))) (q (q (q (ReplayFast.packedGroup 6 0x7365368f6f1e56059c76f41c39102512a0dfca39037e36da0e0c525154e4c2a0dfc41d1f0901be29d806f23f906ee1338dc48347181436a82cd0c290686182913f06be501c13387d0833b198c58f87212ad5065e1dc93310c510656292915c831f334c22041838ad62584117886682fb063c28f947703061ddc325855102fa24bc292894b0e0a566440c417d82fa1774499818f0c961544332804b06660bec9bf81530b6e438486b93eb1945063e495817c830718ac2f08eb082fb18d44d441739726515a0b6c5e30b41055e3d4822f25a1055627984ed1465052e4c98139130d051634581e3082e37545668dc2828704b463b891c827b10b406395028277214c41f40e781ce385a09bc12f105904c69908a36825309243284127921a32c2092c429160d048e25889c0823b128443784c28233350461341118b82044452841178b1a35c4a1c41118b6e293431b89cd02220d5c4f29515270e31ba088c5c3022a044417d815329fe063c4cb9515142e045c03c8525189e1a2a08bc5c3142e16342e841118c960ccc2db95150221045699082650f3904460a986dd0005041661385b715c60cc452f824f1e66000a081c2f509d503ee11782e50a6a04ea07cc71912c103de981807881cf147c38840d59e622f640658b871ad22dea008c51b0021034ea4e84da8157298c5238431145900a64bd898080230044014856680a316341848afe8023034c00888cb0b6e00a41ce801d0c0d004629480110a7a14e429d80d301f216dc2e0805128de035452f80ab0a42170ca0280e70b1a44ac2048b1881cf148c2e08b5d14be51bc073948726be03ec93880f681f726d45b38a0b16c102ae2e085c3021e5604579888d041202aa028c52301a603e42db853b0b8214e42e1853d002214a430393b3243e014490e9583012201e42c7820914be02ae31281f70e0e2fc405540518a42170406980f90a76148c2db805100f2297c2e1940500fe287c29180790c0e17042e1813724b211f2028c53b0a72148c06980f90b6e181c9f585c10b861f3c014858d225601442048831082a11640258389141903e629d85390a7a1d4c07c85b7276503e629c853d0ea6148c077944f1c65034e00885230a5200bc00f802d0062034c2e0853b0b86023429083eb0b6e21d49ef930502a223ba008c0110bd2181c2db85c10a76007c017852301ca01e48db804a81cb245c48d85eb1231004687980d50b82170c29c853d0ea603942db8a5f0a463dfc07d801109a64d6c95586cf19c900460088595208603e482040fb8b6e3cca07cc8ed1cee113451640e581ca03d62e0833081cf0b2c10740e5919643ca06ac5c301aa14f429c875281ab012c2db852300f244ac9ad80d505fe0bdc85680290b1a14842d881511c5a03940ed870303261a844b640e58a7203ba06ac53f0a82210a065c9d30bd62f6201dcc1515962eac3728b3a8053148c01d85c3192a170428d856500de181c15080cb01aa19e496b8621039e00a4198933d06a613d43e240d58196170419880cb0b6e00ec2c6856500de181c15082dd15d2148428d85c3192a170406a81ed01ca297c07380f517e203de1a683510622552a073c3570702034405d890a81cb032c02540d582222f440fc8147088607344858157009625ba065c56500de181c01d85210b8632542c685c103ea4b9c1ca8397028e4b5c57380cb143e23dc77140cb8a4213bc4b489488153310c65f8b29172a2af403ec56f164901462e180d5143d013e5b18c5a8077170406581f503da07cc0b285b70aa201f42b280a90c0e0b742e185210a46146c02894870f9e3c4c52f804f10ba0bd4717875308d612341fa80e5080a039c0ae8039293a36840c281f70076000c56080f517e23df418186250b1e0f0c07b8e0b209e4a8482940f795c2187c2c984a10c360d043338a6681eb40dc8198dfd206a107c57040e7929a42ec2c78f4d21da0abc80581ad04ea0d3c1ab80d101ce298c2f58a6681cf07dc0738d531686323a073c56f0bbe17542cb40d199e633dc63585eb0c762d0a027d40500fe170c303804f01a2039657981832175034688282cb255e0cfc78985b706622d743e780d1293a0d444da8d0506022daa068c197113604d4485812880fb14ec065852300f2191c33e8679256221d403e40cf8ae6163a03fcba317b201fc5dd40cb8196473406580a90052044406781f903a24b5c0e685c301221484028814711ee2b9c0ab8ee125d625da067c5c3019e032c08888d50a461484028898b11ee287c7748ee7083e3602067c0cb072a146c17d81110b1e18742b986050a4614848528681088a210403c814711ee20bc7708cf6819702a430340ad86de0e72055c9bb13da299c4ea899f101619ba054c56500dd029eaa08a8114d608c454f408b93aa298c52c89ed1d26267a01fc847007d020e08593b28103209c373407f898a274a032c24f000501567638ed904d2363a027d46522aa2232026d4b91c150126a7f8153066607c421d40478c62032a022c56b0fed010e98e87b10e420c5c30985328083107c7d9403f929e25641148942807b14cc43d40198c26431a00bcda51e8609ac7a2400b84c619149e840098bc209dc18682ce800b2fc47b8400380163d84001844900323fb47f98041007a3fc2001c005002e374c001840b00123b2c01f8ff301fe01fc35387750082) (ReplayFast.packedGroup 6 0x163c1ce84670df1015691a832d0c8604d402f9587008a48dc01e81ed1242248c31f8305049e01541ce8357064a1c9407c895480ab190c91a832d008a04d402f9587021248d419685c1053e079c9d8403fa46a0cb40229237007a04d401f868b014a566404781ed00a9023e048808f04a9029698585251f21023eac3808f2b3102469e480212461023e0a781751242248c038c63f169d00fe91a832d246e029416e8397021623b405b88ff0a4a561c27b803f041a054201fc1350a4a56643818a91007e08649d84045826a190c91a832d00e20e5cac09439008a017c38180e8808b50e491a807107220cb4a26804506a20d3c187935e808b48d4038832d2b0250e41c880dd0c8603b42e08e8305fe391402293a907664a640b180eb081210b434384f6808b04d498595872b324ec462e8044810308346e04071a87200f409a8643246a0cb403880ad00be03a40f68091011e428406c802301020a0a074d59900ab248402a871d0dca248a040d235065a190c09a80ad00be5664ac38071007a0e749fe8349068a2b6c31d8081011e008c6194081ab0e04d434581ed04aa248443c892d124608a46dd8d4319562d3c040920a815b48d419681f5246a0cb4321803d00e202b4a268033025630ca056c135015a00cc14440ad955a058c8cc812101d2035c49489252a6a02442678179028901c601e8643246a0cb4056944d00e203b409181f5026a190c010808f0d1604c4acc8d65021a05dc4904131896600d401082592615048e09a892502420084047868b02ee35944d34121a462058c06b8091049a0952076c627025655f40b892e080e30d4c0388350815b04d43219235065a017cacc8e63052a05ac490810d124a02b418180ed15d902b63219235279602b41a98123157218a4257908c821b4e64076c71d00ab1eb402a405f89524c2c26f8c9d09b90156ac393d312a900f609a9235065a0974132944304c21b7499082632786008c0198037069a036407480ed011e00f40b181310d2e2b6cac39599149e46cc49089250ade17ac5924007a46a0cb4003826504c24c8413193c3004600cc01b84c101b203a4076808f02c6102426d803d0262240c48f90a50e0500f615480b6800f190c91a832d0242017c0f2810d000e00f402a92e109be04ac0e64055854e190c31384b3095205bc91a832d03ea48d4196864303ca136c419892905361c0a01ec007246a0cb432181e5021a07cc1cb805525c2189c257827703e6042c91a8391065a5134556834f18a60bec2e088ff02a228641fc895300790156085802105f602da003d235065a190c0f2810d1c7a001c1cb839101ba07742e082ff1c8a0154019857704d9015697082a3095e12a443c870303b601542b392772a2a055478042a382c609da0eec5c103b909b6259930e83bb0bec11f4007a46a0cb432181e5021a07cc003829f03ba136c26c862704d9077691a8643065a079415a81dd0fae0a8a0eec6430b12163491a832d1c7a21ac4d1823b055a0e7457f88bf05a607744e48384856b48d419693af05474a6413b429f8c8648d419690a508b909de381887884db190c91a832d039a12cc0fad23123320e720e6cadf25c1001e0f281f301ae001c0b184b302562b7a003c1f3000e137c31384a902de21e40fa826b1b0a361c6c688fb1b1505be2c69286821b560464893e10122023c12580d7021a00840b18879039a099c7508ec502de3a3a02fc643246a0cb4120827700bd09060ad814708124d6c25487fa80bf190c02f84cf246a09041368035043909b691a832d24624664a7f4241865a51341208163233203a40758409106e16ba120c033006a04ac31485c10aed0836010802502e33d2c0b1405f80be4c2c0909235065a0e1c0b8870307260e5c52981f303ea09ac6c68d75063e0714120805927922ba48e7828d0a3e2544291820d02aa13a45fc8bf510be2fda120d3191b123614003845108d2362c20c8bf282e3048491a832d10f1017e3219235065a329c95583af01c203ac243805f02e2058c26e894d1b2e12a48468ab503e60e5c1c8834f0e0622d45b741799166248a0b8c4b309ba04ac5dc93a880bf130402f82d08243190c91a832d048205e41d78171024254da0b8d235065a32446bd8ed71daa107c0b84179a46a0cb4648864303ca35ec76b8ed1082e05c6494817902e23a8c7488397246207cc2c693a88483190c91a832d04da09041d28929053e07960f28146853f190c91a832d1d9e35ec76b8ed51da205e447d8ea3000e117414dc10921490906ac093e12746092c764800704820a5c759426d84da09de048808f01b656aa136d3190ba224a4136840926b603ac13b81472492543213bcecf1af63b5c76a8ed31db205c42a98e911552513427f8e9e84db00d40ad8d7b1dae05e40b88ea324623a4212cc6290b0e2502126c68b02ea07ca0f6c1ed0d150926182863f0e461ecc74583290b36127c0a7909284833b540038ed10e6a3b3a06ecc8901b908f620e841f1f9508d6019802121f222fa10ecf8325cd04860908ab92635014e15880530a5d086e10d841d0832389a10dd06d083e3872107c85b11c907e6316897483ef22e4077867b059a181a0fac1f51b3237ea0fac81f0bd907b60f9887d03da05ac41141f3910e2034136826b1d6507b643e8d9883d3224c70241e787ea3a320f2c4a90b59)) (q (ReplayFast.packedGroup 6 0x12a44838e33055202bc10a8d3501c2057409f819281c300e418988c11f11013e199804e81ab22ec3ad8350809f013c2928647095202961cc85bf00e70bec483937e809f148407581fd066a191c254851d0a4a1e240558f76800b16f400282fb000a029403983e107be013c29283330d7a1be41d04029a3a60ac2002c521014a01cc1ef800500962962002c525014a067c28e807307be21fc0278335294e0f841ec84a903fa03ac7bd84c71d4e03540028647119e16fc01489f702d608545b28f0f025600e206ac0eb03fa22a406a8647024652fa06ac33503b23c3c0b5896f12c6257c4bf89830bc6145a002c37d000902960278089800e4d4203dc35f18d101ce2e1930b00e6013c3f94029866a07f4025802901d63dda039c04f01124d440278e570a4a4c2c03d8e31055e0994044851d02b602942708b51087e01cc19040a59c621b7c068408985f601ee292930b009e395c15482b104ca457413e828701ae49240a19355000e0ccc0a1404f8a4a12a435a804f2616147409f807b011221ac0528315134624c406a80e10562048413e86470c92020a070d2250a5e02848ae8ae914510356070852f0142539c57480d481c30ac4090827d050e035632385ee814b0ffc06e88030562029432a408985f612a435a85252aee013c1de808908064c2c28e807b0096171c068c33114be242c56280651815022625486b50a4a55dc16e804f2616147403d842b031206340438089246a1aec26d84df0c42191c1e089371caa0e6c0258a5f17e2242c068407b89c23dfc221842b00e7136c06d8088809f14940708073009e01eca1c404f81c20f6425486b501aa276c28e85250b6a035403980e107be0f0c25486b512761b7c31986430c8e19240278a5e81ab148403983d907be12a435a8525098e21744fb813102ba1aec099823501aa190c0ff8c0e8267402c14580d91ae103560ae885d09521ad429281330dee02da039c0e107b20f7c25486b500e6514445d407387be12a435a92750a3a01cc0ae813f183256140d784db039610940c940738c86149428e897101c201cc11183d907be12a435a80390422529c09c94f50275013ea7a94a717e20cc406a903105d22cd42e2804e827719243218a5f0c8e0f7c1e18521127e30bc69e8d291aa2121462c41398096039617d8aea80e70f641ef83c30a4a12a4017802d0a3a322414986bb01ca01cc426804a81cb12a409c40738c86191c07288f512222404039891882730c4c48940e187be12a435a80e10c8e49d429280e10a3a191c1ec83df09521ad409c8401080604ec43f814501b22a8c7ad879c828b3d3472482cd05a60aaa09dc64706f221fc11a81ad027504e6070851d0c8e0f641ef84a90d6a137c0ae949d027221fc09dc0391152555209cc0e10c8e12a435a85250b7e27da070c3d9084647ec07084c709521ad4292885d13ee466c44182d3070a0a04a24803881c3108c8fd83d907be12a435a852508520514290851d0a9e04e4070822d2af604ea0a2c42323f612a426d84d90c4205120a5c51d126d05160ae83d907be12a435a85250a3a0514898920d1e9a14ba0a2ce710277020401c41398a9e35845128f4d072214ba098d30b07c2217401c412182420d6a091c57712260486011893a80ff2f5c03f411d9646270a086ca39083e06fa076c8f71d4d03ae0f0893881d315146b794bc81bb15cc98b40a98152297a05bc753056102b63318bd70e420c1c18d8aab04522c72052c107085502460cf89728103084c1088b2b21d501662aa892680ab35249e182a880371c4ca804007800e01542e09235065a247402c80810a4a052c04885bb014a2b2c54c8ac9107e1c7438b87ad003629c42f286008037149491a8a9915922b2c2b5888f1116190c196891d070e0a3428f8ac70cba3a2c12483a9094e094412985c7131e0f3c17d801b0a461c540aa82eb1dbd02960489235065a247402c85250296171c91a832d123a263c27683cd153e04ec28f8ad2812348d4196805901022474292814b01223bdc292852302aa255a048d235065a247402c852502960f0c2dd86311312264c4cc899b060a18fc2b5851f132a197408e40818a4a051a02cd235065a247402c808109e6255a040c5bb0b8248d4321832d0102171c04740818c86171c48e808102960fa41aa8ef68103023c985804500be54749378080811f09040f240598b8201644cb85c7246a0cb448e8521028e052c54c8abf15920fa41aa85e31aae39aa02cd235065a247425c8139028e17042e3898f07d20d543474055800e261a022c4a925c2024426f40078b76001a01fcfd51f9a10347ed403d845e08a459740078b8e48d41968007026a00f401f824b00aa01142c680610d7a08fa02ac03f00b201542c688031209015691a803f065a092c01e8135008b4c2cac384f7008a093c2e840459246278409c89be807f00fc17d8045026a190c91a832d00aa023c9858d7101ae058c048c12b0261023e02a803d246a0cb402292370d16561c27b808f124613b44f0408f829e190c91a832d246e1a2c127863f011e09541ce817506ae46644908323096604ac39287290c5203e43dc85692762166c2c383f50749023e084923129b2008429180b880ab190c91a832d008a48dc01e813500be07b4ac389211246093c182863f00aa1ed43dd80f90d324ec419286cf06ae) (q (ReplayFast.packedGroup 6 0x7ba04cc24f01f208bc2d140959a722b741278c20804306bc0d6802101a9024e2e1801112d5023619b804f828e07f407580ec8027013c00983870095004e0098093009d004e009808d009d024e0cf8013119218e4327804e811b16dca7e8868802721443f280130f7e2194971886c80270234027864b002602542cc851f009e01e404994e7012f16dc0414093812e024c6d540978a1602ea049c2fb055a040c027851f00f2192c049919b0a220d2c0d381a9118e2c2c2eb80ef022e10141e040958fca1e2c00880130222025c02780950a4a01e41118098812f025c04d88b10a0e14b42948d4b117902663c58719012e026ca7688c32942142204ac7e5002600443c58719014a149c422945d0fd61ee43f287bf013602642db943910d2119c973858f0bd215a42ed80ae8027034402780db0026025403c82a1289e4b9204ac0d101b6004c7b1809b012a02f473485b710d221141278834817b119c47082f7289d004e2bc80c10026025c04d809501323d2473685b70de202f46f484490a3e119c80a8083293a403c8998f23083641f40b48edc81b7158407340d18c16013a046c84b0fca1cbc04640a5812e026c05240afa1e2227a052c8ad25b222c2046c3431079013e436809b10e60264a2f85c110c900b605284c7000a029401690d3026a013c00584a90a4207f40a0818b0a3a02bc0cf8a19011a40fc48584f119b900b6198802c815f529c4628a5901b602bc4e68c2701a2338a06dcc3919ee03445ec40af815e14b452340af93da02bc6358b8701a3178c73540af8c7a0d7c2bd866c805b029426380af014a00142548521005a050428e85b3011a012c52c8a2d079602ac81d408d89c20b640bf84db21b20232057c0a5001600146ac80d1143202bc0cf85e30eb103460028f7901a23dd42098f7a81a33de405c8f7308323dea05cc3af0f1902be50c819f1931029698583c3009629645988a6280ff02ac50f8a2d253a294202bc1d109b5013e8ae800b000a029409a828704fa035c0578057249201fc290802d040e28640cf804e80ff1e3409683af06da24a202bc0a5015e457400280570f1a0ebc1b685b280af0294057828722ba066409f800b04fa036c02b8135013a001425485210a3a358405c84d904be00e4203804b118a529c52f840925660c0ca7a807e8173135c3d040af801609f406b800509520cd40c085210a3a454c83140a5813a002c00284a90a4214749858123275249bc02d8d6100720ebca3385c8814316bc204404f925231946618cb317fe2d545ca402d81d6067c73a400b8c8e12a40168007001616fc0d185c1198a0aa2005c02d009e153428e90b10a4a191c00284a90eae0294644867b02e6002c9858077063a0d4426f90950b4e02840c685c1071e0bf4a9d85d30ba202bc133826b0d16372c20c8dc4815f267432d899113361a0c4cc4045821a28e420c81be801700b432380a50cf617a4644851d000a1d5c0b9804f2162148425483c3098e031c86c8045293a061c0578351288a002c999827511ce32dc17e80b9133a1c044cc40b98d0e120413382690d16286c0f140a5805a170405c80a5261502e6016804f000e4904323851d000a14943ab854b0952322c0a48e48814b12a401686470a3a1494858831d09be02840a08931014a170478540a590ba27dc18a88830776288a050c007212d013e8588647095204f4a2b84dd24664c2a016c4a90c8e013c0258525005a0ccc052402d81c200b2027c875009e028428e80b905fa191c25480d102be1d5c5c98c9701dd034632384a909ba15342a587528173013c05080af0a3a02e432384a9020a034409084dd0a9a04245c941218c8e057c0ae803902122e4c077840509b104261bb827f01a9034602780b9014202bc08280d10a4a147406d844328c602bc082815d0072191c46083dd01ba0ab463884d328e9034602780b9014202bc08285250c8e001425484df01a20ebc45488bf07da532c55c40d18952013c32384df014202bc292851d01b6110c05c80e1096e101c0b080d0820b0094a3d831481c3191c6a583710a8a15342a58c890eae0bcc5c981f127f902e6050804f015e14940959577017204249fe809d009e028405785250a3a04ac05c80db0886191c00280e1020a00d410488be820b02740578525025602e408480d701b255dc0ca8521007206b446083dd01ba163c9ed82a506a20cc430381052482000c7b3883b04d6267a070c04f01420274057812b000a0484070412b813a009402d8314824300d49d4831481c3027402780a1015e001401c8f2d01c104360868db281c3013c050809d015e06542928039000a32dc323815107860ecc2638a59038227dc13a83450cf617a43808a62815f191c00284a9004600dc5b8830f02962502050c04f0c8e12a405080230a4a097a050c02d0c1202bc04e8647000a12a40ca852501c24c2c25b8121014216bc3c740e1813a14940ca8647187a016c37c8877276902be323800509520abc1568215215a02bc985852500c22adc2c5833118e255ec18940af8282191c254821504860286254813f0c8e08541898589297d00b63238005095214942df80af055e0ab410a802d028204fc050884d01c100b68568647095208549858061156e162c6388313077200b45938192815f149405782f91c62048e543930a815f14948ae809d0c8e) (ReplayFast.packedGroup 6 0xcc40c8408380220074024802f00ae21741f283db115201cc09285c106a60d3c13f83311b420642039cc3503fe23ac517405785fa5592017c049012e00cc2db805100e61eac15892bd0a3e06c42309591003a18142ba8037005e020c2e185c1002235f4064896b01a64aac05b815f00ae3202069c1ff190103260648409048a238ca6940c986fa0cc467e409780e6402a041c525009101ce2e08051003a012c5f8837d0b864ef402485b700e64f0c2338465066240c48198b6b205e03246fe40738b6e3ccc2e0801d00962c0a028c0490b8616dc323875d0142014442e80b303ed014642e875d056202dc3028e4e8093170400e83310b6e170c7998049160e170c00880790b8216dc0018119133e000c52f824f17fe302c24881e8809316dc4d182610b820074198807900532c24001401da5ce00742c69439005216dc0418116803b170c2e0809706660bec01480510b6e01cc00e91c50022268c024818d277a50e4234823b0956149a024c049005201442db82d502a212243014097809200a402885b705aa170c0a9937f039e0e141a282c91bde122408b82d9192a4ef4a1c40498bd201442db82650b82170c014898f13ba01240a9800306ae093c52f837f197901262e0833305f600a402885b700e60b5400e91c500220124962921f1bde12241168281022e037418a852708d202d415280390b1e0574259942e80930ccc8e294ff16161fbc0f5804880e70b54a44860280a300a417d879d055a16dc028808329cd01463ce85c30b1a00a42e085b7022a0bec15693bd0476088c0088111003a47141c3828d0a4a4cbc30385e91122467404b81ad15fe014424488dd0c0653fc06a82b303be16bc31984d71e1207ec0b280730ba2174c06986a90f860c7c07681590c9a1b443f687150f460bbc249856281a713c4631821b0a5a2b02039c98f13ba01cc5e28c6329da2efc38b8a5f18861c8c2ae4073958604c4510934b2ab1014600e802905f60ab430385b708ca224404b81ad002246743ce85c1238a01cc02882db1fc9025e17d85c30c0e0044014801d0b6e22448ce85c1006a087403982db070a0c44069835280e7054ca7f8fb10665007628f802905f6007415680970349007697385b7095e00a4039919b05f6007428c948927d501ce28f80e500e60b54973407380520bec2db860711220bec28f860701ca16dc01480730a86487a039c2fb0022054ca7f86070b6e00a48e28def00935364a0d80ee805300a464d80290a3e14748e282fb06e60dc42e1864701c617043ce82ad00e626b4199823b047216249de8225032e064a014d1c50876002c00882fb0a4e4cbc05980290b8248e402440e3a84e459407140d9a90650fc23f835f060a1d04390869907160e34a7690ef020206f409540998462026205fc56b0c7e03e439287b5221a3f3c87840ab8eba0362054c30519f5021632384af271e326caba938d009616dc2ff81d5035603bc1bd89f316e206a42b993fb096a170c2e090cb0b12181419892e1133e021463b407f8a3a17042e1875d0a4a520402e801100960cc403f405d895201742c383df0b6e170448780f707c60f9c05f83dd0c8e1d742cc86090a3a4fc443a89d50142210c4cf89bb015608a4730405d827e008432388390b86149498584a90bfa17a42db85c100ba163c3d580790ae60c5405484092746213a02ec05d12b504fe09c88e1027e0dc4521413f90721d7472788430c0d04f61898c708277184445b8b17140904e61b985ff257d04ce292819a8043191c6a58bc306e203143ab854d035a549c0104131972e0d8c5ba4013802649ca096c0132a8904ae009881a8247004c4094121802643d2089c0132799043e00986be821b004c90c41058026462a081c013213d0156990805481db309c61c825b183d038663984e518fd03061e4868c8133179429940198af2038411f85bb127a006456a80e1003229cc04c856b01da2a6a00cc019000e0384a42915528ca02bc060864103ee043c34340c1803203840039465015e03042058ca7081200dc01289b3287a3e740948dcc8133006416e80e1176e2bec2f2931d0f621bfc04c40c180320b7400380e1015e102c3208579216216ec302823f290a51948aa950303ee083c085810f1642329c98c84d308d2030400a87b1026a1bfc390831b176e0266546908516d1006600380e1015e15e42dd801916fe2bec11f893d04022a343d882e50dfe040c1394019820a15ac057800701c224f404c85e5263a1ebc3d8877b0e4204340b28019218e01bc30c830506160c6c60e8be91536160c683816d250a1a92086c0e1127a041404c85e5263a1ec43908579047e001c19795011f5a2fa41728a9a81330384539893d0af208fc082856b015e16ec12e8b0f01f218fc04c824f0f6a166c20b8f9c821319040e141058b762edc00380e1015e15e463d8b45046208fc56a80fb05ca040e0208fb481db1794118950481d7085c9d340e181c214940578a45039228c206cc52301d603b432080d903ed03b63a980ef022602cc02940eb8ea630d442a85250562200c51f833a81c301bc07040a18eba54ac72180a123f50386005852681a301bc29340c184164c7406083cb19ad03069ac931d1a5902f600393488033198400c40af815e28542e38a4681771784183872c815f28542e180a5833e290204dd1fd0a76)))) (q (q (ReplayFast.packedGroup 6 0x26c05780bf0dca2ce42728b4a815f102c03789cd15fa13940a68a348157251c51a40a5a4c2102c005887f0156034204dc63f0e3a1c5c3dc87230b3a3f3c19240978b8234e2048c68d018227ea02bc0570122025c1478fc9082e3f3204bd00d082e2992048c057083a1044532828f1fa9015e0488057051e37ac2078de6812337141478de480a3116402880911b8a0a5c6b5409180ae0a5c6b9840f1ad9015e6e3840f1b990146028841d082225e47ea40518e1a105c7e482971cf900fe01f80511f96103c7e94051882610647e4404b874a1a2c0f189df078e103c0dd4025956639ac0534023804600942bb4011805e0174008804b009a1f0400786530fd61ee402885710122274c7818a050bc2015a048c7c10ca61fac3dc87e50e3201346878a050122047c4f540918bc202444c240798a3e004a028c02f0b6e00bc007804b009a017400887c10cfe19343f587b900a2163c111807913a627444c389d70b9a26fa03cc7c1009a19fc32687e50e3201e4a76898880f31f04026867f0c9a1fac3dc80970f82013433f864d0fca1c643728c37153a17844f5405180ba00bc008804b0f82013433f864d001e0f0c2c680790a3e014204bc9b9012326f44db85cd1349015e00789d308b6015a028c7ed0f461f8c84787e50f161ddc38c87e70f8218ac00988291466209404b80510bc202444e98305182d01460268b0d15f222940288b40812f004c414804d15a2222c5458a9900a30144776404b8a4a00bc1f9800f005f00bc02540938202040a028c52d264614b4a46917f199a4c4c2d2836706ca156c249812d021a1d8c8b6922f25fa14142e584a5086d00be017851f012d00be0cf89e700ba00bc0cf8051013602943e0897d01261e442ec40a58a46025a04dc525012f066c049c051033e017404980970dbe088c04d84f1177e308204dc19f0dbe088c21e409781260174292819f14961f04017819f14b64be43f687a30fc6423c4f3851f1802004a049c051033e279c291856c80c71964318806280db0c141af871a80330f3402e40139396025c2e08a41012e006452486590c6201b4390866300da1c6439e87170e46423c04b80191492196404985dd0bca278c182835f0c7a50fca41930921de0e341c5950708fe071c1628101010e040c00985f480db278c4b0899480c701b403140938126280a04bca470096024e0038a47014a001c52389cb003a278c5df89b104522652046c22b28e1021e39c8799021e044c0348322810704040de810280e7106402e403d807a2e7a031c7c70cc6201c06c403b8c5a179437e4013845e18ec01d824f060a0d7c00993b70a56033403185a880270d7c182863b0ad618b49b39111100e20244078233044e1c643ec87270f6e1d042cb883f02364c241c683ad02ce06e4009406d8c5a198c39087c7100e1c9431d856b113a520c41f835f2612483c10f8063823617cc2f88167024501761c7805d143e01b44ee86391736193c3f28719135617844e986e5131d017607e800f143101460cf89ce809b00bc025403b83a619840c1402f805e0074031402f80c6170c031805d00e620e4291804d0c8e1d7429289710b6e014401d85e90c1e021c32687eb0f722814017805793a617840498a6880770134323806300e61d7402b805d007611a441c85230a4a25c4325862b0b6e10ec0288605126a02c41d0839d066619dc04380830c9a1f9438c808d012e163c3148223093e0c5c3ec89d30ade274204bc6230ae623048659594811b189c312895b0b1d00ee031805d00e620e4291804d0c8e1d742928971048e0f0c1ed83e5010e16dc79980510106161c2c685e90c9a1f943f587190eee1ee404b830300760234502403b8076281204bc629044212cc01c403b812226e44d88829161a30fc01d409393a6274461f8af08123178457689d2811b26142f0899c810f25c43258ca1182206dc73c40838c72117a02ec0630022018c026807300ba16dc2e1897100f2088c54e81b5027618dc715405d80ba018a039c64706e219ec5c2804d024e2f0a031c087009a0234039860b00c6102c057819f1c96024c0cf864b012211ec32687e50e321ddca628082810f018c0438093800a04ca043c0930dbe0134046813900e6018c131860b033e213420580af0cba191c3ae843b00a20bfc72380870bd202cc04b868b1331025e3258d0d012e139c59e8a9c812f2d2c69d89cd13ea01f456e4093809a023409c860b109a459411f843b265e149a046c09b00c5020e40c8ba880e716f4031c8e90e560dc442685fb0c8a0ff402840578946111a028c67b19460dd2026c51f033e013402886df04462efc4f340518a3e067c02680c516da18e462b851b139a1ae412b851d17510136062957500c615146b7851f00f24ee41dc89f28093326c4f983472719003e2e0801d001e16dc9908028805f0c1445040298662012c014402b96e6093c54a400f803a16dc2e0804b001e268c71783310051003e024802f10ba147c2e085b7003a00441ed83e307ca04944548051001e24c4a2a89af069e012c1988f7d144a297c015889125560e0c0268269133d003e017885d00920f941ed88a9024a0f8c2e0801d00ae170c008807301060cdc046809304f6003c8d98f7b1b5e24b408e817d28e5020e008801d009200bc02b885d07ca0f6c4548073024a147c2e08083293a) (q (ReplayFast.packedGroup 6 0x8e00f800b0052170400b8037004601d401c80fb136d00e600580210052007c2e08017006e2fbc7498c8c806f004c32e8a7915ca026454940238052005c2e3800b0b82007c0118109060626dc52a89d10e12297200bc0290b8e017400585c1047e007c12e8641002a00c41bc83570042005c2f486050cee00dc1fa80c702120c0c32b9349129a053c6d48187261600f44ce89890ade18fc19395690b2d00de014864100424d2432b8031002e19dc4ff80238052171c02e800b0b82008a00bc0290b82002c74180290c8219e42e3805d0016170411f801f04ba0054018837706f2008401c83f5194e4c64243935b0366134c084803701e2195c9a48303026e0d140b2803f031a2a0c9858017012900fe2e8803f047a37246d28d93057a374423c94a2807f3f6c3068dcc807300a42e3805d0016170411f803f00ba2bd434340298062007c01086dd005100d61e5805c80634bbc3238031001600545ea88368063004c01080150016007c037809f293a4b040eb81ad00ee00cc01a8311217e00e43238bd50cf600c40538629050a22e42e0807f00c21624078802f009e3ef47db8eb90a263e8478c81650866366a01cc05103ae007c01886710071014601080f48073008436a83308043002c0108014804708fc74186868017191c00a800b0072140a005c06f0016149c64d801500de002c293854917aa008c007801f06f2022c07787530b8e014c02e804907d20542025c9e71332093c52a404988124c641dd8048806306b4846812f21fd008e007887e802b019432080bd00ca171c02e8023014619042e0801f246a02bc050832b0176005426f8293030e06140a88c3d07de016c5a48606802b01942e085c70c82007c050805d01460cac05d80a5047e008c258801510c23a0c01f401580ca171c320801f0142017405185c1065602ec0528247099a12c424f8051047e14a4057825d246a008c03e80130cba01bc00a804b03be0fbc02d803d013a398c6b2841f047e18bc7318d65082e00c428784e5167a157a028c0650b8e190400f80a100ba028c2e0832b01760294057825d246a1d74011806f031a0c746bf80508097127c265804b08b2015c04e4051847e0174acd8abb2b3a102426f804b00a2127c04e40238146019432085c1003e171c91a84a901420cac292802326160c7426f80bb8b5e4d6a011d3a9156e49bc011813c816b062c0c2805e8167085418940af8146068c03240a3800e019203ec0650b8e019428f80a30c82007c03e40a7a246058203ed57500fa03a2051c6410946063a01ec03d0d1502765388a7b14ea1a6c53b409586aa22644c3407d8b5e4f72032c01f05ae019400e8331003e044c0014065812200bc318801f021a15bc3238065014e02ec04a40658c8e034c00f810d0ade08a403280b300fa51e414e4065803e043431f86e50e3a1c5c3dc8723221a0d5c44290f080c3003c00f810d0662000c01580dd0452019405740319f4a397c1488fae803f02d42de85fb2aea1d7400f85b70b76529c008809d0e56004c32e805d05ba0d5c0758753108603f408190c50796018200fc05d013a01bc00f803101464e3c00985bb0b6e038c01780e500220fb42489352813b1cac05a82cd013a03ac9d385bb01c20bf42db801110fe03bc2418469188200ba070c5bb0b6e0044081908b005d02d62fd8606813b17ec303809d0e564e9c166810b17250206248805c80c342240704039801e21fc28f93af100602040738039016a0184234408b801e022a029c10700a5007600e808a822b16f4086404d81b21494026401180222962089c011161100ae008802a82230044797404f8022013a056c0110159043e008811881970044065408b8022022a086c01114bd040e00887c881fb00445d340f9802223da07bc0111e6103b60088b5c81cb004447a40e380222422070c01118d50376008899e81b3004451640d580222942069c011137503460088b7a819b00445b940c980222eba062c01115dd03060088b3e817f004461c40b78022347a059c01117c502c60088bd8815f004458a40ab80222832053c0111555026e0088a66812f00445824095802229f2048c01113a9023600889ec80b30044567404d802228ea022c011003a53d2017ca6300230044026802f033e296a017c02f033e295a017d1a70fd61ee4022819f005e279c2e69460808b067c4cc80118b860042020d37b13ad00f62e0806f000e16ec01e89cd0082025c5a58c7d168e3082020c5c10b7600f403789cd14660f340ab86fb014e08fc205951504ba09bc1388f9505ba01d420b8ca703c500f600384e51402170451a85bb00de029c11f840b007a2bf459d80bf161900f62f282e526fa1bec39e808d103a010200bc23f0eba102c320806f246a16ec05092ab04ba4c642048109006200d42d783bb06062f5402480ef002603c432e803d00d202442348a83126a2aec0d68045021637dc00a868b0ba6134c05382b704d601646e783fb002d02462dd806f047e024404d80a7012a139451a89f9218902564e680950bce1612053c50f09ca02aa04dc1291f9a386c13395e7204d02462058091049e27c41e883c9146900f62dd825d047e026c8008f9d01560f341e4803d1506174204dc25d047e026c0538f9508323e6a04dc06f013603840578b37139a13945d540af969a139459d409b80de) (ReplayFast.packedGroup 6 0x202430b857e800b001400589d6800b15e40028017002626fca4188090f6e1a444e84009800628f2003c22f000e4442002c01300022954000899b00020094002800113a2001e1af8001060a258411781a10e2e01b4295847f0e4606f415d8101010e1ccc2fa40058002004c4f440018bd627ac00085eb13a500062f885f30c7619643188305000215ac0038009001a0d7c0028069049e00a40159308801b00042f5800c8037160400f400d801215ac32c802d04921e9c0068581003500b6127801e80470814a76400d8006003c00c8020800f547c000c5eb000e0054000800d0b22012a006c35f060a18c432c90ef0e4a1c9c38c873f29da0e2c14c87c680030c142f585e90002001c1af93150e4e1cfc0bd838a800f00540034001800200540114001860a17cc31d835f005a019c000800d0186541c9db8727046e1cfc3779549071500b6004835f060a18c42f885f30c76196401490ef2612164c015c14f005a14a4015873d0fb2127c26e402b871a00ac1c5402d9f3e501c015c1b9012500a634c8727101e1cfc889838d01060e2a002c56b060a0d7c31d8005064a1f440de87250e521c9c38c87b90e7e25842cd838b00d6024a013c99d0bba018a004c6430011001e0038c86804b001c5044023800e2aba010c0071401007e003898c803b001c503401b800e2ac200bc007138500562e08008802716ec0044007800e0022008ccd90011003e2e380098116003c2918008801f003c004c009002a0244005808d01ee0042007c091011a003c03c865d0023034c02380dc801f01e40488003011a0c14005800f01a603e404d80d50bca059431e852d002216dc06e810d04521b9412780710e3a1c5c3e88067038a46a484783650d8209bc33486cd05ce17c4082400f80f2000c048808d0016003c06080b71466179431e852d002216dc0168059021a0c6c127871d0e2e46a4847826f28f219a2007c0790122023441f84a10cba000c38e87170e3e46a43bd84c31032003c2e180110f3e0452007c0191cf200a40888037002208a413885b7021d0026046800b01220c1406980ab01360d7c67d80dc800b0c1431e85a88007149400f80030012004400280d901a600d400d80908013000c00f801c800700142db8f33001e007c001858d01a6023406e810d049e024411486e50e3a46a41388f9d00623e6a001d30b000a131c00480030b1e033c312861d0aea15c4009829310ee023a009c9c51ce20c52001c0130006005c00787d28007003c2c4802100124a6c8a684c70a4a004c09a801f097255443e9932100161304001815f10b10026002801f0d9e0022010c4a90c921cec98d80b28013131c2c78013001e00243e9801780660c3c87582112b16476a004c5b7021a1494007800b0026197409a802f01da15bc00b80088007043432e833106fa27bc0018d5f205e39cc01580ad08ae0132002c5c30b7a007c005810d0a4a001407e8011020600840278659008a32e40124021820600442b5852501fa002c32f80b0801300bc0668097016203440658008803f171c2e0801f246a02242dd800b0c86017c0af80070046181c93882dd0026149498580b5004219741e18521007600f401c802714b6279c2958a06807b002c020803f007a279c525807b140d00f6117803c807f27344e1807b137d00ee00583c30a5200ec0138041007a08bc4e19407137d00f64c4803f131900ee52d89e7280e281a01cc9cd138e270c4df89d701020d7c7e34027a18a2cc42f18a2a80470224321801f0b76017c0af800b00264c2c29080c7009210b200fc643017a148400f828d0016050425481650b8e04d42e08643000e16ec292923510fe015400984c704be06040c5818d2a76197418a84dd09be27dc9598405076e16bc2948279068a0c0c011921f01ae09f430382dd004e00e44e68d2317ad00e632e803b00a2014c01c803101fe00f47c38f3720b20484800405380a600dc74490c91229014e8348fff1e9e41bc73f8f850b723cd2028c08106d600d473f8f8520ae41a47ff80f3085e048201dc03b17022f3ca038b6c80772f5c51385df089e02041b58c2d1ffe0c7c82b4027804e289c4e383190e3a46a44c8822f04e5007e00f85210075007e00f8007001604d42e080130a4a197425d86070bd207e43fa8025211e2a5c54294831501007e29085c11d06007c01dc00b0952190c003915528ca48d400981810046137200fc01f031a48d200fc5c1047e01442e0823f0952171c321801f18ee1a2c0c0803100e6137c6e285250171007e0a084a90b8e190ca7893d12246037c43b801f080e46047dd803b173901462e38dcb1fb600dc2638fca809f02fc0c180c48093122c011402d8192030411480588037006c046401d803a00b2022c62d033900fe4c389910bc6018a01ec48f00b900ee209805c8073106c02e4037883a0172018c41f00b900a6272805c804713f42a740138a3a004a010c58d154d007e3248202802f18c40564015808a03b2005c0230052005400b80210016007c2e480db0c8e15240424029802e147c0058021003e170c2e380fd047e04340088103066215ac6ad89d88047005400b801f0c82171c2a4804924c1005e00b80290b8200c41ab80210016007c01b802318562d4c64280a91791008e00f800b004200a42e08017006e00c41ab80130cba008c580803b1705))) (q (ReplayFast.packedGroup 2 0x600094ba8007000c00789930006003c0108009001a2782004c00f00160022007c0050022003c46c822f008500464c4800f801e001400c80110002005c00f87a9004e006a00fc001002e201ca41801e802f055c3da8690802300642b5800b134208bc0114005930e0014008400d8002093c1af94830cd6) (q (ReplayFast.packedGroup 1 0xc009800b000200140048a61000e27a2004c0011335000e0008013004900060008003002a0072000c015000a000c2c8804b13ce0c14000800b14b5) (ReplayFast.packedGroup 0 0x150002000c0098a548007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35628 : (runProg 6 (evenMask 217) (s35628,get4 s35628 0) p35628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h110 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s35628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R Z7608 u108 108),(R u1 Z3 1)⟩,⟨Z809,(R (R Z4981 u14 14) u78 78),Z809,Z809⟩,⟨(R u107 Z1796 107),(R Z5453 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2868,(R Z6841 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z164,(R (R Z4130 u84 84) u91 91),(R (R Z7843 u104 104) u108 108),Z164⟩,⟨Z1054,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z5636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3263 u125 125),(R Z7012 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5203 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z5767,Z2313,Z2313⟩,⟨Z3517,(R (R Z7163 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z575,(R Z4899 u117 117),Z575,Z575⟩,⟨Z1603,(R Z5346 u90 90),Z1603,Z1603⟩,⟨(R Z2584 u52 52),(R Z6738 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3726,Z7458,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3997,(R Z7701 u108 108),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5001 u14 14) u78 78),Z859,Z859⟩,⟨(R Z1844 u52 52),(R Z5488 u91 91),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2957 121),(R Z6865 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z5097 u84 84) u91 91),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5668 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7068,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,Z5248,Z1359,Z1359⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5817,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5369 u90 90) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2642 116),(R Z6759 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,(R Z7502 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4061 u14 14) u78 78) u91 91),(R Z7748 u28 28),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5030 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),Z5519,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3045 121),Z6894,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4330 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5142 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),(R Z5704 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3412,Z7089,Z3412,Z3412⟩⟩,⟨⟨Z481,(R Z4754 u84 84),Z481,Z481⟩,⟨(R Z1470 u30 30),Z5276,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,Z5845,Z2437,Z2437⟩,⟨Z3619,Z7294,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5398 u90 90),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6796 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3805,(R (R Z7527 u28 28) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4092 u14 14) u78 78),(R Z7788 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5050 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u110 Z1955 110),Z5588,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u62 Z3181 62),Z6953,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R (R Z5174 u84 84) u117 117),Z1184,Z1184⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5734 u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3449,(R Z7128 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u107 Z532 107),Z4828,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1562,Z5312,Z1562,Z1562⟩,⟨(R Z2479 u64 64),(R (R Z6555 u28 28) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3665,(R Z7413 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z777,(R (R (R Z4956 u14 14) u78 78) u91 91),Z777,Z777⟩,⟨Z1753,(R Z5425 u91 91),Z1753,Z1753⟩,⟨(R u62 Z2781 62),Z6818,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7577,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4986 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R (R Z5460 u91 91) u117 117),Z1814,Z1814⟩,⟨(R u57 Z2938 57),(R Z6845 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4146 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z5077 u84 84) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),Z5641,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R (R Z7027 u104 104) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),Z4668,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R Z5210 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u46 46),Z5772,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3525,Z7179,Z3525,Z3525⟩⟩,⟨⟨Z583,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),Z583,Z583⟩,⟨Z1614,(R Z5352 u90 90),Z1614,Z1614⟩,⟨(R u116 Z2590 116),Z6742,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3733,Z7465,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4026,(R Z7713 u104 104),(R u65 Z26 65)⟩,⟨Z875,(R (R Z5007 u14 14) u78 78),Z875,Z875⟩,⟨(R u116 Z1860 116),(R Z5493 u91 91),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6878 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4266 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5111 u84 84) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,Z7073,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4739 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5256,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨Z3577,(R Z7243 u104 104),Z3577,Z3577⟩⟩,⟨⟨Z644,(R (R Z4924 u14 14) u78 78),Z644,Z644⟩,⟨(R u1 Z1668 1),(R Z5376 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2646 116),(R Z6774 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,(R Z7508 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4066 u14 14) u78 78),(R (R Z7755 u28 28) u108 108),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5035 u14 14) u78 78),Z917,Z917⟩,⟨Z1924,(R Z5538 u117 117),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6898,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4347 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5151 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5711,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3422,Z7096,Z3422,Z3422⟩⟩,⟨⟨(R Z490 u90 90),Z4772,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,Z5291,Z1487,Z1487⟩,⟨Z2441,Z5855,Z2441,Z2441⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5403 u90 90),Z1723,Z1723⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6800,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3820,Z7539,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4103 u14 14) u78 78),(R Z7803 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5057 u84 84) u90 90),Z973,Z973⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5604 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3232 u64 64),Z6965,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R Z5185 u84 84),Z1203,Z1203⟩,⟨Z2255,(R Z5739 u117 117),Z2255,Z2255⟩,⟨Z3472,(R (R Z7133 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z548,(R Z4845 u117 117),Z548,Z548⟩,⟨Z1574,(R (R Z5319 u90 90) u91 91),Z1574,Z1574⟩,⟨Z2507,Z6720,Z2507,Z2507⟩,⟨Z3677,Z7436,Z3677,Z3677⟩⟩,⟨⟨Z783,(R (R (R Z4961 u14 14) u78 78) u91 91),Z783,Z783⟩,⟨Z1759,(R Z5435 u91 91),Z1759,Z1759⟩,⟨Z2825,Z6823,Z2825,Z2825⟩,⟨Z3861,(R Z7584 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3903 u84 84),(R Z7663 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4991 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5466 u91 91),Z1822,Z1822⟩,⟨(R u57 Z2942 57),(R Z6851 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4158 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1079,(R (R Z5082 u84 84) u90 90),Z1079,Z1079⟩,⟨Z2041,Z5652,Z2041,Z2041⟩,⟨Z3328,Z7040,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z368 71),Z4688,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5216 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2330 110),Z5777,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩,⟨⟨Z593,(R (R (R Z4910 u14 14) u78 78) u84 84),Z593,Z593⟩,⟨Z1637,(R Z5358 u90 90),Z1637,Z1637⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,⟨Z3739,Z7489,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4046,(R Z7735 u28 28),(R u65 Z30 65)⟩,⟨Z882,(R (R Z5013 u14 14) u78 78),Z882,Z882⟩,⟨Z1879,(R Z5498 u91 91),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6886,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z286,(R Z4283 u90 90),Z286,Z286⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5123 u84 84) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3378,Z7079,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4744 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5264 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2423 u43 43),Z5831,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3593,Z7262,Z3593,Z3593⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4929 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5381 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6783 u28 28),Z2658,Z2658⟩,⟨Z3783,Z7516,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4071 u14 14) u78 78),(R (R Z7763 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z932,(R (R Z5040 u14 14) u78 78),Z932,Z932⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨(R (R Z3094 u28 28) u64 64),Z6906,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4380,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5156 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),Z5716,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,Z7100,Z3428,Z3428⟩⟩,⟨⟨Z499,Z4782,Z499,Z499⟩,⟨(R (R Z1497 u94 94) u125 125),Z5296,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,Z5862,Z2454,Z2454⟩,⟨Z3644,(R Z7379 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R Z5408 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2735,Z6805,Z2735,Z2735⟩,⟨Z3824,Z7545,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4114 u14 14) u78 78),(R Z7812 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5063 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3254,(R Z6988 u108 108),Z3254,Z3254⟩⟩,⟨⟨Z334,Z4545,Z334,Z334⟩,⟨(R Z1207 u56 56),(R (R Z5193 u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2259,Z5745,Z2259,Z2259⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨Z555,Z4861,Z555,Z555⟩,⟨Z1583,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1583,Z1583⟩,⟨(R u121 Z2535 121),(R Z6726 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3692,(R Z7444 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z801,(R (R Z4966 u14 14) u78 78),Z801,Z801⟩,⟨Z1763,(R Z5441 u91 91),Z1763,Z1763⟩,⟨Z2842,Z6830,Z2842,Z2842⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3976 u14 14) u78 78),(R (R Z7692 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z4996 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z5471 u91 91),Z1829,Z1829⟩,⟨(R u57 Z2947 57),(R Z6858 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R (R Z5092 u84 84) u91 91),Z1089,Z1089⟩,⟨(R Z2054 u56 56),Z5661,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3339,Z7044,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5229,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z5782,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,(R Z7205 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5363 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6753,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,Z7495,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4056 u14 14) u78 78),(R Z7741 u28 28),(R u65 Z34 65)⟩,⟨Z897,(R (R (R Z5017 u14 14) u78 78) u117 117),Z897,Z897⟩,⟨Z1895,(R Z5508 u91 91),Z1895,Z1895⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4294 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5131 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨Z3385,(R Z7085 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z456,(R (R Z4749 u14 14) u78 78),Z456,Z456⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨(R u107 Z2432 107),Z5838,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R Z7273 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2695 116),(R Z6789 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3789,(R Z7523 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4079 u14 14) u78 78),(R Z7772 u108 108),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5045 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1945 u46 46),Z5575,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6926,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4469,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5728 u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3443,Z7104,Z3443,Z3443⟩⟩,⟨⟨(R Z518 u43 43),(R Z4793 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨Z2472,(R Z6309 u28 28),Z2472,Z2472⟩,⟨Z3651,Z7403,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z5417 u90 90),Z1740,Z1740⟩,⟨Z2744,Z6811,Z2744,Z2744⟩,⟨Z3835,Z7554,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4119 u14 14) u78 78),Z7820,Z157⟩,⟨Z1044,(R Z5068 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5616,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6995 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4570,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5198 u90 90),Z1222,Z1222⟩,⟨(R Z2264 u43 43),Z5762,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3506,Z7149,Z3506,Z3506⟩⟩,⟨⟨Z564,Z4867,Z564,Z564⟩,⟨Z1595,(R (R Z5336 u90 90) u117 117),Z1595,Z1595⟩,⟨Z2560,Z6734,Z2560,Z2560⟩,⟨Z3712,(R (R Z7448 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4974 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1788,(R Z5447 u91 91),Z1788,Z1788⟩,⟨(R Z2850 u56 56),(R Z6834 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3875,(R Z7596 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R Z7613 u104 104),(R u1 Z4 1)⟩,⟨(R Z810 u78 78),(R (R Z4983 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u107 Z1799 107),(R Z5454 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2877 u117 117),(R Z6842 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z166,(R (R Z4131 u84 84) u91 91),(R (R Z7845 u104 104) u108 108),Z166⟩,⟨Z1070,(R (R Z5074 u84 84) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z5637,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7017 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),Z4650,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5204 u90 90) u117 117),Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z5768,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3519,(R Z7164 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z577,Z4903,Z577,Z577⟩,⟨(R Z1604 u91 91),(R Z5347 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2585,Z6739,Z2585,Z2585⟩,⟨Z3727,Z7461,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4002,Z7705,(R u65 Z22 65)⟩,⟨Z864,(R (R Z5002 u14 14) u78 78),Z864,Z864⟩,⟨(R u116 Z1847 116),(R Z5489 u91 91),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2961 121),(R Z6869 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z5670,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5251,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5819 u117 117),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3572,Z7232,Z3572,Z3572⟩⟩,⟨⟨Z625,(R (R (R Z4921 u14 14) u78 78) u90 90),Z625,Z625⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R u116 Z2643 116),(R Z6760 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,Z7503,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4062 u14 14) u78 78) u91 91),(R (R Z7749 u28 28) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5031 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5530,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6895,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4339 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5707,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3413,(R Z7090 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4762 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5286,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2438 107),(R Z5848 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3620,Z7307,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5399 u90 90) u117 117),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6797,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3806,(R Z7528 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4094 u14 14) u78 78),(R Z7791 u108 108),Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6955 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4487,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R Z5176 u84 84),Z1187,Z1187⟩,⟨(R u107 Z2241 107),Z5736,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3469,(R Z7129 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z540 u91 91),Z4836,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1566,(R (R Z5315 u90 90) u91 91),Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),Z6713,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3670,Z7416,Z3670,Z3670⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4958 u14 14) u78 78) u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1755,(R Z5429 u91 91),Z1755,Z1755⟩,⟨(R u62 Z2789 62),(R Z6819 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R Z7639 u108 108),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5462 u91 91),Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z6847 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z189,(R Z4149 u84 84),Z189,Z189⟩,⟨(R Z1075 u117 117),(R (R Z5078 u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),Z5642,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,Z7037,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),Z4670,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5211 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u110 Z2323 110),Z5773,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3530,Z7185,Z3530,Z3530⟩⟩,⟨⟨Z584,(R (R (R Z4907 u14 14) u78 78) u84 84),Z584,Z584⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5353 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z6743 u104 104),Z2596,Z2596⟩,⟨Z3735,(R Z7469 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R Z7714 u108 108),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z5008 u14 14) u78 78) u117 117),Z877,Z877⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5494 u91 91),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6880 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,(R Z4274 u90 90),Z270,Z270⟩,⟨(R Z1125 u118 118),(R Z5113 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4740 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5258,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2403,Z5827,Z2403,Z2403⟩,⟨Z3579,(R Z7244 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4925 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5377 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z6779,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,Z7511,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4067 u14 14) u78 78),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u1 Z43 1)⟩,⟨Z922,(R (R Z5036 u14 14) u78 78),Z922,Z922⟩,⟨Z1925,Z5540,Z1925,Z1925⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z312 7),(R Z4348 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R Z5152 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),Z5712,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4774,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1490,Z5292,Z1490,Z1490⟩,⟨(R u107 Z2444 107),Z5856,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3637,(R (R Z7358 u28 28) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R (R Z5404 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2722,(R Z6801 u104 104),Z2722,Z2722⟩,⟨Z3821,(R Z7541 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4104 u14 14) u78 78),(R (R Z7808 u104 104) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5058 u84 84) u91 91),Z976,Z976⟩,⟨Z1977,Z5606,Z1977,Z1977⟩,⟨(R Z3233 u64 64),(R Z6972 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1204 u56 56),(R (R Z5188 u84 84) u117 117),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2256,Z5741,Z2256,Z2256⟩,⟨Z3475,(R Z7134 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z550,Z4847,Z550,Z550⟩,⟨Z1577,(R (R Z5320 u90 90) u91 91),Z1577,Z1577⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7437,Z3689,Z3689⟩⟩,⟨⟨Z790,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z790,Z790⟩,⟨Z1760,(R Z5436 u91 91),Z1760,Z1760⟩,⟨Z2836,(R Z6825 u108 108),Z2836,Z2836⟩,⟨Z3862,(R Z7588 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3915 u91 91),(R Z7669 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4992 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z5467 u91 91),Z1823,Z1823⟩,⟨(R u57 Z2944 57),(R Z6852 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z194,(R Z4162 u84 84),Z194,Z194⟩,⟨Z1080,(R (R Z5083 u84 84) u90 90),Z1080,Z1080⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨Z3331,Z7041,Z3331,Z3331⟩⟩,⟨⟨(R Z386 u104 104),Z4692,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5218 u91 91) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2334,Z5778,Z2334,Z2334⟩,⟨Z3547,(R Z7198 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1638,(R (R Z5359 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2626,Z6750,Z2626,Z2626⟩,⟨Z3750,(R Z7491 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R Z7736 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z884,(R (R Z5014 u14 14) u78 78),Z884,Z884⟩,⟨Z1885,(R Z5502 u91 91),Z1885,Z1885⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨Z289,(R Z4286 u90 90),Z289,Z289⟩,⟨Z1129,(R Z5125 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5691,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3380,Z7082,Z3380,Z3380⟩⟩,⟨⟨Z436,(R (R Z4745 u14 14) u78 78),Z436,Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5266,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2426 u43 43),(R Z5833 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3594,Z7266,Z3594,Z3594⟩⟩,⟨⟨Z651,(R (R Z4930 u14 14) u78 78),Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z5390 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6785,Z2659,Z2659⟩,⟨Z3784,(R Z7517 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4072 u14 14) u78 78),(R (R Z7765 u28 28) u108 108),(R u65 Z64 65)⟩,⟨Z935,(R (R Z5041 u14 14) u78 78),Z935,Z935⟩,⟨Z1936,Z5565,Z1936,Z1936⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6909,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4421,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5166 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),Z5725,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,Z7101,Z3430,Z3430⟩⟩,⟨⟨Z514,(R Z4787 u90 90),Z514,Z514⟩,⟨(R (R Z1498 u94 94) u125 125),Z5298,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2459,(R Z5871 u117 117),Z2459,Z2459⟩,⟨Z3645,Z7398,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5410 u90 90),Z1734,Z1734⟩,⟨Z2740,(R Z6808 u28 28),Z2740,Z2740⟩,⟨Z3825,(R Z7547 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4115 u14 14) u78 78),Z7816,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5065 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5612,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3255,(R Z6992 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z335 7),Z4546,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5194 u90 90),Z1210,Z1210⟩,⟨Z2260,(R Z5748 u117 117),Z2260,Z2260⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨Z557,Z4862,Z557,Z557⟩,⟨Z1588,(R (R Z5325 u90 90) u91 91),Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z6727 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R Z7445 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z802,(R (R Z4971 u14 14) u78 78),Z802,Z802⟩,⟨Z1764,(R Z5443 u91 91),Z1764,Z1764⟩,⟨Z2843,Z6831,Z2843,Z2843⟩,⟨Z3868,(R (R Z7592 u28 28) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u84 84),(R (R Z7693 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4997 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5472 u91 91),Z1831,Z1831⟩,⟨(R u57 Z2948 57),(R Z6859 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R (R Z5094 u84 84) u91 91),Z1095,Z1095⟩,⟨(R Z2055 u56 56),Z5665,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3341,(R Z7049 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),Z4732,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5231 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5784 u117 117),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3566,Z7209,Z3566,Z3566⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4916 u14 14) u78 78) u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5365 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R Z6754 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3757,(R Z7496 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7742 u28 28),Z35⟩,⟨Z909,(R (R Z5019 u14 14) u78 78),Z909,Z909⟩,⟨Z1897,Z5509,Z1897,Z1897⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,(R Z4306 u90 90),Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5132 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z5700,Z2140,Z2140⟩,⟨Z3386,Z7086,Z3386,Z3386⟩⟩,⟨⟨Z460,(R (R Z4750 u14 14) u78 78),Z460,Z460⟩,⟨Z1458,Z5272,Z1458,Z1458⟩,⟨(R u107 Z2433 107),(R Z5839 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3614,(R Z7274 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4935 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5395 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6793,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3792,(R Z7524 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4082 u14 14) u78 78),(R Z7777 u104 104),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5046 u14 14) u78 78),Z943,Z943⟩,⟨(R Z1946 u46 46),(R Z5582 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6935,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5171 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5730,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3445,Z7107,Z3445,Z3445⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4795 u90 90) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1557,(R Z5303 u117 117),Z1557,Z1557⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6363 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3656,Z7404,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5419 u91 91),Z1744,Z1744⟩,⟨Z2745,Z6812,Z2745,Z2745⟩,⟨Z3837,(R (R Z7557 u104 104) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4120 u14 14) u78 78),(R (R Z7823 u104 104) u108 108),Z161⟩,⟨Z1046,(R (R Z5069 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5627,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6996 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4582,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R Z5200 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2267 u43 43),Z5763,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3509,(R Z7153 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z567 u28 28),Z4881,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R Z1600 u91 91),(R Z5338 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2579,Z6735,Z2579,Z2579⟩,⟨Z3713,(R (R Z7449 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4975 u14 14) u78 78) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1790 u43 43),(R Z5449 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 Z2856 120),(R Z6835 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3876,(R Z7601 u108 108),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7614 u108 108),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4984 u14 14) u78 78),Z811,Z811⟩,⟨(R u107 Z1802 107),(R Z5457 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z178,(R (R Z4132 u84 84) u91 91),Z178,Z178⟩,⟨(R Z1072 u117 117),(R (R Z5075 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z5638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7018 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),Z5769,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3522,(R Z7167 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z578,(R (R (R Z4904 u14 14) u78 78) u84 84),Z578,Z578⟩,⟨(R Z1605 u91 91),(R (R Z5348 u90 90) u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2586 u52 52),Z6740,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3729,(R Z7463 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4010,(R Z7707 u104 104),(R u65 Z23 65)⟩,⟨Z866,(R (R Z5005 u14 14) u78 78),Z866,Z866⟩,⟨Z1848,(R (R Z5490 u91 91) u117 117),Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4213,Z247,Z247⟩,⟨Z1108,(R (R Z5100 u84 84) u91 91),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z5671,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4737 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5252,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5822,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3574,Z7240,Z3574,Z3574⟩⟩,⟨⟨Z637,(R (R (R Z4922 u14 14) u78 78) u91 91),Z637,Z637⟩,⟨(R u1 Z1663 1),(R Z5374 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),Z6765,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z7505,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4063 u14 14) u78 78) u91 91),(R (R Z7750 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),Z5531,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3055 121),(R Z6896 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4342 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z5709,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3415,(R Z7091 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z488 u78 78),(R Z4766 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1484,Z5287,Z1484,Z1484⟩,⟨(R u107 Z2439 107),(R Z5849 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3632,Z7309,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,(R Z5401 u90 90),Z1713,Z1713⟩,⟨(R u116 Z2706 116),Z6798,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3808,(R Z7530 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4099 u14 14) u78 78),(R Z7798 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R (R Z5053 u14 14) u78 78) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u110 Z1959 110),Z5596,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3211,Z6956,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R Z5178 u84 84),Z1193,Z1193⟩,⟨Z2253,Z5737,Z2253,Z2253⟩,⟨Z3470,(R Z7130 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z546,Z4839,Z546,Z546⟩,⟨Z1571,(R (R Z5316 u90 90) u91 91),Z1571,Z1571⟩,⟨(R u110 Z2484 110),Z6717,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3672,(R Z7418 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4959 u14 14) u78 78) u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1757,(R Z5431 u91 91),Z1757,Z1757⟩,⟨(R u62 Z2790 62),Z6821,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7581,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,Z7660,(R u1 Z10 1)⟩,⟨(R u1 Z828 1),(R (R Z4989 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5463 u91 91),Z1819,Z1819⟩,⟨(R u57 Z2940 57),Z6848,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4150 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R (R Z5080 u84 84) u90 90),Z1076,Z1076⟩,⟨(R Z2024 u104 104),(R Z5643 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3325,Z7038,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z365 71),Z4674,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z5212 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2325 110),Z5774,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3534,Z7189,Z3534,Z3534⟩⟩,⟨⟨Z586,(R (R (R Z4908 u14 14) u78 78) u84 84),Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z6744 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,(R Z7470 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4034 u117 117),(R (R Z7723 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z878,(R (R Z5010 u14 14) u78 78),Z878,Z878⟩,⟨Z1871,(R (R Z5495 u91 91) u117 117),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6884,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4275 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5117 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5687,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7077 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4741 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1439,Z5261,Z1439,Z1439⟩,⟨Z2404,(R Z5828 u117 117),Z2404,Z2404⟩,⟨Z3589,(R (R Z7253 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4926 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1674 1),(R (R Z5378 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2649 116),Z6780,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,(R Z7512 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4068 u14 14) u78 78),(R (R Z7760 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z924,(R (R Z5037 u14 14) u78 78),Z924,Z924⟩,⟨Z1928,Z5550,Z1928,Z1928⟩,⟨(R (R Z3092 u52 52) u64 64),Z6903,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4350 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),(R Z5713 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,Z7098,Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4777,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5293,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2446 107),(R Z5858 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3641,Z7367,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨Z2726,(R Z6802 u108 108),Z2726,Z2726⟩,⟨Z3822,(R Z7542 u108 108),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7809 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5059 u84 84),Z982,Z982⟩,⟨(R u7 Z1981 7),Z5607,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3234 u64 64),Z6976,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4510,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R (R Z5189 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2257,Z5742,Z2257,Z2257⟩,⟨Z3489,(R Z7136 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z551,Z4848,Z551,Z551⟩,⟨Z1579,(R (R Z5321 u90 90) u91 91),Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7439 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z791,(R (R (R Z4964 u14 14) u78 78) u91 91),Z791,Z791⟩,⟨Z1761,(R Z5437 u91 91),Z1761,Z1761⟩,⟨Z2839,Z6828,Z2839,Z2839⟩,⟨Z3863,(R Z7589 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R Z7673 u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4994 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5468 u91 91),Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z6856,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5086 u84 84) u90 90),Z1082,Z1082⟩,⟨Z2052,Z5655,Z2052,Z2052⟩,⟨Z3333,Z7042,Z3333,Z3333⟩⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨Z1296,(R Z5220 u91 91),Z1296,Z1296⟩,⟨Z2336,(R Z5779 u117 117),Z2336,Z2336⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1640,(R Z5361 u90 90),Z1640,Z1640⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3753,Z7493,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R Z7737 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5015 u14 14) u78 78),Z885,Z885⟩,⟨Z1893,(R (R Z5504 u91 91) u117 117),Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z292,(R Z4288 u90 90),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5127 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7083,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z4746 u14 14) u78 78),Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),Z5267,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2427 u43 43),(R Z5834 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3609,(R Z7267 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R Z4931 u14 14) u78 78),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5391 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3786,(R Z7518 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4074 u14 14) u78 78),Z7769,(R u65 Z65 65)⟩,⟨Z938,(R (R Z5042 u14 14) u78 78),Z938,Z938⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R u116 Z3106 116),Z6911,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4430,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5167 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),Z5726,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3437,(R Z7102 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z515 u43 43),(R Z4789 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),(R Z5299 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,Z6029,Z2461,Z2461⟩,⟨Z3647,Z7400,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R (R Z5413 u90 90) u117 117),Z1735,Z1735⟩,⟨Z2741,Z6809,Z2741,Z2741⟩,⟨Z3830,(R Z7548 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u14 14) u78 78),(R Z7818 u104 104),Z141⟩,⟨Z1023,(R Z5066 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5613 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3256,(R Z6993 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z336 7),Z4548,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5196 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2261,(R Z5749 u117 117),Z2261,Z2261⟩,⟨Z3503,(R Z7147 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z559,(R Z4864 u117 117),Z559,Z559⟩,⟨Z1589,(R Z5328 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2542 121),Z6731,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7446 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z803,(R (R Z4972 u14 14) u78 78),Z803,Z803⟩,⟨Z1765,(R Z5444 u91 91),Z1765,Z1765⟩,⟨(R Z2848 u56 56),Z6832,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,(R (R Z7593 u28 28) u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u90 90),(R Z7694 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5481 u91 91),Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4174 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5095 u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2056 u56 56),Z5666,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5233,Z1352,Z1352⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5785 u117 117),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3568,(R Z7217 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z599,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5366 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z6755,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3758,(R Z7497 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z7743 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5020 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,Z5511,Z1898,Z1898⟩,⟨(R u57 Z3031 57),Z6892,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4311 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5136 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨Z3388,Z7087,Z3388,Z3388⟩⟩,⟨⟨(R Z462 u14 14),(R Z4751 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1461,(R Z5273 u117 117),Z1461,Z1461⟩,⟨(R u107 Z2434 107),Z5841,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3615,(R Z7278 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5396 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6794,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3801,(R Z7525 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4083 u14 14) u78 78),(R Z7778 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1949 u46 46),(R Z5583 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6939,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4482,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R (R u107 Z2238 107) u108 108),Z5732,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3446,Z7112,Z3446,Z3446⟩⟩,⟨⟨(R u107 Z523 107),(R Z4803 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1558,(R Z5308 u117 117),Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6411 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3661,Z7408,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5421 u91 91),Z1746,Z1746⟩,⟨(R u62 Z2777 62),(R Z6813 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3839,(R Z7558 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4126 u84 84) u90 90),(R Z7827 u108 108),Z162⟩,⟨Z1049,(R Z5071 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5632,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7009,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z5201 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,(R Z5764 u117 117),Z2295,Z2295⟩,⟨Z3512,(R Z7154 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z573,Z4883,Z573,Z573⟩,⟨(R Z1601 u91 91),(R Z5342 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2581 u52 52),Z6736,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3715,(R Z7456 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4978 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1791 u43 43),(R (R Z5450 u91 91) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2859 120),(R Z6839 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3877,Z7605,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R (R Z7623 u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4985 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),(R Z5458 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z6844 u28 28) u108 108),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z185,(R Z4142 u84 84),Z185,Z185⟩,⟨(R Z1073 u117 117),(R (R Z5076 u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5639 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z7022 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),Z4666,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5207 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2319 u46 46),(R Z5770 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3524,Z7175,Z3524,Z3524⟩⟩,⟨⟨Z580,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z580,Z580⟩,⟨Z1606,(R Z5350 u90 90),Z1606,Z1606⟩,⟨(R u116 Z2589 116),Z6741,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3732,(R Z7464 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4022,(R Z7708 u108 108),(R u65 Z25 65)⟩,⟨Z873,(R (R Z5006 u14 14) u78 78),Z873,Z873⟩,⟨(R u116 Z1854 116),(R Z5492 u91 91),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2963 121),(R Z6875 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4254 u90 90) u91 91),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R Z5109 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2102 57),(R Z5683 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,(R Z7072 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4738 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5254 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z5824 u117 117),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨Z641,(R (R Z4923 u14 14) u78 78),Z641,Z641⟩,⟨(R u1 Z1666 1),(R Z5375 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),Z6772,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3775,Z7506,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4064 u14 14) u78 78) u91 91),(R (R Z7754 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5034 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5536,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6897 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4346 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5149 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z2180 110),Z5710,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3417,Z7092,Z3417,Z3417⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4768 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1485,(R Z5288 u117 117),Z1485,Z1485⟩,⟨(R u107 Z2440 107),Z5852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3633,(R Z7322 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R Z5402 u90 90),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6799,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3818,(R Z7534 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4100 u14 14) u78 78),(R Z7799 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z5056 u14 14) u78 78),Z971,Z971⟩,⟨(R u110 Z1968 110),Z5597,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3231,(R Z6961 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),Z4494,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1194,(R Z5181 u84 84),Z1194,Z1194⟩,⟨Z2254,Z5738,Z2254,Z2254⟩,⟨Z3471,(R (R Z7132 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z547,Z4842,Z547,Z547⟩,⟨Z1572,(R (R Z5317 u90 90) u91 91),Z1572,Z1572⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6719,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3675,(R Z7434 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4960 u14 14) u78 78) u91 91),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1758,(R Z5433 u91 91),Z1758,Z1758⟩,⟨(R u62 Z2792 62),Z6822,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z7582,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7661,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4990 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5465 u91 91),Z1820,Z1820⟩,⟨(R u57 Z2941 57),Z6849,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4151 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1077,(R (R Z5081 u84 84) u90 90),Z1077,Z1077⟩,⟨Z2035,(R Z5648 u117 117),Z2035,Z2035⟩,⟨Z3326,Z7039,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),Z4676,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5214 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2326 110),(R Z5775 u117 117),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3545,(R Z7192 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z589,(R (R (R Z4909 u14 14) u78 78) u84 84),Z589,Z589⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6745,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3738,(R (R Z7479 u104 104) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R Z7733 u28 28),(R u65 Z29 65)⟩,⟨Z879,(R (R Z5011 u14 14) u78 78),Z879,Z879⟩,⟨Z1873,(R Z5497 u91 91),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6885,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z285,(R Z4282 u90 90),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5121 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5688,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3376,(R Z7078 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4743 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5262,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2417,Z5830,Z2417,Z2417⟩,⟨Z3591,(R Z7261 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4927 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6782,Z2655,Z2655⟩,⟨Z3782,Z7515,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4070 u14 14) u78 78),(R (R Z7762 u28 28) u104 104),(R u65 Z62 65)⟩,⟨Z926,(R (R (R Z5038 u14 14) u78 78) u117 117),Z926,Z926⟩,⟨Z1930,(R Z5562 u117 117),Z1930,Z1930⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6905,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4352 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),Z5715,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3427,Z7099,Z3427,Z3427⟩⟩,⟨⟨Z493,Z4778,Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5294 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2451,(R Z5859 u117 117),Z2451,Z2451⟩,⟨Z3642,(R Z7372 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1728,(R Z5407 u90 90),Z1728,Z1728⟩,⟨Z2731,Z6803,Z2731,Z2731⟩,⟨Z3823,Z7543,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7811 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5062 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3237,(R Z6978 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u71 Z333 71),Z4512,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R Z5192 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2258,(R Z5743 u117 117),Z2258,Z2258⟩,⟨Z3491,(R Z7141 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z553,Z4857,Z553,Z553⟩,⟨Z1582,(R (R Z5322 u90 90) u91 91),Z1582,Z1582⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7440 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z794,(R (R (R Z4965 u14 14) u78 78) u91 91),Z794,Z794⟩,⟨Z1762,(R Z5438 u91 91),Z1762,Z1762⟩,⟨Z2840,(R Z6829 u28 28),Z2840,Z2840⟩,⟨Z3864,(R Z7590 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u14 14) u78 78),(R Z7691 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4995 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R (R Z5469 u91 91) u117 117),Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z6857,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5087 u84 84) u90 90),Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z5658,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5224,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,Z5781,Z2339,Z2339⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4914 u14 14) u78 78) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1649,(R Z5362 u90 90),Z1649,Z1649⟩,⟨(R Z2634 u52 52),Z6752,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,Z7494,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7740 u28 28),(R u65 Z33 65)⟩,⟨Z887,(R (R Z5016 u14 14) u78 78),Z887,Z887⟩,⟨Z1894,(R (R Z5505 u91 91) u117 117),Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4292 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5128 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5694 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7084,Z3384,Z3384⟩⟩,⟨⟨Z450,(R (R (R Z4747 u14 14) u78 78) u117 117),Z450,Z450⟩,⟨(R (R Z1446 u84 84) u90 90),Z5270,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z5837,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3610,(R Z7268 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4932 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6788 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3787,(R Z7522 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4076 u14 14) u78 78),(R Z7771 u104 104),(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z5043 u14 14) u78 78) u117 117),Z940,Z940⟩,⟨Z1943,(R Z5573 u117 117),Z1943,Z1943⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6912 u104 104),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2235 107),Z5727,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3441,(R Z7103 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z517 u43 43),(R Z4792 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨Z2463,Z6139,Z2463,Z2463⟩,⟨Z3649,(R Z7401 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R (R Z5414 u90 90) u117 117),Z1739,Z1739⟩,⟨Z2743,Z6810,Z2743,Z2743⟩,⟨Z3833,Z7549,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4118 u14 14) u78 78),(R Z7819 u108 108),Z153⟩,⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5615,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3257,(R Z6994 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5197 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2262,Z5752,Z2262,Z2262⟩,⟨Z3505,(R Z7148 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z561,Z4866,Z561,Z561⟩,⟨Z1594,(R Z5334 u90 90),Z1594,Z1594⟩,⟨(R Z2556 u117 117),Z6733,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7447 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z804,(R (R Z4973 u14 14) u78 78),Z804,Z804⟩,⟨(R Z1787 u43 43),(R Z5446 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2849 u56 56),Z6833,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3874,(R Z7594 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3990 u91 91),(R Z7696 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5000 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5486 u91 91),Z1836,Z1836⟩,⟨(R u121 Z2956 121),(R Z6864 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4175 u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5096 u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4734 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,Z5237,Z1358,Z1358⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5788,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3569,(R Z7223 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4919 u14 14) u78 78) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1657 u128 128),(R Z5367 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2640 116),Z6757,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,Z7501,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R Z7744 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5029 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5514,Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z6893,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4322 u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z5703 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3390,Z7088,Z3390,Z3390⟩⟩,⟨⟨Z470,(R (R Z4752 u84 84) u90 90),Z470,Z470⟩,⟨(R Z1469 u30 30),Z5275,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,⟨Z3616,(R (R Z7283 u104 104) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5397 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2700 116),Z6795,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3803,(R (R Z7526 u28 28) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4084 u14 14) u78 78),(R (R Z7787 u104 104) u108 108),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5049 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u46 46),Z5586,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6952,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4485,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,(R Z5173 u84 84),Z1183,Z1183⟩,⟨(R (R u107 Z2239 107) u108 108),Z5733,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3447,(R Z7124 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u107 Z526 107),(R Z4811 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1560,(R Z5309 u117 117),Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6533 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3663,Z7412,Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R (R Z4955 u14 14) u78 78) u91 91),Z758,Z758⟩,⟨Z1752,(R Z5424 u91 91),Z1752,Z1752⟩,⟨(R u62 Z2780 62),(R Z6814 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3840,(R Z7568 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4128 u84 84) u90 90),(R Z7834 u104 104),Z163⟩,⟨Z1051,(R Z5072 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7011 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4586,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1228 120),(R Z5202 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,Z5766,Z2310,Z2310⟩,⟨Z3515,(R Z7158 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z574,Z4887,Z574,Z574⟩,⟨(R Z1602 u91 91),(R Z5344 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2582 u52 52),Z6737,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3725,(R Z7457 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4980 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u107 Z1793 107),(R Z5452 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 Z2860 120),(R Z6840 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3878,(R Z7607 u104 104),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35628 ok35628)
