import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35042 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1117015860944044056) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 1008922871206674504) (lf 15772246211) (lf 15772246211)) (node (lf 66527500738633) (lf 8191093041535610290198) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 131948912115752) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 9372063014101892137072) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 7305703374689027883040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 9371972904725949218860) (lf 12282388627) (lf 12282388627)) (node (lf 1810651) (lf 1103509465208782916) (lf 1810651) (lf 1810651)) (node (lf 8121147447) (lf 882796791798988838) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 1035951068658057312) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (node (lf 3326221) (lf 8560199085085080240196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 125354795368476) (lf 125355399856260) (lf 125355399856260)) (node (lf 129757137633420) (lf 1144037459110920264) (lf 129757137633420) (lf 129757137633420)) (node (lf 136355080093924) (lf 972878684648833046) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 1117018059967332392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 1103490770423824406) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372026984762366017710) (lf 8560199065293870940192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85771907383428) (lf 14227767307) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 136351656640566) (lf 12282388647) (lf 12282388647)) (node (lf 69825498701855) (lf 6272559594774731063308) (lf 69825498701855) (lf 69825498701855)) (node (lf 206716307161192) (lf 972878685991010346) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596059) (lf 94560953106456) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 139653681234026) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229124) (lf 828752501322055700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 8560289158177139441734) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1026915279751708712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 1117009263874195540) (lf 16040714439) (lf 16040714439)) (node (lf 131407411765419) (lf 8191327228716233981974) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 9060286488) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1103509463061299236) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192074417) (lf 7305703376888051138596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86871553228934) (lf 16107266160) (lf 86871553228934) (lf 86871553228934)) (node (lf 12013887643) (lf 15033172040) (lf 12013887643) (lf 12013887643)) (node (lf 1144037465621381278) (lf 5903651734897633214476) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1720444884563640414) (lf 972874282441506864) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53328528777241) (lf 15033171992) (lf 53328528777241) (lf 53328528777241)) (node (lf 113263053914246) (lf 9371972910223507357750) (lf 113263053914246) (lf 113263053914246)) (node (lf 128108608643271) (lf 1071957876316946452) (lf 128108608643271) (lf 128108608643271)) (lf 3309863))) (node (node (node (lf 4899151889) (lf 3441003) (lf 4899151889) (lf 4899151889)) (node (lf 90068884478223274941366282) (lf 17046683688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1080990361923141718) (lf 14295916739) (lf 14295916739)) (node (lf 1941677) (lf 882790194729222170) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 10470121500) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1053936877918814252) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 1103512761998884906) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2007251) (lf 8781650068370359042084) (lf 2007251) (lf 2007251))) (node (node (lf 10537361555) (lf 1008911878707740736) (lf 10537361555) (lf 10537361555)) (node (lf 17114259615) (lf 14630469718) (lf 17114259615) (lf 17114259615)) (node (lf 123709958095008) (lf 7969786150348663422988) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 111063023091786) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821505680) (lf 136347495497752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7047028805) (lf 1053947873035206720) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 8781623037976501747732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 10469310492) (lf 15235113123) (lf 15235113123)) (node (lf 14832722117) (lf 123151745466440) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642281) (lf 747680006884605974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1026937269984591912) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 134699570298892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058063) (lf 972878685319921696) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 9371999926323713490988) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 1103509465343000646) (lf 15101304989) (lf 15101304989)) (node (lf 7986798679) (lf 8560181054193896308774) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682645) (lf 1053967664244621323) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 139653010145376) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8559964871516177481748) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 1071964470836330564) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 136349911810076) (lf 30239321546787) (lf 30239321546787)) (node (lf 6376005711) (lf 1080990361923141704) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801099) (lf 7305793441184017317910) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647179) (lf 9059893259) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1117019159478976552) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 1103490770692259866) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372022478413690945710) (lf 8560262115688654241824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848892909928580) (lf 14630469643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577388695) (lf 12885606464) (lf 16577388695) (lf 16577388695)) (node (lf 105785658228184424395685918) (lf 7305577262904345001996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 136905775456441) (lf 891813893100847152) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319071) (lf 136347495235608) (lf 1319071) (lf 1319071)) (node (lf 15369543813) (lf 864791188845625398) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041038983332) (lf 7305658332095684329492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277083) (lf 1044953867785797712) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 12214255656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 9371972926716181774420) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071986469458493610) (lf 7305631313796454940698) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 131952938975276) (lf 62125695688745) (lf 62125695688745)) (node (lf 103971162662587912732344344) (lf 134702523793446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132507124990128) (lf 101166076264484) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1677910037) (lf 17046683659) (lf 1677910037) (lf 1677910037)) (node (lf 368669) (lf 16107044936) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 7969687071156861091852) (lf 53332690018337) (lf 53332690018337)) (node (lf 140204310388959) (lf 891820490707484740) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87045020344130017658339344) (lf 16107044888) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 105558888218688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 7453376399873705295892) (lf 131407277777063) (lf 131407277777063)) (lf 3244331))) (node (node (node (lf 1188989885655154692) (lf 3162479) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 15772000427) (lf 1116992771199516712) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 9371972930014716657754) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 62129856929839) (lf 8191327230915257237530) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456909) (lf 1138728) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8043735273822407524396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733373595) (lf 134701986218032) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023603) (lf 792724799251415078) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 128651921014856) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 15704342614) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 972878683977744396) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 127555697705040) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 1053958868151468056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 6051252714582900473878) (lf 62129454243941) (lf 62129454243941)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 94568469331996) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906463885) (lf 131948912230472) (lf 15906463885) (lf 15906463885)) (node (lf 108807751488355205487591464) (lf 6494019608349008805910) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 136347495612456) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 134702523645972) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485287) (lf 7305793446681575456800) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362289686) (lf 116560447045686) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 134706147213392) (lf 1826911) (lf 1826911)) (node (lf 16712130791) (lf 1071947978161913894) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489084556) (lf 1080992562489983082) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 7305631310497920057364) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195157) (lf 7969903275824812474438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 9371810766343270563868) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 1144046255204073544) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098538) (lf 891795194960723990) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9961593105864873607178) (lf 123154362793995) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11879702699) (lf 1117024657037197352) (lf 11879702699) (lf 11879702699)) (node (lf 48934106505241) (lf 1103490771094913056) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856716849) (lf 828753601907441700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 15301927012) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 126456722931776) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 8191020978444014092300) (lf 123710025195679) (lf 123710025195679)) (node (lf 1121531563521933496) (lf 1044936280431722544) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579355) (lf 981879282806915096) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1080963973643829302) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 828759098391920660) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 8560289168072744091736) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 704552) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 9372062998708729348180) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 828753601236353050) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 128651921014808) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 8043600165833586163756) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 1103509463195516966) (lf 136354476007636) (lf 136354476007636)) (node (lf 974931) (lf 882795692287361060) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 100061329932299) (lf 2214797333) (lf 2214797333)) (node (lf 2089153) (lf 119860995244116) (lf 2089153) (lf 2089153)) (node (lf 1585320401457315872) (lf 7969714092754625363980) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 140204243271902) (lf 999906881764573252) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 106113677910173) (lf 1144019866924613656) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 1080969471201968192) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 8560181044298291658772) (lf 131407143526599) (lf 131407143526599)) (lf 3522861))) (node (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1008911876090232872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522515988) (lf 9371981940512506298464) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438324303) (lf 7969732118148251156512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 9060401192) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 981879282807259180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 120410684874907) (lf 16443179088) (lf 120410684874907) (lf 120410684874907)) (node (lf 1108019663920054450) (lf 891813892429758502) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 123154362794070) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 123159932829786) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 7969885229540465754124) (lf 6913024035) (lf 6913024035)) (node (lf 3227913) (lf 1044957171689521246) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 123151745466392) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 9371972915721065496640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 7969714098252183502870) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 120959836651660) (lf 1026940568519524424) (lf 120959836651660) (lf 120959836651660)) (node (lf 136905372803301) (lf 8191147084731138834454) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (node (lf 792728653582860428) (lf 1035951066443415592) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1103512760522489876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773485231) (lf 891800692518862880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182728842672787832836) (lf 12885426187) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639127) (lf 125356540198966) (lf 12416639127) (lf 12416639127)) (node (lf 53332690034719) (lf 5682263784414951669772) (lf 53332690034719) (lf 53332690034719)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 10469212184) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 136354877866086) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 8560009907512451268628) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211543) (lf 1071965570347958342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 10847144912193109426215) (lf 9371954881531346681884) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13893198023) (lf 1026937269984608340) (lf 13893198023) (lf 13893198023)) (node (lf 131407546245347) (lf 909809593470238742) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433745) (lf 1105944) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 11543314476) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 134702523777060) (lf 53332287332377) (lf 53332287332377)) (node (lf 13577312605488242360368) (lf 8560036937906308562980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777031044749778962) (lf 15704580202) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16644571321) (lf 139650862661696) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479630) (lf 6272568601973985820684) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2007261) (lf 891809488611885104) (lf 2007261) (lf 2007261))) (node (node (lf 1318945) (lf 589848) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347394) (lf 8855392018564662329398) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 65427854647335) (lf 8781442893991406600212) (lf 65427854647335) (lf 65427854647335)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 15435874344) (lf 7046766629) (lf 7046766629)) (node (lf 6107619411) (lf 1026943867054456918) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 101165405175834) (lf 1974509) (lf 1974509))) (node (node (lf 5435957261) (lf 136348502523928) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 8855301941074556616748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1794139) (lf 1103490771766001706) (lf 1794139) (lf 1794139)) (node (lf 679987) (lf 8560181053094384680996) (lf 679987) (lf 679987))) (node (node (lf 10404098780955983101962) (lf 1080963975187660854) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1499295) (lf 128657088397396) (lf 1499295) (lf 1499295)) (node (lf 123710025179297) (lf 7305658327697637818380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227907) (lf 972886383511928902) (lf 3227907) (lf 3227907))) (node (node (lf 123705863938193) (lf 123151745351704) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028807) (lf 8855392024062220468288) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 999880487445594132) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 5771952168) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 9150621013826612281444) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332567638062) (lf 7969741125347505913888) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 126452897726504) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 8855419034664868462636) (lf 3691405331) (lf 3691405331)) (node (lf 990912328639266970) (lf 134706147819630) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 131948912230411) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 131956025983066) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1071933684510752780) (lf 15369789635) (lf 15369789635)) (node (lf 3178765) (lf 7969885260326791331908) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 139646433148952) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 8855491103254022799424) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 6493992586751244533782) (lf 66527500754985) (lf 66527500754985)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1144037459110920216) (lf 12013854883) (lf 12013854883)) (node (lf 15772377291) (lf 1026937269984591944) (lf 15772377291) (lf 15772377291)) (node (lf 66527500738601) (lf 6494001593950499291158) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 136347495497768) (lf 3020201997) (lf 3020201997)) (node (lf 121510330671253) (lf 1103463281961631756) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090831) (lf 7969786161343779700768) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 139646432772107) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 8634112148975479734316) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 1103512763743715396) (lf 14832853149) (lf 14832853149)) (node (lf 8523800679) (lf 891803991053746214) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506840682651) (lf 1117015861950873696) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 128657893703776) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819)) (node (lf 3162383) (lf 972885277557784644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1035953265466703944) (lf 1695823) (lf 1695823)) (node (lf 136355549880550) (lf 999900282413105174) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1144039658134208552) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 134700241387542) (lf 48934106603593) (lf 48934106603593)) (node (lf 8855513644349823500462) (lf 972865486348484640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 14228217940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388631) (lf 139650191573046) (lf 12282388631) (lf 12282388631)) (node (lf 52232909938767) (lf 6493920523659648335884) (lf 52232909938767) (lf 52232909938767)) (node (lf 206716307161176) (lf 7305793452179133595690) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596055) (lf 327704) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 136355548954736) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 7305649324896429572116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1035922479140667432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8486511196778003169364) (lf 16040845519) (lf 16040845519)) (node (lf 129207851638955) (lf 8781623039076013375510) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 116557292929048) (lf 1302663) (lf 1302663)) (node (lf 1958063) (lf 125355869110316) (lf 1958063) (lf 1958063)) (node (lf 53332287234073) (lf 1103512761596231716) (lf 53332287234073) (lf 53332287234073)) (node (lf 132507057856689) (lf 7969786163542802956324) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100066162565254) (lf 16644104312) (lf 100066162565254) (lf 100066162565254)) (node (lf 11946770586) (lf 15301640264) (lf 11946770586) (lf 11946770586)) (node (lf 1144036915530023070) (lf 828747003226963980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 210015244697710) (lf 1044931877553176624) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 53328528777233) (lf 15301640216) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 8855473083357955145782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 7305793440084505690132) (lf 128108608643239) (lf 128108608643239)) (lf 3326247))) (node (node (node (lf 4899282961) (lf 3457387) (lf 4899282961) (lf 4899282961)) (node (lf 10994736874783047434250) (lf 100060390408232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916691) (lf 1144050653250650198) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 8560172040397571784730) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 94560953106443) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1080958476085690412) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287405265141786) (lf 1103489672657010736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 9060401224) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019870683611294) (lf 15033172054) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 123709958062240) (lf 8781442889593360089100) (lf 123709958062240) (lf 123709958062240)) (node (lf 3449251) (lf 972888582535184458) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079196) (lf 116554004594712) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5973352521) (lf 8634058116775067467840) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266164902) (lf 8781650059574266019860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 864776894657396764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906463941) (lf 125351037157448) (lf 15906463941) (lf 15906463941)) (node (lf 62129453998121) (lf 7969741119849947774998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731940485) (lf 3408249) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 1144030862041055272) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1103509461450686476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192058031) (lf 999900283084193824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 94562832187403) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810645) (lf 1103512763877933126) (lf 1810645) (lf 1810645)) (node (lf 7986798647) (lf 8560199068592405823526) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682637) (lf 1080989263955099748) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 126459138850916) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 828747003763834900) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293455) (lf 8191327254005001420868) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 139648446742556) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747535) (lf 1144040757645852744) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 882787995705966614) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 9060024331) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1144040757645852712) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1103475377931894816) (lf 66526963769431) (lf 66526963769431)) (node (lf 1974385) (lf 8560289137286418513952) (lf 1974385) (lf 1974385))) (node (node (lf 116558702747780) (lf 14630871130) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 119859653066816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658223678075989245982) (lf 7453151215494289850380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 136905775325369) (lf 909828291610361904) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595743) (lf 11543085080) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1026920777310076982) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 747678907372978196) (lf 1892455) (lf 1892455)) (node (lf 3293467) (lf 1044957166320730192) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 12885426216) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540187664) (lf 8855473099850629562452) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1062978719843958954) (lf 7969714100451206758426) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695903) (lf 123151744958475) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 136350985551916) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 1103489671985922086) (lf 136904298930389) (lf 136904298930389)) (node (lf 132507124957360) (lf 972878685588357156) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214797335) (lf 17046790270) (lf 2214797335) (lf 2214797335)) (node (lf 1581239) (lf 16643981384) (lf 1581239) (lf 1581239)) (node (lf 53332689952801) (lf 8191048000041778364428) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114783983) (lf 909834889216999492) (lf 17114783983) (lf 17114783983))) (node (node (lf 87046200935750735069642768) (lf 16643981336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 1008911876090298432) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 891794095449096212) (lf 135805324288199) (lf 135805324288199)) (lf 3309867))) (node (node (node (lf 1188989886728896516) (lf 3244399) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11745452195) (lf 105557948629032) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 9372063002007264231514) (lf 1744981) (lf 1744981)) (node (lf 69826572574823) (lf 8781623041275036631066) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879587985) (lf 100064618266664) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 8634031084182186917932) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610245066955) (lf 1103509463866605616) (lf 122610245066955) (lf 122610245066955)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 128652189450312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526449) (lf 16107044950) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1044936278015803404) (lf 7181475939) (lf 7181475939)) (node (lf 3383707) (lf 999917876880851032) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1080980466318344216) (lf 1335331) (lf 1335331)) (node (lf 58829174300739) (lf 9371954901322555981888) (lf 58829174300739) (lf 58829174300739)) (node (lf 66527500755045) (lf 828750302432985110) (lf 66527500755045) (lf 66527500755045)) (lf 3408193)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 100066027552796) (lf 55528357404677) (lf 55528357404677)) (node (lf 14832672909) (lf 136347495612488) (lf 14832672909) (lf 14832672909)) (node (lf 132506789404901) (lf 828759098526138390) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 1080983764853276712) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834326425623) (lf 1103490770289606676) (lf 47834326425623) (lf 47834326425623)) (node (lf 131407411994831) (lf 882793493264105504) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 1053936877918584843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362191382) (lf 12214517814) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332690034775) (lf 1103503968992739416) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743))) (node (node (lf 990878240020267148) (lf 1117024658043895920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 720657309608706068) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227925) (lf 972886377069412422) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 10846928735012546469922) (lf 1008892084880998428) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6375989319) (lf 1144050653250650184) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545428901930) (lf 7969885235038023893014) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 85770966892568) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1144046255204073512) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 134700912476192) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129454063665) (lf 7305658340891777351716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 15301640203) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 128655746220096) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 8559955859918876213260) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521802424) (lf 1071957878195994672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302679) (lf 1144008871808172056) (lf 1302679) (lf 1302679)) (node (lf 56630151028807) (lf 1116992771199664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365639) (lf 7305703368091958116372) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277089) (lf 8781650096957661364312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 14630469672) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 1026940568519524438) (lf 5839167571) (lf 5839167571)) (node (lf 1941739) (lf 8781442897289941483546) (lf 1941739) (lf 1941739))) (node (node (lf 139277) (lf 131950455947288) (lf 139277) (lf 139277)) (node (lf 62126769446953) (lf 864785691287486508) (lf 62126769446953) (lf 62126769446953)) (node (lf 16644776148) (lf 1103512761730449446) (lf 16644776148) (lf 16644776148)) (node (lf 974899) (lf 8560172045895129923620) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1008906381149601846) (lf 5972893717) (lf 5972893717)) (node (lf 17114341559) (lf 123159530176596) (lf 17114341559) (lf 17114341559)) (node (lf 1585320401054597152) (lf 7305649320498383061004) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 1044942878038360132) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954589) (lf 116553870278680) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 1144019866924679232) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 8781541973183208931348) (lf 131407143526567) (lf 131407143526567)) (lf 3178801))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1026926274868150312) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 9372026976508780085344) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438324271) (lf 828753601639006240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 123154362794024) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1053936877918928940) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253867210) (lf 134704671424600) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2040053) (lf 909828290939273254) (lf 2040053) (lf 2040053))) (node (node (lf 2214830107) (lf 123151745466379) (lf 2214830107) (lf 2214830107)) (node (lf 106115221553312) (lf 125358956118106) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181459523) (lf 8560181039900245147660) (lf 7181459523) (lf 7181459523)) (node (lf 3260681) (lf 1071978769453793374) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 125351037157400) (lf 3422871587) (lf 3422871587)) (node (lf 12175328513094792527882) (lf 8634112159970596012096) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454243913) (lf 8560009908611962896406) (lf 62129454243913) (lf 62129454243913)) (lf 3457347)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 10469687324) (lf 94569074278532) (lf 94569074278532)) (node (lf 129755929673868) (lf 1144034160575987784) (lf 129755929673868) (lf 129755929673868)) (node (lf 1117024664621465828) (lf 882806692101259286) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 1117015860944044072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 1103473178237517846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452495) (lf 7969885240535582031904) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980732527781374738436) (lf 1105992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405111) (lf 126456051843126) (lf 16577405111) (lf 16577405111)) (node (lf 53332690001999) (lf 5903624713299868942348) (lf 53332690001999) (lf 53332690001999)) (node (lf 1144050661371723958) (lf 7305703380186586021930) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214846487) (lf 85766739034136) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 139653412798566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307766132933) (lf 8781370836397368541204) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 10847144912193109418018) (lf 11543085096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966972619) (lf 1035944469373567060) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245323) (lf 972859988790345750) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 1138712) (lf 1695889) (lf 1695889)) (node (lf 1433771) (lf 116559775957036) (lf 1433771) (lf 1433771)) (node (lf 66526426865737) (lf 1103490771363348516) (lf 66526426865737) (lf 66526426865737)) (node (lf 1657386792259289136) (lf 7305676355290286866468) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256777044239291973655) (lf 15704342539) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1466539) (lf 14227767368) (lf 1466539) (lf 1466539)) (node (lf 1008928926708908190) (lf 6493929530858903093260) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1941725) (lf 7969885249331675054128) (lf 1941725) (lf 1941725))) (node (node (lf 35736342749213) (lf 14227767320) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854519879) (lf 981884780365398070) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118798918) (lf 891813891221798932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 15704342568) (lf 7046832169) (lf 7046832169)) (node (lf 5839151171) (lf 1080987063388209238) (lf 5839151171) (lf 5839151171)) (node (lf 16175177901) (lf 972878684917268506) (lf 16175177901) (lf 16175177901))) (node (node (lf 270353) (lf 139647037456408) (lf 270353) (lf 270353)) (node (lf 91882494649641645356941328) (lf 94563771940908) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232909840411) (lf 1103492970789290026) (lf 52232909840411) (lf 52232909840411)) (node (lf 1666396739890462770) (lf 972867685371740196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 1080963973643681803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2089143) (lf 131955623329876) (lf 2089143) (lf 2089143)) (node (lf 123709890961569) (lf 7305676342096147333132) (lf 123709890961569) (lf 123709890961569)) (node (lf 3252619) (lf 999907981276201030) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454621) (lf 125351037042712) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 1044916484390387732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326257))) (node (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 3020251173) (lf 119852807815208) (lf 3020251173) (lf 3020251173)) (node (lf 119311307530389) (lf 9150666049822886068324) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332299202606) (lf 8191102054232423186464) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422740499) (lf 126453166161960) (lf 3422740499) (lf 3422740499)) (node (lf 1378131176212152338) (lf 9371927868729675431980) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 999919527894007962) (lf 1103490773510832196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8523817079) (lf 1044936279760633894) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830101) (lf 1008926169741606923) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8781623033578455236620) (lf 15369789603) (lf 15369789603)) (node (lf 3195149) (lf 8191246189211708604484) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1008926169741606936) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 9371999937318829768768) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 7305649325995941199894) (lf 66528037642341) (lf 66528037642341)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1117021358502264856) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 1117009263874179144) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731139051561) (lf 828753600967917590) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 139646433034280) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 134702523580428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192090799) (lf 891813892027105312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 8855473077860397006892) (lf 1466515) (lf 1466515)) (node (lf 15101305045) (lf 134703462613062) (lf 15101305045) (lf 15101305045)) (node (lf 8523800663) (lf 7969885243834116915238) (lf 8523800663) (lf 8523800663))) (node (node (lf 86322065875085) (lf 1117015860944044043) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 131956428636256) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 675621313334919188) (lf 15772442787) (lf 15772442787)) (node (lf 3211535) (lf 999906875724660804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 128653330300956) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1117018059967332424) (lf 5436465227) (lf 5436465227)) (node (lf 136355549880548) (lf 1044936278686892054) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 253963) (lf 3473791) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1053968763756265512) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103512760656707606) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372026984762365821102) (lf 1044923081460154400) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116558702747794) (lf 704523) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 12885491776) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 828743704692031500) (lf 69825364451415) (lf 69825364451415)) (node (lf 206716307046488) (lf 891806190077001770) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805829787) (lf 105557411561496) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 139654083887216) (lf 15369674949) (lf 15369674949)) (node (lf 9003056068993060733092) (lf 738671708118220820) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 1044946171204337738) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1053936877918584872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 8855446078252865290324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1071986469458690250) (lf 8560289131788860375062) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433735) (lf 9060401176) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1103475378334548006) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507124990184) (lf 8560081973902582349860) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819742003734659206) (lf 16643981323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 15435874376) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (node (lf 210015244697694) (lf 8191327243009885143088) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 53330676293661) (lf 15435874328) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457193447558) (lf 9371981917422762115126) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805726957799) (lf 882786896194338836) (lf 135805726957799) (lf 135805726957799)) (lf 3162411))) (node (node (node (lf 4899282969) (lf 3506539) (lf 4899282969) (lf 4899282969)) (node (lf 11745468587) (lf 1008906378532012072) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 8412724223781565628506) (lf 14698569923) (lf 14698569923)) (node (lf 62129856929895) (lf 891797393983979546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 1105960) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1144008871808401452) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350219) (lf 1103490772168654896) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651))) (node (node (lf 14698127515) (lf 123154362794056) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 15301640278) (lf 1581121) (lf 1581121)) (node (lf 123709823844512) (lf 891813890684928012) (lf 123709823844512) (lf 123709823844512)) (node (lf 3482023) (lf 118759604551760) (lf 3482023) (lf 3482023))) (node (node (lf 8265006124671624773776) (lf 1008922871206674456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7047094345) (lf 8855419045659984740416) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 8781695095570539806740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473719)))) (node (node (node (node (lf 548875) (lf 3244363) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 85766739132444) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 126450683002952) (lf 13624713357) (lf 13624713357)) (node (lf 66527500509225) (lf 8191102048734865047574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 123151745466408) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721031) (lf 1103473178103300116) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735759) (lf 1044936279357980704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 94567060389932) (lf 14161207443) (lf 14161207443)) (node (lf 1396146124410372118) (lf 105565330604086) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14832803997) (lf 134704670638160) (lf 14832803997) (lf 14832803997)) (node (lf 7986667575) (lf 972868784883367974) (lf 7986667575) (lf 7986667575))) (node (node (lf 720662262378037388) (lf 1144039658134208523) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 128658162139236) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 7969687075554907602964) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326223) (lf 8560289157077627813956) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 864776895194464284) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 1117021358502264904) (lf 5302214727) (lf 5302214727)) (node (lf 58830516477995) (lf 7969876227838769135638) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 9060286475) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1080992560946429992) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 1103478676466827296) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856913489) (lf 8781650066171335786528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238247673875) (lf 15033171979) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 123158187999296) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 666609716033650700) (lf 123710025195727) (lf 123710025195727)) (node (lf 136904835801273) (lf 101166881570864) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 94562832187416) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1035927976699035702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 8560036929110215540756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326235) (lf 1071978764487606352) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 589864) (lf 2751782949) (lf 2751782949)) (node (lf 12396716473473078771728) (lf 9371981933915436531796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1071985919098699946) (lf 8560009910810986151962) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 125353386082328) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 139649520484396) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 1103490771497566246) (lf 136354476007636) (lf 136354476007636)) (node (lf 132506990739632) (lf 1044936279626416164) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 48930482233367) (lf 100064618414134) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581231) (lf 17046683720) (lf 1581231) (lf 1581231)) (node (lf 53332287299617) (lf 828750301761896460) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783967) (lf 107764488208452) (lf 17114783967) (lf 17114783967))) (node (node (lf 87046201075363972919787536) (lf 17046683672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259987013) (lf 1026926274868215872) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 7969885233938512265236) (lf 135805324288167) (lf 135805324288167)) (lf 3326251))) (node (node (node (lf 1188989886728962052) (lf 3285391) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 15772016811) (lf 954868679756480552) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 9371972933313251541088) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 8560289133987883630618) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96767761850508) (lf 100059182333963) (lf 96767761850508) (lf 96767761850508)) (node (lf 1080961229026328720) (lf 8855392013067104190508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 134703329247300) (lf 122610245066907) (lf 122610245066907)) (node (lf 1859763) (lf 8560081975002093977638) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 139646433034251) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 16643981398) (lf 12953526433) (lf 12953526433)) (node (lf 7181492323) (lf 7305793435686459179020) (lf 7181492323) (lf 7181492323)) (node (lf 3178761) (lf 1044953873154637912) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1117009263874179096) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 8634103152771341254720) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273498697) (lf 7305631311597431685142) (lf 57731273498697) (lf 57731273498697)) (lf 3440961)))) (node (node (node (node (lf 9518817198302440800260) (lf 3244369) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 88255274378863047984037892) (lf 105563585773596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906414733) (lf 139646433149000) (lf 15906414733) (lf 15906414733)) (node (lf 136904835916005) (lf 7305703369191469744150) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10537246853) (lf 3539321) (lf 10537246853) (lf 10537246853)) (node (lf 130304007577741) (lf 1144034160575987752) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 134700107169812) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407411994799) (lf 7969876233336327274528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 12214255627) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034767) (lf 1103512766159634536) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114783975) (lf 8560289140584953397286) (lf 17114783975) (lf 17114783975))) (node (node (lf 990879889489035404) (lf 1144046255204073483) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021443) (lf 128658296356966) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727093284) (lf 7969714097152671875092) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277077) (lf 999907975236288582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 1026906483658915868) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7449731143) (lf 981901273039814740) (lf 7449731143) (lf 7449731143)) (node (lf 1630361895557480490) (lf 8191246163922941165590) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 9060024344) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 100067101294636) (lf 1450159) (lf 1450159)) (node (lf 53332287332425) (lf 1103473179177041956) (lf 53332287332425) (lf 53332287332425)) (node (lf 1657386792662138960) (lf 747687703466000420) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 15301959780) (lf 47830836371475) (lf 47830836371475)) (node (lf 16644513974) (lf 131954281152576) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862815) (lf 8781316788803793485836) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121530463204868280) (lf 7305793455477668479024) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14966579351) (lf 12214255640) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1144014369366540342) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 792714903646765076) (lf 56631493189671) (lf 56631493189671)) (node (lf 3326241) (lf 8781695136252470034526) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 15033172008) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 1053962166686400598) (lf 6107603027) (lf 6107603027)) (node (lf 15906726061) (lf 882806692369694746) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 131948911722507) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 8043645201829859950636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16644833497) (lf 1103478677137915946) (lf 16644833497) (lf 16644833497)) (node (lf 811091) (lf 891802891542118436) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1008906378532012043) (lf 5972959257) (lf 5972959257)) (node (lf 17114341551) (lf 125358553464916) (lf 17114341551) (lf 17114341551)) (node (lf 123710025212121) (lf 7969732107153134878732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3187075) (lf 909835988728627270) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454623) (lf 5771952152) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416071) (lf 8043735284817523802176) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941383) (lf 909808493958610964) (lf 135805726941383) (lf 135805726941383)) (lf 3211569))) (node (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1080969471201902632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 9372063005305799114848) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 110621361578709332567834670) (lf 7305658338692754096160) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422724115) (lf 123151745089547) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 1080958476085805100) (lf 1466419) (lf 1466419)) (node (lf 999920078253867162) (lf 134705074077790) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2007269) (lf 101166210482214) (lf 2007269) (lf 2007269))) (node (node (lf 15944730714125) (lf 125351037157387) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 972854491232206860) (lf 15504023779) (lf 15504023779)) (node (lf 3293449) (lf 1071984267011932264) (lf 3293449) (lf 3293449))) (node (node (lf 6644097059) (lf 128649974693912) (lf 6644097059) (lf 6644097059)) (node (lf 12175328519692063694858) (lf 8855473088855513284672) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129454243881) (lf 6125057705276382412822) (lf 62129454243881) (lf 62129454243881)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 119857237147676) (lf 125355869642914) (lf 125355869642914)) (node (lf 129757137682572) (lf 1026943867054456904) (lf 129757137682572) (lf 129757137682572)) (node (lf 1117024664621465828) (lf 891813891356016662) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 139275) (lf 3359103) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 1035953265466703912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511405016791359471638) (lf 134702523662358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773452463) (lf 8191246169420499304480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 589835) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 6051198665889813790732) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 1116978477548142616) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 131957099724906) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 6272631656766815633428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 8560262136579375169606) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 94562832187432) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 1053958868151484500) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962059) (lf 999881586957221910) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 100064618266648) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 134701180911652) (lf 48933972287513) (lf 48933972287513)) (node (lf 132507192107241) (lf 7969759141945038684196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044239291965458) (lf 15704612970) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1466523) (lf 704584) (lf 1466523) (lf 1466523)) (node (lf 1144037465621479582) (lf 7305586270103599759372) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16376496348) (lf 8191246178216592326704) (lf 16376496348) (lf 16376496348))) (node (node (lf 53328528793629) (lf 704536) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736550504854511682) (lf 1026920777310191670) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118798886) (lf 101165002522644) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227943))) (node (node (node (lf 2751602693) (lf 3359083) (lf 2751602693) (lf 2751602693)) (node (lf 1400875) (lf 16107044904) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 1117015860944044118) (lf 5839151123) (lf 5839151123)) (node (lf 1941733) (lf 1071957876719599642) (lf 1941733) (lf 1941733))) (node (node (lf 401425) (lf 10470088732) (lf 401425) (lf 401425)) (node (lf 132503030849709) (lf 981879282807144492) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 134701583564842) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2023669) (lf 1044925280483409956) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 1144014369366392843) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 2089135) (lf 136353669906516) (lf 2089135) (lf 2089135)) (node (lf 123709958095064) (lf 7969759128750899150860) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260675) (lf 1044943977549987910) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454609) (lf 128649974579224) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416069) (lf 981890277923536960) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 1071938082557263892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277107))) (node (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 125351037042728) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 9150666050922397696102) (lf 121510599237829) (lf 121510599237829)) (node (lf 110621361574202983892762670) (lf 8560036935707285307424) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5570224147) (lf 128652189450280) (lf 5570224147) (lf 5570224147)) (node (lf 1499315) (lf 8486529189186280128556) (lf 1499315) (lf 1499315)) (node (lf 15101305051) (lf 134703328395332) (lf 15101305051) (lf 15101305051)) (node (lf 8121147495) (lf 1071957877524906022) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329101) (lf 1026940568519524363) (lf 1946329101) (lf 1946329101)) (node (lf 97322144410151951708749891) (lf 139652607492186) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772475619) (lf 8560289126291302236172) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 1144034160575987736) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 9372026958916594040896) (lf 15772278987) (lf 15772278987)) (node (lf 62129454227529) (lf 738672807629848598) (lf 62129454227529) (lf 62129454227529)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 774704900767809564) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 119852807929928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 7305658333195195957270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 1008922871206674472) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 1103490769752735756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735783) (lf 101165807829024) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 1103500669249847366) (lf 1843421) (lf 1843421)) (node (lf 8523800631) (lf 8191246172719034187814) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 1144037459110920203) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 7969669061156398088212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244303) (lf 1044942872669454404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1144039658134208584) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 1071957876451164182) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 3506559) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1080990361923141672) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 134702523695130) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372026984762097385646) (lf 8191327234213792120864) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116558232961156) (lf 1138774) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282290327) (lf 116561118134336) (lf 12282290327) (lf 12282290327)) (node (lf 69825364451407) (lf 7231790286609372577804) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905775456473) (lf 8560199070791429079082) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 139654620758136) (lf 14295801989) (lf 14295801989)) (node (lf 9003074083391570215076) (lf 828753600833699860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 999917870841004112) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1080958476085461032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 9150593983432754987092) (lf 62128917192721) (lf 62128917192721)) (node (lf 1071986469458690218) (lf 828750302701420570) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695879) (lf 119855827861528) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 128654404042796) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426767385) (lf 1103478676869480486) (lf 66526426767385) (lf 66526426767385)) (node (lf 1085498367919587504) (lf 891813892295540772) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143619768341) (lf 16644137080) (lf 18143619768341) (lf 18143619768341)) (node (lf 532509) (lf 15704342600) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 693631313797922828) (lf 53332690018385) (lf 53332690018385)) (node (lf 210015244632158) (lf 8781650074967428808752) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 53330676293657) (lf 15704342552) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250566) (lf 9371999931821271629878) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407277777095) (lf 8560172037099036901396) (lf 131407277777095) (lf 131407277777095)) (lf 3195179))) (node (node (node (lf 1188972293469110276) (lf 3539307) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11611234467) (lf 1035927976698888232) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 69826572574827) (lf 1044919782925271066) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 327691) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 954857684774584364) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610379350171) (lf 1103492971191943216) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023635) (lf 7305703377987562766374) (lf 2023635) (lf 2023635))) (node (node (lf 14698143899) (lf 126452897726536) (lf 14698143899) (lf 14698143899)) (node (lf 4362477601) (lf 15435874390) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 101164465651724) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 122058139484240) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 1035944469373550616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047159881) (lf 9371927879724791709760) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 693636811356061718) (lf 1908841) (lf 1908841)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 1008892084880736284) (lf 55528357404707) (lf 55528357404707)) (node (lf 14832722061) (lf 128649974693960) (lf 14832722061) (lf 14832722061)) (node (lf 108807456308923179341512744) (lf 8560036930209727168534) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537279629) (lf 3449251) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125901) (lf 126450683002920) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1103478675661520916) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203907735727) (lf 1071957877122252832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 12214403126) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1810589) (lf 134705744511056) (lf 1810589) (lf 1810589)) (node (lf 17114800375) (lf 1044926379995037734) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489084564) (lf 1080990363466727526) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 828750302298767380) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178773) (lf 8781650085962545086532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 9150449837458353291292) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 1144042956669141064) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098570) (lf 7453376400973216923670) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 9060401163) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1144042956669141032) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 134702523744288) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650343447) (lf 15033524320) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 125357211287616) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862875) (lf 7969660049559096819724) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 972878686393663536) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302683) (lf 94563771711512) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 1053942375476953142) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 6494019607249497178132) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178785) (lf 1071984262045827152) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 3288670247) (lf 14227767336) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461298454544) (lf 9371999948313946046548) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177963) (lf 7305649328194964455450) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600842271574581133446) (lf 126452897726488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 819749695013699628) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034163412) (lf 134701315129382) (lf 15034163412) (lf 15034163412)) (node (lf 974947) (lf 7305793448880598712356) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 100064618528822) (lf 5972893719) (lf 5972893719)) (node (lf 1581215) (lf 14227783764) (lf 1581215) (lf 1581215)) (node (lf 1585320401457315920) (lf 7305631306099873546252) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114718431) (lf 972885284000301124) (lf 17114718431) (lf 17114718431))) (node (node (lf 87046201075363972785569808) (lf 1116998268757737496) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4899528773) (lf 1053947873035092032) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 8191246162823429537812) (lf 128108608413863) (lf 128108608413863)) (lf 3391789))) (node (node (node (lf 1188989886728962064) (lf 3309935) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 15771984035) (lf 981890277923356712) (lf 15771984035) (lf 15771984035)) (node (lf 1531272257522516036) (lf 8855473106447699329120) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438324327) (lf 7305649331493499338784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 9060286504) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 9371900847131911159852) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 134703463465030) (lf 122610245001371) (lf 122610245001371)) (node (lf 1728691) (lf 882806693175001126) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 116557292945492) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953460897) (lf 17046683734) (lf 12953460897) (lf 12953460897)) (node (lf 6913024067) (lf 891789697402585100) (lf 6913024067) (lf 6913024067)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 119852807929880) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8855464081656258527296) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273498665) (lf 720658409120333846) (lf 57731273498665) (lf 57731273498665)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 10469572636) (lf 125905692565667) (lf 125905692565667)) (node (lf 129757137682628) (lf 1008926169741606984) (lf 129757137682628) (lf 129757137682628)) (node (lf 136905372803303) (lf 792716003158392854) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 1026943867054456872) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1103509461987557396) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773485263) (lf 8191237162221244547104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 12886007872) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 123157516910646) (lf 12416639143) (lf 12416639143)) (node (lf 69825498701915) (lf 5534689831825006821388) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783927) (lf 8781695105466144456742) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 85764591550488) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 131956831289446) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 8191075026037589147668) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162391) (lf 1044943972181082182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 9150593952646429409308) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7449862223) (lf 1008922871206690900) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164155175485482) (lf 8560181045397803286550) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 94567060045848) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 1103478676735262756) (lf 66526963769429) (lf 66526963769429)) (node (lf 1657386792662138928) (lf 7969741127546529169444) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256632915856673923090) (lf 15435874315) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202699612367) (lf 6051207673089068548108) (lf 140202699612367) (lf 140202699612367)) (node (lf 2007277) (lf 882802289357127728) (lf 2007277) (lf 2007277))) (node (node (lf 1826975) (lf 12885426200) (lf 1826975) (lf 1826975)) (node (lf 12027664488512367419458) (lf 8634031089679745056822) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61029808136231) (lf 8560081965106489327636) (lf 61029808136231) (lf 61029808136231)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 15301640232) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933395) (lf 1117012562409111638) (lf 5704933395) (lf 5704933395)) (node (lf 16175177957) (lf 891813891624452122) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 131950724382744) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8412580083304722071596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 134702523826218) (lf 136354476007636) (lf 136354476007636)) (node (lf 811059) (lf 7969885242734605287460) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1026920777309929483) (lf 1269787) (lf 1269787)) (node (lf 1499311) (lf 126458065109076) (lf 1499311) (lf 1499311)) (node (lf 123710025212065) (lf 828753600296828940) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 108863999836230) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893777) (lf 119852807815192) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286983) (lf 8634031095177303195712) (lf 5973286983) (lf 5973286983)) (node (lf 135805726941351) (lf 972858889278717972) (lf 135805726941351) (lf 135805726941351)) (lf 3244337))) (node (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 116553870278696) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522401300) (lf 8855473108646722584676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 110620845065368920025317422) (lf 747685504442744864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570207763) (lf 125351036780555) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 8634058105779951190060) (lf 3691405347) (lf 3691405347)) (node (lf 999920078253801626) (lf 134705745166440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2007253) (lf 972878685722574886) (lf 2007253) (lf 2007253))) (node (node (lf 1946378261) (lf 126452897726550) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 128657491050586) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1044912086343876620) (lf 15772459235) (lf 15772459235)) (node (lf 3326217) (lf 891820483728162884) (lf 3326217) (lf 3326217))) (node (node (lf 3422904355) (lf 136347495612440) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 9371981922920320254016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 6272631657866327261206) (lf 66527500755017) (lf 66527500755017)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 123155772080156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970471896088716) (lf 1117015860944044104) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131957033582820) (lf 101165136740374) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 1080989262411497512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1103489670912180246) (lf 1777753) (lf 1777753)) (node (lf 9372026984762366017742) (lf 8560181050895361425440) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670533) (lf 1138760) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690001951) (lf 6124985642184786214924) (lf 53332690001951) (lf 53332690001951)) (node (lf 1693419988264484952) (lf 101166478917674) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2080595991) (lf 1144000075715018776) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 136355146301546) (lf 14295802051) (lf 14295802051)) (node (lf 130307497435301) (lf 6493992585651732906004) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293463) (lf 8781623065464292442182) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3375457) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 954857684640038952) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 1080980466318360660) (lf 14966972615) (lf 14966972615)) (node (lf 131407411962027) (lf 1044917583902015510) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 105562176487448) (lf 1433739) (lf 1433739)) (node (lf 1433767) (lf 119858310889516) (lf 1433767) (lf 1433767)) (node (lf 66526426865689) (lf 1103500666968145956) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507192107185) (lf 828759099465662500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819742003734659206) (lf 16107044875) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1400987) (lf 14630469704) (lf 1400987) (lf 1400987)) (node (lf 9371954918371161129118) (lf 675616915288408076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 8560181059691454447664) (lf 2089087) (lf 2089087))) (node (node (lf 35736342732825) (lf 14630469656) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486173379) (lf 1035927976699150390) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777123) (lf 972878684514615316) (lf 131407277777123) (lf 131407277777123)) (lf 3260711))) (node (node (node (lf 4899151877) (lf 3391851) (lf 4899151877) (lf 4899151877)) (node (lf 10994466657705893576714) (lf 16643981352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 1144039658134208598) (lf 14698586323) (lf 14698586323)) (node (lf 15906676909) (lf 7305793443383040573466) (lf 15906676909) (lf 15906676909))) (node (node (lf 663569) (lf 10469212171) (lf 663569) (lf 663569)) (node (lf 132504104607919) (lf 1026915279751938092) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275482) (lf 1103509463463952426) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2007267) (lf 8191327236412815376420) (lf 2007267) (lf 2007267))) (node (node (lf 10671595675) (lf 105562176553024) (lf 10671595675) (lf 10671595675)) (node (lf 2089119) (lf 139652204838996) (lf 2089119) (lf 2089119)) (node (lf 1013431976714764448) (lf 7305703363693911605260) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 131948912115736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973286981) (lf 1035933474257289280) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 8191327227616722354196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309875))) (node (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 126450682888232) (lf 3288703013) (lf 3288703013)) (node (lf 121510599237781) (lf 9372026982006338224234) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090855) (lf 7305676353091263610912) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3422773267) (lf 131950455947304) (lf 3422773267) (lf 3422773267)) (node (lf 12282388643) (lf 8855464070661142249516) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 1103500669115629636) (lf 14832853205) (lf 14832853205)) (node (lf 8121147479) (lf 7305793449980110340134) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397525) (lf 1080983764853276683) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 5903633724897170210836) (lf 15504007363) (lf 15504007363)) (node (lf 3293453) (lf 909834882237677636) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 1035951066443415576) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 116554004594760) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227497) (lf 7969732112650693017622) (lf 62129454227497) (lf 62129454227497)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p35042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7821e4c05b079144b60d58542a25711fc09551298caa0a72407c7e9101d449e3bc87a3912e1e8a892c07301ae0a040218084a24703c40a38136a243069c067511f857a1aa23c4c5f3203902c63c480b0960b2c14044479590da1e5288ec3d522371ac422551198ffa1db288bc0790ec243fa848d091016141c6155907090172264405511580fe0ac4067511380ca27f23c1c0b10f06225c3b6806b000a43aa888c2e5019d424e05890930271443e034910d800e0eda203c081080d2ab65538aad0cde2aca885c0590566033a884c3dd0891441e2a2844ea20b02ec17850f9a1f2101a881c039011144063b887c8a1ff10941bd90fd87aa0ee23c3c787016143ee408844aa1f3009c06747878f0e43de3b8806a8f1b1e3405850f58902133a879c48109ad43c60a581389fc3152c7f050ef8ee22052876c783016143ae1128234a18b1cb4199487f913621fc36d47c1a18a1f02874c24d007a019a873c7710fad42660a580db049e0a9c3cf507f8a96113a3cfc79f10761f04119800f000a41fa3cfc7750f3e4262848d0910471439613982e8a1c71e6c3d35081802a02c484087568f9720ec3e550e180ae06d40a047f9910e1fe2403c7e9100d437e0c39008960b2c1405850dd809a0a2c86dc1fb04351e163c280b09fc302c42278fe10f05436615b86c4a1af03a4174508783f2421a86ac057036604fa868c0d321a1434e38e8338a1a3021403490cf8ee21df2866c4590a26137a865c51318d9419e02c9066a1931154237425f80ee097a863c8190fd21e02862c83b0efd430e074829105d142a603d80e9052242a23f6c88d0fd91d7e3af8818a1830acc120505b88aa12fc82d47678ece208a833c2b320cd42fe37d8720a17b2284419c89b10652236447888c8f171e2c05850bb9056211c453481d9136207285cc7050a3a1d1285bc5eb1fa941ae073906a913b227c44e9052a0e7015c0d990728f8b225c3e250b583e216dc11d47bd910e1ef2859c7b10ee3221c3b850b1849e42c20e4c14b03914256058909302791f1e3e3909505ad42c601d80668ef722643bd50af8fa60b5a856cfc3109142ae2c790798db641e442450a9809a026a853c8990f8d424684887bca14b076c1b94b058f06225c3bc47b98cce2c123b0c8070ebf02c43b0878c8eab1ee43e087550ebe1db440290a490031e1c058475b81621e0c3c387550eb61db440090a5a11a01aa851c887100142863e0883b1009427e21d8542a13b07c411a509b86f612541de509980ce000c09b5097810a0b543bd909591321f52847d08f01611e6e443879aa1271e6c848c8870f0d423e3c49003026d1f663af87d8a11b001c1dc508b8cde2b12835c07b030e41aa3cbc8970f2d422601e80db029641b603380b120da1db2843c2bf00b20c5c12047a990da1ea283dd07b0f7142160cf8136a107225c3dc47a591321e923fec8970ff9420644c87848f7f040409f479d8f3a21b43df507f826e019c83ec79720f7225c3b6479191321e4283cc89f10f93fe60408ff8a0ef1d7c3e050759142217e44d885ea0e70c6409f42258f8202c43af878a843b087400e8224a0e307c4119506f85aa1f4e05887d320db225c3c1506b8096026a834c059057e419e0fc8240a0cb12040934879914a1adc3b2c76510f1418e37d874320c33f1438f505f803e00cc10d505d887e150a80dc4c713653f2637d8fc88fcf1304222860720351da63b487e6840b080c10286f0a057143c815505b88e2208c39187678ece224a3b5c76b113941660e08550a0af023c21050558dfa17dc38f50538df61d123b5c76b11121c8a828c709076a1262827c7130de60cb439950398de640e2826c6fb0e45412e7fe8034a09315442298843208f207c2384aff85a62bfa822c7070e89410e22a8470a083140439e503f89520ed47cf488191021b6a40fc88f103d40f640d8831913e20c281dc831113e222281cc6170e5d40de0ed85648ec71d8c3f18310a06b1264819c81b104b227c41242df85ce0b7c06750318d7a1cf2817c02f0062161a816c50f011e07640c8502b83ae023c0c850298e1a12b4813c1330935409636f8fd6a0470ae413850218a1619741d28416a03f194c2808403082d40763a086b5113a227c439501b8e3e40662a79017911a223c42150158e0e0c3a809c4a32023114c237500f83fa07ec1a1500d868601fc0fd82bb04e1402e0408439070e101a804c1010241401e05d80cb03c10f0602d83c0a00b200c801c86d0f390f0e1e190018b82172c3784fff8182031c01a4ffd83fa07fc3784ffb80b610e41e04ff98876101a7fbc72d09ad3fd636286cd056e3fce22180ce9fe3041c2344fef8a0e10727f6c1ab0a753fae212844c83d3141c21041e383d202dc0f14fe98cc21cf239ac6f30e693f9e379870f0e653f9606481e49fc703ac1b882f09fc3225c4084fdf8e1e1c5430d4fdd856e1a9a7edc1ab03c2155c39e453d80b60dfc1e145398a7a032c29c4fd98e0213143914fd78a1e1cf27eac7210b1e3f4e445884b9136212a7e8c6e11f9f19847e6c5070e793f2e2ec8fba9f931c847e3c7431f8b22247e1c89f11393f0637f84b30e45316e088816a988b3f0462284a518b53f0625584b7187d3efe30684c10e492f66380872295db2f641a28aec9f7b118423180349f77080415c82489f73144c7dbc45909b9) (ReplayFast.packedGroup 6 0x1d02824c4a12091499e2b4858ea4cb114c2508470907b20f4424525988a64962931c84b0b1d42ae2b490aaa4c3128492fc51d217249762a8925b908a229a92cc4a1217211c440f88a2a4af180c38f52558a0a1212095c6fb20b50496095801b0249494e3338742a4a31bac2d0524f85760d8a926c45f0909492e2659236a493193c39e5247870e0f22922c65f0e79490e3798fe8a483163491fc84d10c148f632a873ca477104439e52398a2e154291bc4ff08be121a91ac81d1096163436a846e89c71494271523388be1222918c6f50e7948be3318740a45b1304391522b90ba18d2914c3a50b4d489e1348342a44b199c31952238aee1912910c6e30e79487e280840309e5487640e851d243721042a752198af600d2823c07500f247b422a90471069485e4458722a42b1404909c6f5226d4846281816509e9483e08f8488a41b12dc23783930841482e22f84f2a2230b7488852098ea2481e36e873ca40b1a3c34692010ac1480e34780cea40307640e980ce8c771a8c31d873ca3ff09a432351fd85c61b228fdc1fb04e147e603c807723dd47de31a871f23eb223443051f3a19a47c641a888d0e4547be2b58634a3db115427051eb900a428c83b91e99002002c11a51e780f6039c06751e58036086a8f1c50109f147861bf83c0a3bf101c1c081e8a3bb014411051db8ef61ffa8ecc37b07b2475e1dc9119a23201aa441c4951106401409e51d58dea08828e9c03f01ba096c1f0806aa3a315f432251cf8a1206528e6c03f079e0ee48e5d11900d14726330841ea38f13b462d51c5856a462c176515d855607c48ae51c386fe459a8e0c0d9008a02228b7c65122dd1f1e13a81ef0f8d46fe2ad873ca37b00f4035513b8b0a44ea8ddc031020a041c1e485d18ba2175437851b9a0d6061c0258295025646de28591b58dee1cf28d9c07b032546c6286873c87170e2c1c486f0a35f141c20b507ba0f608d28d6c68d0ea146ae15a80eb06de0ba28d4d00f0441469e28981caa34b07b4874907b0465468e21f83c8a3431db48cfc429108d467602b81b3019d466e01c83dd233301a48678086a32f1ddc40c844ea32b194c32551938aee16828c8c64f231f1a04324512180ae44828c6c2930e79462e32c873ca3130d8c8c3c2fd068546161a780cea30719647eb4ff3836e3fca8c0c6a70d4a45fe2be864aa2fb0ddc1db517b8d06033a8bcc14122ef00c41e05175870a0eb28b2c44322c945ce19483230de11f7e15385af0d5e19da1bec37d0fbd3fce1618ff2a2e310fc1e3516f8aee192a8b6c57d0bc145ae327864aa2d343bc22450b3a166072a8b3c43f078145963a79152a2c71aac30f51618a16121a8afc3ad0cba3fba8adc8470f1a1db4403915aa2bb42c43b687c504ee09828add10d00d5456620a873ca2af1bcc39e5155892a04f287dc84721f5454e16186a68cf3216c33c5151804a086a8a7c2970e794536285873ca2973ff41115149888214f284cc0dd07c642628a3c307065d45161bb83b8a2870db419751418ad23f52891c2c3223b110406747c7854a1f1c130511790221122884c6530e79440e3a782c306c543f62ce83aca1e320ac36d50ed86fe0eb2868c18b0e79428628381e4870b0e141c186f0a1370684423508580ce41f484250998d6210ac2255097854e092c44f5089824e14340c8489f81ae010c140889ea0ff052c8424b05a1420ee244fc073212d226e0398b048787016c1e1489981ca447244bc42d222d223e0cd9088910f037c8844885885241fa441c42f2135220603990d090fb066c891487b833643c2438c19b213121be21390fc90db01cc881486980a2086a0acc07502b10226039808884c301dc130415b80ea056a0aec07502b90216039808487e701e41f943f180f20fc21fac07907e9021e039808684c701dc13143f780f20fda431c88f1101215e44788569053223c41447e3911e1f8a426c88f10991f3e44d87ce8eb3221c3ac4793910e1e4a423c89721d91d4e44b87529013225c43447f1912e20223f7c7f10fdd1f463f887d0908b211c4224839908e20e2415c8471055208e423882286fb21ec1be485d90f6218a42cc87b10b1213e43d884e8fbb227c3ee4853913e217241ec89f10a51fa63f4887090771fa441e482f8fd220ba40cc7e910311fee3f487fa8ebb20ec3ae485b907621ba416c83b10b50bee43682fa8fef21b441647b390da1eca3abc8990ead1fce44c87f68f6f22643db46db910a1b6a3efc8830db51f7643e86da86fb1fcc1be42fb8fba0bea3aec7df05f500563ae80148eb31d6400a47578eae00523a9c7530029421607c9084a27b066489e50c180b24302811c07f2045168e37a85a29f9701647e5424180b20902124c0590491091602c824484870164121424780b2091a138c07f04e11cbe379872e890f1bdc243414380ae050a0a2c0570289026e03d809a8283015c0a045a18dea16822d4c6f50b51169637a85a48b4f1bd42d3448b8dee122a242c6f70909122637b84888e631bcc39847338de61cca62dc07d18b505ae03e816a878b016c1e243c780b60f1a81cc71120713fee1c38ffa9f7701647dd513f834e1efe02b87bea27b01d4079816f02b144ee2c18034a163037485851398c9e1b3289bc65d0e7904fe02b81a7027d44d6330829aa267198420b513180960482897c1ab0ab2)) (q (ReplayFast.packedGroup 6 0x259a9bdd37b029605446c0537b9b1e05246f5479d84761e7409e53778046005c0934e45818e030c2a04e0d8292387a4b3c8b9018602d402b8f670e5a1cac70681e7065a38f44b388ea9c1b22e47b3872d1c1938d623f873c9c1b016402b8e451c6a3832722c05b02964ddc7558e9d07b223ba71ac05b00ae391471a83d904a623ba9bcc05b1eb54da600b80250cba1984111495f92ca23040e3895e9dd3052c0a88d849d0f016c02c86870bc52396743872d00b6015c472832d1dd223bc4758e3107b238fa8c6d36907593d0e19688ea9dd33a1c39688e5065a3d0c032891a9d6b04cc4b14967802e009475a822126d2016402b8065129a259c1168f0f1c12096c0a58ee906e246327a1c70f00b2005c01288c1117a3ad4110937f26d23c3c467c22d119d239637988e526fa4dec9bc88c9038a22cc46080c5016a016475a937f1e1e093c7a182e905263f5a9bfc05b00b20f641298f02a6f3071c9bc537d818602d40f3918ca6f7257c03288bea6f301944b2537780b239ee73d82531d554dd614382e8a6df140c39e518d80b239dc1298ea49d6b01648c6825904a63ad28c6c0591e1e093476e4e87a6de1c3c39886f3231a185c30c8e869e5b016c02b8e1d02963a12743c0c3016a016c7ab8f2d03ce3a1c9b6c8cf11820ed44624f2d80b23bd402b8e1f002e00941a988eb049e09347968ec905c6087a8c6c0c7018a030c05a805900ae3d9c70f8ef526da14ec1a984ff11d6093c1268f2d1d92463417648eb916a23c409988eaa6df4dbc387873100b601640138017004a18641d682211eae3bd47a68ec9079e09344775373829622e275fc24f049a3afa9b8c94d045a259a9b7c35126db016477a80c5018602d40f382f11d0e3cb49b5c24f11693a1e02b8e1f02963a1a9b4c05b00b24d9e2ba85e0a6cb016c1268ec6a6c7016c1278f28a6c3005c9afc02504414d7698b921a907f153c412883ea6b71864110510f8ee6200c1ea910ea6b30a9c87547558eaa08d29abc6eb0dde082a9aac1ad02814d4e0f69351855e08d29a7c12702421434242534d889243de87b8814a6971fe4406534988820f229a3c0cb0176079a9a2c0bb01721d3c3545343840a09029a0cfd701354cfe26d815ca67b068c3c5533b81ce060404d5339855608ea99bc1dd0ac14cd6900931ca667217441b5331a3be3fba997c9c31442045c5aa532d80b2090c01580cea657222c425858ca6531a1c993c7150ea14c9637e871ea6471c4c30f872ea6430e5c98fc56b0b194c762848560a63706a494646718a2e19c436a86d10c5e41d43a046718a2e19c498853198df61c7a98bc4b50bfa4c561cb9234a627100c20f52418cce15ac920862ea623145c26e530f8cca15b4317530d8cc2026414e517f810201fc8bf530b9dc63bcc3158efca613213443b507ba0f601aa980c5132601457e040807b005a00648af8418a60f08442ca5305822a11c2981c7110e614c060998e22a5ff00ac12052ef8a0e4bba97ecfc30e854bb6040807f22de01ec01680190ca64bb23b4c64f0ed14bee411846ea5f301ec014801900fa4bde0938192a5eb143c20e52f38c96193432786a6a5e3198c3a14d8b9b1e362c0b88d24a5c313f497052ef8cb24b92976c3ad083d4bae03d801900fe00ac110829ea5d3180c7ea52e780f601fc14e82990cbe463a96cc07b00fe0b8c96c52dd80f601f496e52e5810201ec20e52e38ad6163a970c08100fa14bc27b52df8c121c8296ec50903b60642844c08100fa13fc96e50338e1a04cc2538117093640cc238418d80f600a400c807d2112063296ec45f09f14b6e39d81908b7f16fc37852d98cb60a728ecc42d23b1463e00c802b04411da6040807f231d0c4638083108ec71d8c451431186221c8c3b48894a5af145c26f52d5807201a4867886ca27f01ec03e873b032244fc0c94f738cce3dca969c6810d9135460ba8d50a5a30ae41008242a59f0f8412c858b14f94b3615992c2a5971b3c36a8498840f081c10486f0a5931bc41048342a58f3ee42558513106621042a852c580ee0a943c552c383f2090a960c5590a814afe0f68752a57b03ac1b882e8a57716dc1dd52b981f2424a95bc079085e211a7c5c25b1df53a5674a85470a9a3a5a74acf8b0a963a5295ac7030e854ace07592b18352033a957c507255b102c39e52ab81d64aa60d580ce9e9f3d3c1ee8f64a54f11041e3489d913a2222952c45509bd4a8e7e987208b2715ac2c952a1a51a033c03e8342a53f1adc94ec7651121472e8e583b6a53734bc0a78d16a53342f426f5119865e1cca369c0e71a590c4e21383d522320eea186c30d0da60c4a94bc27504bd1f1e31587c6a52b00e40434e2d87c60f7471647cd8fd21f32871c14921c54a4e0cf80f902b14a4615a82e8a51f43bc225528d80fe0aec067528b8ca6191a944c2bf04814a1e07880f91a314a163ab876ea1c703c40ba819f02b2438c09c5101a202097a941c279250307c412f527f8b3a088293ec055006949ee2bf92798e321bc293bc0bb01721d3c352527585c21984939c091053949c635882d8a4df06b40848144a48f10e492346719072229c41b885d0cce18bc179c6cf0e810bae17980b905d5149e29386710e8149b62878099032949ae935926d14be17fc5c8526d8c1217ec52b526b974629743018b8ea4d3499428e881b1f86) (ReplayFast.packedGroup 6 0x16c02b90f307aa3dec7148559132543ce7c28e2b0ab2052c7494f9d818602d402d81e103ce05b40c38365212e35c27a1d1db21e6373a782c05b00b23c141f18f029b9f3b5c1f18ed487cf0f9c1f183e51f390f9e7c983e71f2d16462c889538bc647722c8cf4300b6372c1f283e307ba037c4a9805b00ae360c6e78dcd0ab236440a58dd11b761cb402c8da911b2134c45483a5118a233437f871f111622244258825259612642c8845b08ba00f40f6928521d13d0e1ea83d91bb6178c7a190fca6c3093c47950fd879e0f5487e8dc4a3bb232403288f2a1fb43f46a28da4a1fb01646d590f3849a23ca7a1c3d707b20f542f180571bb236f46eb872d0ab2364c06d8ee900b236ac6de80571b0a231445488d9076a124c24b83b10e3e22240f981f5055e37748319360845705c411541f5833602c43c587b320ee066c11d830702660cdc1b281cc83e707d40f987dc9e5b1c7c751c7dd1111178e2a285e29203200c85190031002002409c45b98aea168a2dac0fd0e7904b631286230aea169a07ec0c5016a1b0c312865f05d903ee15387850f164d643ab90770b7216d407d80fd04661f7409688890e3e23622f1cf2d21e6179c4b18f4307ae43f42f1489f80b23c34153824d00ae38ec06180b502963a8c0f081e702da061c1b2889f1ae9178e7a183d7079e43cc2f189630ec201640128f831202476e2ce91dc9203240476d824d1e193d0e3b08f4312c6016c7c950f38bc6258c02d91db26e20f9c1f08f930ec2016c8798f76a6e3016c7cb51db92c60f3c1ec91db1f0d4d863a788daa3b70f5c3b085e321e60f644b18fa88bc7258c8ed85e325730f646ed45e392c6016c6e545df8bc61b942ef51db92c6016c6e58963079e0f5c6e292b923b64d846d251db8bce01646d5824d0ec2476a9b2c0c3016a079a95cc0591b56179c3b0859d1b4a09348edc90121fb406439250419eae39261e78f4c9c7b009c00b90fc9a8b16749b0422b80e600e4043877d0ef21dc43cd884700ce08ac09b498f931e39240ba8d4e931f05e40b78d4492c7258c1ee83e507c60f543b080c70186016c02b84d51c7a38cc6e6853b029248dc46c88c511861d9e39287672025258e1ee83e507c60f542228761018602d402d896303c2062426a8d0713171cf4909898a92c70f8c1ea8761018e030c02d84d51a0e38f44c7853b12c641024c9c14b1d21264602d80571bda05246c8498b8cb226444c9898b0ad64cac39251d79156211a8e6c6fb0e81453612688b49f37100c3224f438982130c46c4f2d8ec21352773c6610132108275ac5ab0c453a1e3b084d69c8b1c54743495f86f60fc24acc19f2571253606180231fae05aa467c4ff0e79230632c88bd88fa46d245cc893037222b642285508ec3030c05a88cf117a22e4722876103ce0f54396805b00b23bc47968959116a18649b093648ec3230445e8e450e4e1cb402c80570ec20bf41954761818622e405a81e7117a391439688cf00b6016402b88ad12be25347428e731bd63a2c21380df025e04cc8818e8f055e1d8495d4e459c8a246a759c013000a475a722c0c3117202d446081e7119e016c02b83e507aa38dc0a58e9e932319643298990918322f446788c10de6258c8a684ce91d71c3c39848b991d622e2705c03f00d20e743f9876e92ef15a42c6496787ba38a24b1c65912b1254e02d83d507ba370a475c8bd11d61cb4467895312360f541ee805b00ae38747a48149090236ea4a9c4cf117904b6097812d210123fe1ea83dd1e91239647288ff11e5253e8ed808691df1c4c196873091d7233c48d88eb07aa016c02b83e500ca3d0c71b48eb919e1cc447583d526f122f602b8953117a253c82788ef0e5e23044a688eb12c604cc72048ef91de253c82788bd12a6233c02c8057118225344b388e51d6a382a4b3c8ef129e254c02c8017004a4dfc110897712ce3adc1b882551dd525de126824f12ee0dc476148ef917a23ba4a7c94f12a60cbc9be494f917a254c38988ef0e5e230406180b503ce031400b802512ce09341278977044218644af82f11d0522f64a988cf1c7a3914475872f129e413c1b688bc929f030c05a805b00b2005c01281e707aa263c78288b512b2093430c894e917b016c02c83d5131e3c144ac9039117938f602d83d51f35263e02d805707aa38cc0a58e9a92b3232422288d291ff1864477844511fd08c6874876d0462211a4a7c2211dad239630a861911ca253c2228959045a263a6fac4911be9388e1bb91cc9303016c02c89719d660954773496592ca128425a896292cb2594251897091cb18549b848cf9172030c46780b503ce23944a98ea300ae052c71d497780ae37fc0a58e7092cf016402b8e0b029639e2467c8e500b2233c4a98f0c919f233c4a9c95312ce25c4261896292cf12b4258896492a7232446084a91189253e4a9822d130123ae06380c312cd233e4a788cf11ca015c71d832d018e030c00b80250a8223ac387824f049a1cbc7a08edb06e208847518615029622f2467c8e51f4e015c4bb8e3c917b22d446788bc92ef25dc0a788c9095223024bbc8c511e201944b1494f91ca391402b805b00b23dac7ad8e231df2124439987110e2625dc4a7822d11e1391606380c31c894dfe06380c300ae4df40a78e451c454df606380c31ed6391639989678e1e1502472c8e51c8a))) (q (q (ReplayFast.packedGroup 6 0x54406d805b016a016402b801707ba0f8c1f28ca90612328470e8e071a7a38a47198e370136104c396840d04e616d47178e151b6601e421290b1049e1db43ba88470fb206ec16a4309804605b4061805f07ba32a40b5817900b601641848d591dfe105402d80590a02333439e43098336017c07880c302da008c1ee83e5195205ac1f1817902a2036c01d805b1b6a35946b98c871ae21cb428085b51abe36cc85888710eda1dbc18583090f2e0cfc43d8d5b00ee45746c2884708b60fac2b9837c9b87140420e4db59b6a02d400b809b0cc2030c011816b0a02016c20692cb0e7936d605a801701361984061802302d614049be84169b67016c15382ab067e3c6a654c16f00b632a44c780fb1cbd232602f815100b63d5c6d188c89b57433c8584981a6e2016c4c08da9849a3b026d2c01722a1368e2a589629b0705e46c14d91816a005c145809a9b0b01dc0f887569b07035404344e589ca462a6b6c50703c1262e283918a89271684117c6eb091107d624784a9095e1d844c141f38d863f8a0c4d29d0d69017e0fa81f307ba08bc02f818900b6372c965849292df052c85980668927008c00b8e35024d07d60fa81f307ba017c24941f583e60f841ee822f00b63e5c0fa8188851b0a0404441f3845e017c0c481f300b6015c7a48dc319f638a40d18f7701be10a41f28f7d0e5a25bc4c58e910ab61cf4146805b00b23bfc07e8f35049e0a9c6b686591d6a08d2146c05b00b23bfc01281f103da3c8c767828d10d135b602d80591dfe0a9c3de907710024b140398f231ada0a3c835498b80b63d247be872d1b8614440dc84d308fe15824b7c05b1eee0f947be872d09a925962ba85a091e32244392422f845e01941ea83cf03e6017c02b8e2b092a23c2249c05b208108be0f9805f079e0f5411783b3892a2312117c0571c55017e0c48023002e41944b2896f25720624249872d03e625944b7822f131612540d1850708661ae424f80590b6a0ecc696840d1b5636d46ea807906f6017a1d9c6b90866141c4c581a30e5a16d41d98db49317015c6c2422f92de07cc4b2843309261ae40c4805707b2376c6c281a3131634b407dc41322b1017e153824f01ba0f649c0880100be428c07d83bd001e08bc84a498b8d721cb41d98db501fa1cf423e8ff68767034c01c80591b56005c012824f054e0ecc44d8da504e6167410f496f87aa25923afc75f0899259624986b90726062424f81f300b625946e583e51ba21cb44b78545088a3fdc23e898a92df016c1f28dd11b661cb402b8d83034610a406f80591b5225bc400878d0f7a20646c8844d0d5618926c8c59d1b4609340f6888f046636441838dc986da0cca6d9c05900b636a415382af1b66374c1b586c10bc525be02d807300f234a42068dc892cb43f40c448b18cd616ea457c66b256908ae0a580db0455124e0c4805b0926120444fcdbb07aa36f2249c49321e514a63d0883b0a51124e0c4805b08fa124c9bb8dba8927005c0c4847d0a1e008c1ea81291b79120e37f8722845703e41154189892607cc02d802526f2227c0c488af1e0a0f9c2418f931d360f742a58f431ef1120e02d805712ca0f7c1f18f771c62120c247896e915f0f5c486805900ae00941e783d51f063c3471d91db092a3b6c12688f08313030c05a818903c1227e01180170a121414091449383e6124c9bc805b00ae227c78288af07c638c479c848f26fd22be02d83e71e0a144402b80251f263cec71983dd0852093c1538f7923b6373c2ae8f9d1d36152c458888e913f144402c8057004a24341e783d707aa3e0c7868e3b1e82476c4578edb0aba227a457c43303461254457938181ba093c153884721261db40018066a6ff093c478537d8d721cf2249c49326f3016c9bc8dcd07c6372a9bcc3d707aa375a249c49326e7016c76bced707ae0f547b24ed79eb20f8c7ab449389263b5a965cd05229b0f7467d4ed78e7a0dac4a9c6590bc524361eb83d507b23ea22c8c66105dd07ce062895303e63b5c1ea83cf07ae35d428385911eca15948c58fe28b233b5c2c881f312193e460f890ea9aeb1ae467f490d87ae0f641e783d500b2015c0128fa91e1a34347c18e3b1e821cf48ed80dd049e3b6c01e8661082a35d4140890d07653b5e2c8895303e6016c02b802507ce3c1476b83df07c63ddc71891db029e453476a4ed79e0a016c1f380c500ae00947ac8e331f26341c1ee80df1ef2141c8ed85651dae00f439e86591fc63cec9578661082a0a9c7c88d71084a4b2a84ec2ab2139469612691a4a6e30b141278980a5970a0444d890d916e04c448651dd913a42fa7c4c65b0e790ece15381ed0502226c04483b30efa1ef411a49938e1e1cba35cc027002e1bdc37a83ac8bc7031405a82f08927008c00b86f7024d07d6396865d0cb218920f9c95300b6015c0f983dd079e3e54718855926e63a620f9c59100b607cc87e88ff1e9907ce2c889530bc647742ac93710aaa264c24f93770dee132c24088c50e7a236437f88a901b6016c02c805725963ddc7158f0107b20ed41d884931f0e1c7c44888890eca07cc0fa82af054e3e2435c86bd11a54b2e37f83d507ca1c7c445888910962094965858d0cba23329b8c05b21fa4a1674883d51d2547768ee83d521fa3e128eec05b1ef643f62409376a1e7009c00b92130759264e011801720ca) (ReplayFast.packedGroup 6 0x1d8446c43eb801e0f541eb83cf1f060164786890d07b2017c08a80c701860fac24a84971f4e1c7c29d8893246e211471e8edb049a153c47943eb80be052446241f38a0e159208dc1f30e79018602f8061001e015c1ea8e0c80c3018403188b480c3003c1ec83d500b6016403090411dea3da48748d451d91018600783d907aa3da4030811b0d72102c1bec4090e79046e02f800f07aa015c70f80f100b23bd49b9876f0f221db401d8f6100f20dec95f8d851d923c7c71e846b08fa046c0b68d9126d2107210ac1a3092a04e2030c00f07aa3922007c05b00c2003c0e7c8ff1ead003e02d8061001e3d741f28f56801f017c02b805b00c238740a480591de2005c0128f5701be003c3b690e924fe3b1a007c06100ae016c70e800f039e3d5c06f82150ab23d6c0d184290ab633bc1be8f2906de254c39e437d80b60164778824f054e475a10ac06100b6017c02b8e1d02923d5c06f80591de208547ad81a308520df479483eb054e42c48eb876c86fb018402f805700b638740a480f1001e073c7ab82151eb6068c02c8ef119de030c05a836f12a607940b6837d026e0c1c22d847d0e79116e0138017075a2394266437d80c2016c02f803b00ae38740a48f5701be03c402c8ef10f32400c3c88773023643a42358e3d1d8d0856030805b001e073c7ab85e7093e14443b089631306085402d8f2903720dbc4b083690fda1c9210ac05b00c23d5c288896300b24d8477841cf80b63b5c030c00f00b6085403081cf1e760f8c79c41cf80c20df435c805f01f6016c1f381cf0292037401d805b1e0a42c43b7877b1a8a116c6b783e31ae1116e02d8087011205d414682791c9e0cfc75d41cf80b6015c71983e31c6101861be805f001e085401d805b00ae116c6a289810a3605240308e1500ae016c02c8e071a8a37ec0f682a70e5a1ae406180b506da37240ef830702da08cc3dd877b0ae634f420a81ce8ae70a04042451b80be003c10a805b06fa116c6a289810e5a00ec02b851b01be019c3b687970ae64dac70a80f106da4d946e48559060e3cf40d181368ae7016c22d8d450e5a085401d805900ae381c07880df1302019c3b6879700ae016c02c8e0706da37249b283070ab204dc0d18f068a470d1416b451b801e016c10a80591e064dac79c445b842a030c05a805b00b2116c0a480f111520db49b281df0ab205b428d83e51e063ce47ca82a701ba42c40d1876d0f2e1e8c42381390a46056c46381651cc9146e0a4805b00b23c247cb8f3f1f420a9c06f90b10346468222dc05b00ae38c41f28e3686fb016c188805b06121cb426a805b001e0c24965855b0e7a003c1b6800f00b6017c184855b0e5a0df40a488d901e2127c2f3803b022a030c05a81df02da22fc392888908b62094461811b09121e3c22888c50f2e1bfc24c81a3026e0c1c862445b8e4a222c425845b068a22da22dc65f0caa233499088d086fb016c02b89671c61085602d837d042a1ae4965437d86e2254a188c31107ba0f847cb43119eee0f947be430b8cb21642184c30907c60f7c7bb43099ef20f747c9421586e21cf406180b50a1e42820e7d1bf26c9003e02f805b001e3a140e78e81042a0c2c14a805b19621cf420983088617016c65880c5016a005c04d850f03ea3a7c39e86c305d9085602d803b1a9e034c10a830b0efa021a185c21500b6353c06980571bda03c402c8e75022a264401d87710f26019c874811b04a639bc2358e9f1c7a0c2674883dd1d31085602d8d4f131e031405a805b06d60cfc73f90e500b2016c73a81f10556034c12f87cb0efe21b20e7c05f00b6003c02c8e75022a264485882a70eda1f140e782151a9e263c19f92831cfd085602f800f00b6073c0b681151322016473a90b10eea1f64153824f01ba02d400b809b04e60d1c16a41f587ca3a620e7c05b00ae37b407881151322016473a90b10ede1edc3c8877b0076046c2358e9900b2016c73a824f01ba02d4013801707ba0f949428e9f1c7a0eb4737858903da021c10a8d4f04e609d4209809b1cfe0cfc0c7400f80be00ec02d805900ae036c0a8830906fa07d405580ad033638747038e311c2a0f741f183e50a3642c41278e291c6638dc3b6876f0ee61ddc39690830f221edc3d98819039e0c2c235811b001e03d4119831111b10c2e02b805b00b2381c01380171c7a0eb46fd858903da1134168821483eb017c0a880db0076016c02c805708b63c0c7188f3901e242c412782a70eda25bc3cb854510f607d47c988ab0615116e02f815101b600ec02d805900ae0f741f2851b03961ec43b8879300ce26042b990b11c0e3bfc22d8f088ae7016c02b8f351e7e385422dce3d01e211ac08d43eb80b601649b18ef086fb017c02d811506fa0fac22d8cef119223fc2849159239d116e1f5851b07ca0f8c1be830900be054406d845b03360dac0e587b10f36451c43e451b8a8a368a22dc05b00ae32847198e370e5a143c2da43eb86fa017c02d8f5706d6045406280b524da0ba21bec30900be0544459430b833603c40a880db00761db43b787730f2e211c3c887b310f6046c0e5846b0a8a146c743430980be054406d80b500b6016400b816d02f205bc1848f031ade399404d8273061642a41448ed51e4a43a40f682ab22010c2e02d80591e063ce46d990b10eda1f1419f92811e490c2602f817902da)) (q (ReplayFast.packedGroup 6 0x42e45b44f41914a1d0a79fd37b13953cee9bd89c69e732cbc59b8b35165215ac2fd86ff23ed3cde5968a15165249640bd92609e6b28ac1a38b389e530ea410c85a69e4b223485f4f2389a6157278fc1a503bd3c360d280ce9e0f0b141504f05943e0d1c5964f0191164c6248dc00f12353bfe8fa93249dcf48fc2c74edb942e0d1c59246d5903a217c23786d50c693b568fa92249d373a6c74a856b1d9f2cbc1a38a209d6b08841504eb394320d1c5934e9b9d2a18d4430885f109a21d474d83471442285c5138ead8bfa4c8274dcb25166a2cbc2fe84450d753a56512834716653a465ad8b5f14322d645938b4f0cce14740e28eac9d0f12d42508b3c9d0b071c4cc4e81820604a273fc6c90d9a0af430986a89ceb06940f24e6f83f60882732c66f207d375e6ca8dd70a96377a6ecc2bd0d4911b624f8dd90a8e153474a846d1b2d37666ec8f850a923a4a72fc6fb0e022c8a727d31917b22c8a725cb371c7239163018a4a9c7b0cc46794e39966e2ccc5978b39263215ac8fa86349bb311b46ec85491b2538d625b84b9139538c646e8347122d38be06f934c80bf17ac02f48b18e0622c2714c0df221d385e07292709c1b1c14934431381be0c4a441c1a31105226622091ba912f10ac44c43eb81be225a146c65507d5010e021828c8ce3199c3384e098a0e457a703c1a1267d37f628093129bf710d495d4ded81b2021a6f3c2b52565375622990329ba706ac96044e388b2138a6e7c0d92335221607188849b930ab485a4881807222026acc5031ab134fe27f8d3e9193015446448b3884a22ca6dac1b10f21360e0208d829b67143c7734dab8a0e4bb26d4c1a70281368e08493549b2317a49334d75836e440a436c0d310d935ce32892228237170c08d4d718362471a6b7c56d0c6935962db87549ab3059427b4d5182ca353e27a86ef0685262622182bd019d244e4c489110ca2244a4c4c65f0caa26226a4c88d0e4135160ed931c9a7f05944624ca983f209023e8c659127e1f443308907059e239a433d1f11f711f460398077195224fc32d864f0cae241c49d893323f2219c3e882850422239a654cd3f195219844834d3f8ca624ea69ed2df0e02245267ec345120d32a6473807300ee32a465888670fa20a14108865d126532c603c8077244a0d444a44ca9868a24624c8c5ef0422499a4c7c2b3048d260e017801b044126060fc824492e33acc11b496f8dda17824b3c5770ca2168a4b1c6bb253a1c924b0c0dd0ea9254e1b8869e929b10f415e86410d451d567598754921b110c0db874f0a7d23ce0f8933891cb014409448db86922b2a22dc45b1aa2392a46cc505090d182e2fe860a91a70f5418848d18e3215d42ed48cd86860a1c80643e7921a0f9a305c60b0c0e2a82464c2870b3a231e0fd821e918b117c27a48c38de20e1445fc581006922de37d90610e8122ce1bc83f090fb171c9a447c18402408a3dbc971049e36a236bc10920e51ae6329858308021912350ca0914220844510469f81d6077c0f382e905e216d62848f888ae71a7c06686a087d709a414d43b18cd61d0c45187e310ae0c3c36b85bc82371b9436f86eb040a0acc12140fd809e026a061c07501f2067c8404061894e12b42598c4680bf1bf42b4932b0e41005e2db9350801f015c007801700be0f5c1ea8e3a80bf005c030800f0236017c1e783d501860fac07e40c3818602d402b850f03c237ba07ec3cf07620f641ea8057018602d402c80fd1c1237bc71f8d3f1a8a4d940f0872d0b6a37f41b2816d212e385a02fc057002e0184007805f00b200ec1e783d507b205441d885730d72382471f8d3f0e5a16d46c18dab1c2d1ae61d8873b0a022534285805900ae03f47048e3f1a7e379c2048e3d00e6360c0798e390f6e37f22b9c573082603f22b9c3cf07d70ec48ac80fc8767143c0ca43b180ae1ae464f411b801e005c07e850700ae018402f811500760f541ec8e3f0e5a046c6f78ee9002e003c1ec805707aa38fc07e86b9076216d470b43b1802e015c00783d500b24dac704411b8e5a015c02c8e090a0e1ae46a28dfd049a07b408d8e1701ba0a9c39e86590b36186c20a85ab1a7e08d43e0828c81fb015c1e783d51c55005e007805b07d6005c1e783d510fa03f4942855907663e1207ec87d07d6018400783cf07aa0f6400b8f870e5a15cc02c8f0100be05241d883b31e6e3e1407e85550e7921f61f5800f00be052443e43b380be05241d9800e9153142c244487d90fa13523f6c65d092f1bd47e6401787d6018400b872d09aa0fac0308017092e141c39686b9074a462c312449787d6018400b872d09a5005e02f814907d6003c24b8017099621f200bc06107d6125c395800f004e005c3f6487d87661d823f6d18d26d9125e1f588d909a61fb41f5849f001e016c02c88c5074a4db424a8497119a177c30086630e3e224444487651f861d0446d8e450d6a234a438c76b0e811fb61ea800e8f6f1de41bd92be8f33136429d479189de05aa3c7c21b0b4d1dfe280816a8b23097c3e592c48763066c06d80f12162093c153876d0ee21e5c841887b076a0ec48f445738d7233f228dc4690de1046e062811a87d70fac00783d507ae0f3c283890d1aea017c03080c50aca146c08d8f408a370164786814926d5116e0bc816f1a910fae02f8149001e0ecc1f5805f0292) (q (ReplayFast.packedGroup 6 0x2e546bcc2410bbd16562f38d79058a0a841068595072e2d1a6bcc5e70d7611145a34d639e0a3cd47a48e530ce22fe61a38b2a87cf3e9c6cb86f30e7a141c20783e697e71c442ed446d97f219ac5f943e787ce101c00f8381071e099c12e83e908da168411082a1058a3c1474d8eb288db101c1c7838d003e39946ec8267201611b430a8e431d6911b61f384070062007c0948381071e39946ec900b07d2187c2d3828708da02dc0b58e971e0a35e48af8d7b1ac6366c33882d31655366e5bc8b49172e2dac28b83b51f451ca66e086b11b7911b68588f05080e007c0408265004e033c968803102520e041c7838d1cca37641f48d7922be394c98d86f308da366c3948341035a1bc43938e911cf2440a6bdca5d0ce2294a394ce8f02de3972236c6f30e521cb437883411d2211b422d8dd687cf101c018801f02520e041c7838d1cca3764133900b04ba0fa46bd82870b4e390c30f83e69bbb133c39a4d9b9bba366a614c6670cde30a2188c3d9062137766f1854b1bb90f9e74b83e716822e045bf8b8516a617cc83043e79af2133c1f38b3f0ce22d22729ca1d0ce2289a721c6f30e22179437882fd2181378658b89c116c6287c5a98b71171214946ea4d7b880e0e041c7801f04ce0a846bd85a1044135ee203801f04ce08846bd915c98df199c3378c6e9897199c3378c4a9af7101c00f826704421854732825d07d235ec5c28b891702489442e88a5115d35ee203801f04ce088430a8031067e04a47328dd920160fa46bc915f1af636e65a8867116b535ee01880270102468405b8e87099e05046bd8de11c863e7c7358fb3092a438a6b1cf471ca6358c6dc851702ea28728d0c2652309457e333866f172d35e65d28a2b17362d3433284451af205f46ee515d8c2a42c67328dd91d2f2e745d08b9516ee2e0c5a3866b0a2e11147d64e658de61c3c3a8843d080e0e341c791a09b2f3e9c805825d07d242046cb843d21fa141c20486c90d8a0a1c74b90b11cc93cee38f8455237539962f3915d23ae457c30984cd1e762d7c5a98b57167639945a74f3ba0c62dc45c48b63170e2d045c084a30a4a3cea8afd1d71d66457c8f48b73172642d45c851e98ad618d479a834710ca287441c91db88aa4c428ebcb2b164e2cb459b90b5167145765ac8b7717062e7c5d090b588aa4c4437d90b4a16309748d693290dca1c5c96885a70662457474a8f0521620d1c50e8a091436288c5098513045a3be2858ca1502e642c274bc5e7019602ec0f2843d201609741f486170c32471c74b4e9d88de12641e5854e9d2f3acc8eb8e971db641845b98b9314422dfc5b28b8b0a2e07141da8e9ca3af2cac5998b2f165a2c9459c8b310a2e0e5c3378f8ea38f1c3c8d650fd887a0fe406580bb018e42048ac90fd03be1582830c56b20c24c8287ec6c9210207948e390fca39f3f0c85c51c785121084918801b0759392e5108a091c9647b281ed03d08dd43f614484212102099c805808107d200d41d4805304ca09748ab873d0d8a1b7436f85e70c4217941b18317064e43f28acd2072359418e71a911f20c62d2c5b68e651731418e37d871f20c6222c337883316ce3ee45ba511f96fa28ac5b7910f174d3cee33788b69d2f2ddc5128b83171a2e845a38517038a0e5c74b4e7f8a2e4772725c6fb22b1365e7d390810102101c013838f0702392c14482e5050e44448ef85a71cfe1ce479d84070062007c0948381004e09741f4835f06b24c6c6cb4f3b880e0e341c791a107020a1c2d382e50062007c094802704ca097404083e91d660cec8ce86f10e22447c36285e70e524c6c79d51a18e1e466a73fc40707020a242104e4b9f4e101c1c7838d1c961bd43648e7f0e96466a725c2671f4e101c00f82211c95466e19d86f0a2bb3c148cd8b2b166e4b1c5944e4b87d23e9c8408407004e0e341c783810062007c094826722ba0a84207808104ca024406791a11c95365e74a8d9722be0d1c50e8a291456284c50c91bf88da11545ec91bba0764c426cbcb2b142a2cb459c90b10a2e05cc0bb8d96a3434c6c2b04e4b8542024498d8e4aa3370d1c50e8a29258e286a8c6cb7717062e7c9638b689c970cec1af83590662392a8a8c0e521f5392e759825d1c96466c8a886f10df2457c236918d0ad618d41a38861145228244469256a31b2dcc5c9918d1441466e5bb8b8314b62e345cf8ba10a2e180c8ee518d838a145c745515f868e287a725cb2f165a11b4725515da2ae103c150935b0d99456681d9256a1fb3acc79dcf3b21fa15ac31a8edb10c221349904dd788da375a8a8c4cd068e287c5108a1714323a1c1cb8cfea28f28645a98b5d169e443e0e292c6a0b72dc44e08e83822e416a73cc1c508da4dec73c8e83049e268a881d37b136d440600f8220a1fb4dec4e150b1a1622c9a879d1ed216b40ec39050a184ba3a5475990b1068e28748508a20a1632cac59790a1a3da425e2b5922b106d420613282e320e6101c013838d071e0e0484084210e721b24366833b06a21bc42e2911ea1030b8c839808101224612839c43d0d91419615d9334a02f405c3925061a47e18d2820c89d0e4516ee1da85baa07f15b43378636a067199c2fd88b6a0474c6438f8ff78dfe2dba7f1c39720253e9e19f85011f3b13d47c9c6e10e793de633390629eef01542104f49944e0d1c59a4f439742) (ReplayFast.packedGroup 6 0x26428783e910c2219440f883923da055c0c981151b2e11d26cdd2411b2f0e4c6d94d498e0e1d0a095c0990a1e0fa45c68b7716b22e745d09157173e1bec2fd812b02ae43ca095c193022a04ac4e34bf98daa09741f48e651b2e366c1ad8e6b17f23a445aa8b5b16ba35245884e9181323a4422a903b16323d045bf503b8a1e15ac31a8861111a207c9068b85162e17ec38087209d23115404c850f172215ac31a886110ca207c41c91ed02ae064c08a8475072e2d2a735cb7316f62de458a8d498ad617ec3808d490c69366e04c850f087a40ea6cbc6d51cca02645c68b7716b22e745cf84550bf642c41ad8b1d0e021c8479d8d968dab0264287825d07d2425c6ec90b10daa2d542b5863510c221346d986c50726179c98f46d58a1e455c1f48e6b1b661b142ae83930bce127c36a8d9b11164c645c89061169539ae287915701320fa486084551cd63a447928b7f0ad618d4432883923da055c0c9811502562702748c50f17262e242b586351d222182735cb91174e39ac5c350c18a1e455c1f48b7316f62dc45be856b096e1bec31a8861217b223492b8a52a16310f420383811b65425e8ac903b867e101c0c98fb38062007c0934fa38e46222c40e883308e247b408a815703253e7e06384069e8f0e3c2034f41896e2f6479dc50f111620749064f398a1e48c2792c4550a1e476c41a8e91903e483273cc839114e1d026ecc9c7168e019452d4d9797062fe67e686dd0ea10f9e283915683871c542f241bd9f4e09741f48d9707ce358c37a8717037a3f345a88dd916b106f60e181bc929b1bec25b91f123b5070e37a8e91129a3f340e1467394460d1c598452797f228720e1ce79244a1bec430888d103e149c2ba86730ce211545a084bb038519ce5b88b3f096e181c98c4527a44a218444686730ce2149c5c0467396e22dd425b86729cf32df45158b8908aa12dc74b86350d9e2d343038e78929b1bd47e6894c9d232e7c7488fcd170d06f637a8ba3173a289c7e681bc9e0f17c441b8eff9e4a228a339c5f12649149e381866f1e0e40fa0e1c71f08de179c1c985a0837b2e945c28b790df612dc28b91db08aa20d441c8833111a207c4538841263211bc8e685270aa2153c1ed8673037a070c87d4de3911a35e62f39318835b06b4084816a929b2e8437d8b77173a2e0c28b87e7168d1c5e6bc83511d363acc37a8fcd06a2099c132900b04ba0fa47a48eff143a287c25b894d0e2e286c5098fb920762f624a6d00b04ba0fa44a6835b14262f64445885f261e18d46f18a22929b1bd412e83e90cc610f44a68633080e15d4430838d111a1bc45ec82fd14253bfe1a38b2d165612dc74b930f0c6618d459886631bc7159c6f14e9788aa2184432881f10723a5a6f1c7150bca0d6c1204d6387ce365c7d383e91ac6378a75ac5fb0d6d3a6e5148347166d378e12e8de29ca710f43524de39bc63a6c5af8b5b16ba394c5aa4e9b9d363ad477f92250cce1bec783c85d1e813bfe5c985fb1b353ad65bd8ba708aa4894432883909ba14945b64e9b96f22e945c784550ad618d4432883909ba14945b54de397422e7c5c68b9d16ee28945ac86fb0bf611546f18e798e3e222c40e88331d2d378e2528b688da3378c3688b511bb337645af46d18da22dfc5c48b87170a394e2fd92250df635266a488608da339e474884b71d361b447298a2a9d372dcc3388b928da315ac2fd863510c22194446881f10724c6438f8b7d0da23a5e8f6817708e13a465bd8671174d39e65bc8ba5171e39ae84b91da9bc72e845cf8b8d173a2ddc5c18b590df612dc2fd8f3a9ac7378c283873d0dba0d7c3a8843d080e358c1c0809103d1397625b8bd89bc735e41a8825d07d23c147598de3264e38d479c8347144e28a45108a230bf63bfc9874de386be10f43a584071ac60e341c783810122466c6dcc739084135e61a88e949ac7101c013928c88e718542ba8bf287cf3e9c73286f31b2e0fa439e850707ce11ca4b2c61512c911ce6b18e9487cf1bcc39e84090a0e0f9c21e8fa71cca365c133826520160fa42ca8d7908e636e26ebd33323b5370642f863790ea1ad2239c25d1b82457c31b85e708e6378a31bc25d0b4223bc2b3863710ba22943a192b50e0e2c6a239d15f1bae2d045c08b85143e2dc42b6903f08aa2184432885f103e215c41c88751162138435a83d102ee0f2c2394dd7a2be375c912867110be2cfc43a8e43888a1ad26ebcb791bae2e5a6e0cba516fa28ac5c48b5f1736298422a8665261e17d4430886510be207c41c887509c2137435a81770a8e11c26dccb83173a2e845ac8b77172a145c8ed90bd106d35e630a8d78906f1c0c33587408b2b1bcc39e840f0a0e39941338265201609741f485951b7220dc6bcc8ef1af120de41b915f0c66219441c8dc11bc72d446eccb5b0ce22d4a6e0cdc116822e045bf85ed20c137066e091db16e62dd42f48b78906f2e945c98b9b0bd220da6ebd1db266640fa6dcc5e71b3636e45a08b7f20c22d4a6dccdb91b8337043388b7320c22cfa6e0cb4920c22e3a6cdcb9316be41845a64d7b9b221adc12585bc906f2e945c98b9b0cca4c3c430885f109a21d46c886b7041a3c1a2cac3e9201609941338e650de61cf4283840f171a2e0c5ce8ba116b22ddc22a8517262220d441b8839109a1d94453859511de2c7438387410cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b34792c34516713a5e1718d9b837a04ac98646d59b36149c1f481bd1d2e2dec5c3845523b6145c41a8833103e210471a86d49d2f1bec29383e9037a04ac04c829f041a3e8c7928b7f1d2e29527d1cb7314a63a5e2b592e89c97180c5294d9b84ca149c5158b9316fa2e9c5c48455013229843018d9a84cb392c1328f369c9705b40de4de384ba473a6bcc78f1e02101a432c50710ca15841b7907291b7039c04d4865880e007c28391df266e026a132c16d0a4e0fa46f181bd04ca15ac1a488db159a21947d3862f1af22b12132cde302da06f41a48fa311b62b0c204861920c2259486c82649bc705b40de8de306922b3455c83970c0212ec725486586922afc4328e971072127c8df91e98a0e15728e7c15705ea0d0a6f1c16d0a4e06f41f4834915862b3437a878f0e7a101c283843d237e2b043628835096e378a8dfcabf23b62b028ddc4951a61149e32c8526a3432aec1a48a189ca7394c428518d8a3a1d02850c349144523761a48a208a4f1404918850111ba19c41a8852721423a5428092090cc619c499483e914422844511856b0c5e218442689911411428685088dca16f15a437e90b691bb463446e85010ce228622ddc56d0cde16ea8cdc5a90b460ea490c518d8a4e237479f50d9a1b21b3274ec8451056208c38284530a3a3a728aec2fd0e320caa7cec4cf0e5d2376280923111b913c627886f09cbb3e9c3178a231af3198c30b86c491bb23747ce85010ce214048ab8a2891bb3e7428088dd0ce22892498c345166523767ce850107f6149c498915d0aba158424f892d1cba02041f488dd142a35e40ea82dea2bb14043388e5d0a020fec04083e911ba285450f873d096e1b8427a816705be35e62b58d790d9a179c350858e9cbb24b451049319f3a14041fd852707d224c46a78e5d0aba127c6bc910f228f0d1455c4e5d868a2b3472e8ac11112473c55e4d4f868a2b0a498c931068a353a6bcc56b1092213c429889123de18bc12e86631aa21b146bc8a2a9a9f0bf44828acd142205946a88abd04ba0aec1ac91ef2542217481688a521722b02498c2fd0a02353c510893102ca354415d835904e24a8400e911f811e4bda7cec5271e6e3e742808fa30ad614041fd83e906923a0439e86e109ea059c88f862f10c221348878ab8a23f020448282df2101397655a8e5d1581443e3009320a117422c56651038e1e1d4287eca11068a2852850c52706a23a026a3c6fd1a8d420633186c8a0c7198c6a44d518a063542830c6190d89416e3098de10bbe1b2c4689066a077129425b8c588f1f00cc00f878e9e03033405d8f009f4f15b4337862e9f47455c46d4f9d86922b0a740c3471d013cfe1a48aba9e6f0d245634f05868a2b1a780c2e920e53a061a48ab68f1f0e3c1c0878e9ccb17ac9924e53904611da725d2351e0137862ba86130b45358e27e873c9a9f119c0b484f49a8f17ac3904a5b8c2e2fca49dcb8d0c06296a496c5030ce305947ce45278a0204ac6a881bc84cb10f435441bd82560fa4132900b125a149c49d8507081e102414e81bd01960d641af8407071e16842f386130c321b046a741bd8256099449685271276141c207829d053e086410b82dd05ca1bd46cb808107d219c40de81e507f21b1401a86190b320c141a18c5b1d02042437886f91ac60d8c18d8d469ac71bc437c835b0662351e6a391031e7e358c82d8a1e9ac74dec4df8999221e26f26a7c4cd1a8e3e8c8eb90631bc124ee9188526837b020421e82c30379149e0958265125a365c0408527081e0a7414f82dd130624ec6a080cb035e101c80791009a8305ac8c4493b86be19c40b591ad0dd20d0a293c12b04ca24b429385610e7a06a437183430b2a077a293c12b04ca24b475982651a82032c2038031003e04a41c0835f22ae04ac49683e903520d64782893b223e3a6c2938347237e284a6a0c12b1a82352e91083429a83455c0958265125a055c0b58031080e45646a08eb29a8f2d448a38b269a830fa47828e351276447c74d8527068e392a49dcf37167124b6171829b053a41cc207914f080e1b8c01883430da306bc0b542658a0248c4040812b07f614046a7826502ce38c4338d111037a0b0c36442658a020fec040873d05c649d4370829b053a13d404b8167069a4d7c06741bda22249cc067412b9f4e04ac6b184971f4e06f41f486d104ca19c238bc40f0e7909961328fa71cca1c5a368c92d067e06f43688d40925b0fa40de8fa721020d44338c929127624b449f8671129135061328fa721fa101c1c7838120c11b4603a8073081e351c6a581e31a82152c49642659f4e09940de807507d242822cac0b7207509967d383e904ba42041a886d104ca394c2ca50f38e221792871c60d0bee2a727d1cfa3166543062fd860116913f664e68fd9164542c626084c513b5425e0658362a0c3169c1458420a07705ac05d8031080d314e28e8c529f472e0c51281c523193e7e28583a7241d3d06081812092d311142a9400f801e25a2096c12d0b513a46419921a9b3712dc79d8724837b06f47d3812a9b2f009c7cf4bf988aa3e8a36ac55108e206e408a926c88eb0ce465c412b9e7209741f486d517f204ac6cb8e911e8211d45aa8b5b16be366c5ae4f418c6a15ac5c99225171d3a465b98b7b16f22df46cdc5fb1b3539ae42988729b2f143c8ab447588aa) (ReplayFast.packedGroup 6 0x1fd63a987f50739378632b8de0a033406439152798dea15d493c52d788aa4b5a904c4b724110ec638383b0a6c7049c9414fb195763ea61a28b269d5338d42608b3a988f10ec2a04c1f9f523aa42a58fb084170094105826b019d018660f8e35258227b40308c40983f311c9048c1e988f30dc62384af18014d8603e802b1e014d7e4828c5d868a245a60fcc1f094631725e2c6fb0e021bf45e2535b9742145c5bb535596f612ac5b05351887610f4881534d868a2ad2992cb69138e2c74992934188b240a299fd2f7170e2db425689caa6771c0437f8b12a6730d145925337957a4cae1a28b28a64b2ddc2898b68a6032dac5bc89c926022c7a98dd31b137212b459e531b898612a44de5313a61e2df42898b6e9f5b199c7d6930f8a3a145c5b052fb94960d1451d52f7a5824a8a976d2cb25d33de47d152cb95920d1459a5283a50606a40c752c7a58e181c3048a4ca58f29743068b48a583131495fc4ab0982275295dd285006a4ae60b08f00a5474a8c959c4b3098e3022951c9d9095e27c294ec0bb0a754a161818305006946ce03e91b2a507063c0c980e703cd4a061ff8034a4e7199c8e64e918a263a447dc418983124c62938c66f256949b626284c113b949a632e9156a4af14745ee523f8cae455a917c525239948ae94f90bea44719ac2f886b48bc317842ee921b88820f0290cc6572461485e7fe821a89c3055c270520f8a06064c0c783fb23cd483608a91fd8372063a8fac6f50cba3f5a461c0350606230a8acc82910692f1e37d8701178d43f632e91b6a143012c04d50658bce168279bc65922ad289679b8a2498a7145c6295061a052272a82dd1f1166d415e38c903f8b021bc27d3c5250a2e317279fd0a115893c96566834914553c061a182bb04e13a5e3008a6a825704ac740c659236d31662928c589ccb260c6a04de3842229826bccfd30e3d2bf632b85750c26168250cc21114a9219638c88c284cb13fc22f81bd80aa0144244412b84ca2d6432c812b0de63f5c1328a19037a3cfa2cac65720c1149e37982fd0e261bc2095c2650a4e0fa4095835110ca1bd432b873d0a0e2bf45a88b5f16a616545ab48658cb204ac1a882650a4e0fa45ae8b5f16aa35e44328abb16a62cec260860123e935e632c8e96969f196c8fe4afd8cae402c2ba861320b6168421e83a1080d165628b859490cf1b1418586ca909b4a8c98f478f8956219a095c265164e04ac1328afd1c7104ae3c7826502562d5424bc657092d04ae1328b5d16be1bec293878f0ad619642838561109a04ac6f1484d8cb21bec06680bb20e604ac174478f84ca2d742938b5107d22d4c3c7932916ae21346bc8b54909b351c44588331f722d3a3c7c52704ca2d445a9900b07d22d7c28b8e650cae21343c78407087a416c2ca8b569ccb09945af8b5d0df62c9c5aa856b025638e61a28aba8257099432d81bd0256026414f8a4f041a4ba22cacfa720ea3ce2132c26515fa16546ebc351126324c4563459584ca0d442ca4d9b8cb20f9a2cac5270b2a099432c850715fa38e26cbd31f25f621422cac2650a4e16541a88d7995fa195c6bc459584ca196457e83510b2a1bcc7eb8bf99d0243f22cac26506a2149c1328bf90ad62bf432c93291b2e02041f48d9b080e0e042ca86630d1e18bc7408861111a0d7c0678e5d1d36287c25b8dd69cbb143c82b4dd79d36399433945958a4e101c019826515fa19646cb80810ea20d741af86e90dba033c1388fd70b2a0d0a6cdc26515fa19647804afd8cb2149c6cb808115fa366c1af915922212fe699483e916fe2e445b98b8b096e1bf44338b64929b0a241a142658cb2099236ac2410bc9099636a894d0de609947eb8a24929b099436a894d17f2375a71cc5611e02378a6ebca25158e35144984bf98a4e1b544a68ba116ee2e7c1f486fb0a0e06f42ae849f01322fe24a6c6d50a4e0fa45d08b77173e25345c146d58daa09942938e391cba0f9c6eb4e5d8f1e101c21e90609baf1bcc7eb83e9144215ac50f8a2b143a375c72e4e398daa1bcc39e8afd8a1e06f2432cd4510c91b5636a8497207e1b54132852720160fa428385610aba127c6f180cd017610f48398afd1452076c1744afd9e4a2bf49064de39b2e020420391df003e039c9a0933b01361b8c832834295fb1bec36486c50bce4c64445873d1066217c6f186e30dba1b7c8f68157068609743e0836f1c7247bc2f2834515f9483655f8a1d03b647de1a28b2a9e4b2b3451581db1e4942d61c08e44a07f04ac0de8db301320e0414f8e4580aa0eb236ac2650a4e0fa436a86f51c8a1e3c203843d0e7a1b1428785e71456287451490b5143d378e2b684551066217c43f91ed1bc640fa8edc25d0685473e8e78b2c9e7319bc38187409c8b1b54426cf3903791b5629386d5109a39128ebc87f242d392e391888b1096443c56e484d909a0fa47258b7b170e476c28b88390696229c8228b209c970fa48eb8e4b129a2b048fb91f5241312945b151f78c062952725cb71157e12dc72591f58ad64c64445884b10be163c13d91eea3af1bec1f48b7316fe476c28b90b51072179c453922f0d8921365c98ba71712475c41a884d221e2d328ebcb7d07d23ee45b74e458daa149c1f48fa3237e47d459791d71c8a2cda8fad1cf129a47c61a28acaa39f0d1456051bf965643661a28abe9f47)) (q (ReplayFast.packedGroup 6 0x1c9c8f840c3a0523ec459b872701860d6c25b8ab726762ca4595878f07d2143c8c186590dc6083c0ab900d0662292c1088cb8841f144c9be881e81870d6c25b8ab716662cd499d8b29165617ec22985130f1e3ed438f83ed07de09ec109820f04fe222c44888891066217c3b2882509be3e3c35d849b0cd2111c06150299f622cdc81484b706b62ccc59a933b165215ac2fd84530e3e3f4e445887f05ea3f4a59bc727166d40a68c186e31fa70594281853726c23b8480683431e021f041af801d0412447c1054fb58e3e3dce7e992e298e740a4412888897fb1c345fe4bdd896e1c8c445881d24ca11c422a8bdc98df1c4430b873097fb04cc8ac84de977b14340b2845f274613e47cf93b68e4f47d43938b7f0e4e2e0c6378bbd06a20d2c393850f1e6e2e245b88ac116c62e147b985250cce09ec5fe8c729ee72d8c5c28f730a4a42b452a4f438e0a116429292990e893b8601792b89cd70f2c24e4e01810243e2639cb1717124dac5c24c6f82ca1c9c5de835118aa4ecc37586ef20564d841a18f01069e0d3412e87c1004a033c1fd8d590a22110c21f90f318de39ac5c44c71865e23aa637cc6f18e231ca5fed0751f1d2ef639391ce907f055c0c7482b896a4d723b0c2110bfe4b8c98482768e4f1c9c41f91f50ec22e4c5de8c5316e60d2c5b28b8d1632270c22c90291056229c9b58c55171d2ef68fa872706962ef441f93b30dce1bbc22f846702ca3c04012801d069a0d3c2819393227e049c0dc8733241e127c6ac851124ba1d125f8d26f21aa00bc1828f008ec32ff45f8883f0e4e1d841a593251056229c7a1476197fa2fc441f85390e4e47d477085170ec2143c79b86f31fae0d2c7da92610a1e3cdc7005261a4c2199c564821114b949867b985170e822284451885f10523e3c13d8abd156a4d044d54e018a2e0d2c7b9821d1c0249648568b6b163e04cc4e450ad8cce17fc3a090ad25c549664d18a4902662942770cbfd107e14e439391f526261d843798fd706963b847da821d1c02495e6f18acca27f3c041b6802f27253ed69378143227e40ac06480cb23093b865b78b23026627325f8c83f17fa2ddc5f88c5516f12eee85c9045177531562878f3697e32df4987866718aa22943b28bf1167d2ff6393883f02ca4ecc37586ef08be4d841a18f01004a0d3c3e0825d02ca140c8158f37251a0fec6ac85111fe610fc8798bfd1dc23eb65b48b591dcf498490692589dc3457c735cf8f20ea1d1a5fecba517422b345cd85e90cca09dc7358f8e85e70bcc3184b0b96160d145fe4e7991421d1a721c5171dc120e6169883884ef15ac35b827704fe3b9c7c74bf18bfa390a41cc5ff0d6d1c9e39381570a1e3cdc9b18bf11cf20d1455f88391579315685c8c551dc3199c3a34e79966a3b84595933712621c1486686671cf120e68668839114e42e25dec7050e0e2ef27b9c7050e0e2c4a4f7c5170a3a27ba770c51724ad1c9e41f93630e4e24c45f8830505fa43542878f371dc224c429c80c901961a947d6834515723dcc5644fad966a2c947b9c4451f593b86989853906c60b0c1978f7326012fc641f8fa28e4f4e6c287883f1e020d0c1048f3717e2149c92781a903221bcc0179283003a1c9c9a784151fad1c9e287883f1e020d0c1048f3717e2149c92781a903221bcc9648711005e435480693630a721c9c395873d082a15cc989893127763b825f8d3630a1e4a0c7808033005e11a423d83430f82403441f93630a722fc27c7c56b0c612fc6175931b26263d1476f8f13049a297452582d114752c065f8834516011ee633787b89dc33e3c770858b1f694eee980915f277319945cd52c9a5923c029b1c165107e4ecc3778f01003a119c22f850326c54ede1ff9284a76b2b3492c8abca76705948f1921107f64ec60db8540a75f10440c8483f86a220fa9d6c21113454ea67cf839f2509210e1cb90c8907f1bcc7eb865906b64ea4965883f068a2afc55c8ab51356111426181c70aa6210c4149377157920fe5928b2b161a2cd44db844509862ca438681330a26116441f849aa6bb11149ae4a7597de2f445f28a75072e11543028d96a7570e5c2fe84551b2d4ea638786f302ca4ea422f8d3f2112478c7cf851107fe1d8494293a2a7530d6c38784cf22314e9e2b6870b0cca4e9611685bca747143c29b93611e020d0c00e8025005e0aec103835f019e117c88f45378a6e0fec27b53a1880e10628acd15909354e7e21d853aa66747b4999862ea23b016c88e539d806611a240fc81f25494e6e8fa9396a733451c59253979a9e2cba5ebc70f22312bde1a28af695d72f5c1a28aea97ab3c041a1802f17a94e561c583c897ab00cc234820695d32ba41a28bd4a727063c0c893918096049a9c7c5a100aa086a254c4a917fe12b44e9521da43a302425389d8a71b02ec2a0538ba05226aa9c4d029136d3f1e7e38722a3e71bfc8f953878c120b4c4b15385888614ea9c1c10d21a929b616882cf14d94dfe8ac8fb8a457199c915537d8726105a9bcc5251062137a90ec4a3097a27c2254c4a90986278a809c4b5243a404a5eecbdd068a2bc240fc835103e43229bbc4590a2640a29b9c39321914dc63338d48a49f493c1a14c718cca31c29b6c8731f861d1a9b5c6670e0e1d029b4c89110b216f29b2c345161947f60ab91fc8f9307bc3ac87c904bd) (q (ReplayFast.packedGroup 6 0xb2c9b0838f0c5a0d14393cb330a6e2cc2316c0c302be160495d80950c5214cc9008f470766014c17c46298ea24c7434d9200871f0e141c782f88b270b2c1a891be8a6f17a43328276804f057c3738469004e0e141c6835d05f3142420c8181011e0bce98e8533019d0b2e06193610a120594780835f06ba00948168537019d09fe37793a881ff143424340c381fe030c8fa8b7e818747d407f8b8d23ea0b2c06182f50dde09fc07f88bf06a242c45b98b9316ca1bec629872308b2222c444883310be21fc7e18fb90c5a18a417940c3a3ea030c165884304fe03fc8588b7316ca1bfc1a8851320822e4a061c0ff23ea164c13f80c305f22e4c62987aa8b2747d407f80c302ca140c5c98b551dce2d9217cd03b095630e2165c0ff273509fe8fa80ff0e4e2e42104d3a9091103fe07f8b8304fe082407f92a284ff0b2c10480ff158209fc5c442cb81fe0d448e742098e4e2e1c07fc727059603fc9368a05098630b207fc2cb0e4e47d45cf8795174203fc9ad889d05f103fe07f82cb127224f4104850d060a0c0c377816509f2164c08f92808f2b0b2c6eb4209859608243ca84b716b11e5607f82fd04120b2c06191f517421e549ad893b113a393a3cac0ff059608240618ba10dde47d40b2850324221444182939311720be23b0c2df06e50b2e07f82cb0dde22fc3ca856b05fa0bd499d8761157e2af455a92c108b2083a3b0c0ff0dde0b2c45f835126260bf43ca933b0e4e1d84960904118e62c8a3b0d33b26aa1b6e1f68a5285971d843ca80ff05fa0b2c55f8abd09562d82165c2cb0ec21e5407f82fd23ee2eec44a42cb81861d843ca856b01fe0bf417a872702da3aa47d88fa305964cec8fb834508aa2ca436d8e9d16491d8607f86ef276603fc3b090890dd21b8c9af8bbc97bb17f45a547958e4e03fc17a82fd0ad61e5437788bf16422db43868b7b0a26116443f882720c122fe1a893b28b271434244840d03250fbe2bf88be879b2284451884b10524b8c1e6859284ff1bec1f740ff81fe1c9c99f40ff81fe2e0c13f80ff15822d8c37f83ee966f0e7c244427f81fe09fa28ad0bb093512662fd8eff24e503fe24c92c101fd13463338b3685f324ec98c40ff8932145407f82f916d21bfc39184d9111220941a5932485f32f7407f851509322af428982f906a22b348198e8115910be628a8bdd157a144c26c84990e4e030c17c84d10a7240cc689918315912f765ee85150932378c37d851720660fb47408a5c9c6b121c0bf92c89bc703fc1a580ff1bc60d445914de3893203fc28a8de31c6a31ce5b789cd1fb211646394e3586a203fa6f1c4d906a24c4a61ac25d10be3e3a5eec51509322f6c17c43ed84220fb25edc5170f5503fe24c80ff098a26ac24c80ff098a0d144db4bbb89564cda07fc0ff12611eae37d90408ed72c9c425875da21e2c9207fc51509321dac1ad83070ad613649898fa30df64cdc22c816d1e8642e40ab88a111463c0443f882903d603fc24d875d0f564a4a3b5c51509321dac44a8b61957a2ad4289845917b22224412938a912b4d9437b933b068a2ca4289845923062cd42fd871f111220949c4476b8a2a136424c816d05f23ec4165933b068a2ca43b590b88f1f1e3c2c745158a2a1264393889510864d541a8931316fa2ddc5b092731d022de25b0cb610dfe42f445148958a2a126406182f917b64c4c1a588950df61dac5dd4bdb89320be40b2834302ca09743938ea90a061bec7d687231116222442f8fc323de414c1f4851109ed225625584b71869145628a8894943349ec82b92ba912b22548df873f093205942818a19157a2aec255925f241a4ed250cc1650a060d1499b8ee7164d225617c8515908646fa24cc795069612641048727112a14540ab8f4316d9145628b834304ba2e7c590856b0a2a3a045d148958f2a1c9c431c351174d1266104872710862dea1e6c3cd0931210e0b286f708be34fc9d9874d259119a625591f285f3082406182f917422b3425b87ef1bc619a23f7c60314c10be60618b5e84272f6c1a28aee84130be43938b870426030c10482fd0dc60bd43778727174e1c9c5cf8b210ad61c1c9d98b7b08aa218c4518e4323062e8a104c79504261c9c061820906961c9c5d3872716422dec28b90451142207471a8843169508265d38b9f0ad605941a187c11e0240349b0816506962c841a1820904ba0d3c281902b04160fec27c8d590dc214448c1851517451e563938a1915951d8606186ef276518c632c84208a33199c3b045158cce4dac83a863081870d4406191f5158647d40618345165d0be639391f517210bde8638448859712dc55f8ac7120e2adc55a84550ad61c045ec888b11262254425881d10fe21143f7910f219211c417b82f9072a0e643ac8015102a1e5408c81c706d215442a985190a2a039422582cb10012cde2fd827694330d1459b48f18d0e1b1240fc83125491e3e42788f08d7709d47c7427784ee21d4425885f25c609ec7c746699ee61c922c8c2a50b21111e07286b1055242ba1f7ca5514320fb63018fb484ff1c9c5c340c386a2030a109c72716b9030e06191ce841f3a8c5ec40c39f62030c107835b2676084c25b8345157e2ad455e8bd90a262f744458893022a20cc42290cd0aa2143c8fe4213896e24c41ad933b0ad60d1455a8abd17b2114c7e9420f8186) (ReplayFast.packedGroup 6 0x14243ca8bd887db0d440fb83ed0d761b6c37d80c30a12208236dc1f706a20fb435d84550fde365c1cb8b4c8d772df437d86da87db2d7c37d83ed149d09de06381f7002a1aec338876b04ee17b23b5c1f7069619c4107876b1646134458f476b8e0211b426887231116212c8878b48841f2de41078b7c8ce32aec3388b5a8d770d4406345ed95f22bec107c5fb1ef1031e49880c70dc6460c7d880c705fa0bd400a85ed0d7615ac1a28abf156a1154380820e8d77031c00a86ef01861d0438e86ba8c5b04cc71045ed9f62031c17e82f50dde005438e80c30bda1d0435d45ed965611542b58b35161a17ec3808f2c818f24c431680c7002a3ec43b580c30bda2afc2848fa30df6208639187958cb2222c44e881d0a224324095937c8ed70d1400a862d1f461bec391876b11151c9e15a83628c5b031c1af82cb26c2030c9af91830cb21b741ae862c818f4b2c0638795002919c62688b5e818f4b2c41880c71c7224c41a28abf04ef115441040c7802a20c45938b330bf6031c06193610a1209dc3318b2b0e4e245c9938b290a2214cc1ad835d24022c3433889b690630054165879525951f7638c85dc8f2b1f743ca8f048fbb2ccc3cac5fb25d1009e22c9026802b00543719183002a009c17e82f50f291ee60b293af09f11e565ae8b9f17462db4590856b08a61c343ee88491d5a2d2a35dc2fd060a1bbc061850902da059490884f90a6202041ff814506c603149428333272600dc04a85591ad23d947108e5b1bda449c9494537865e1cc2013c0c30a120bf418286bb1bae1e540ed853702ca2d645b48ba1163a271c0138b768f2b24c435dc3050d760cf429b46bb8dc6030c8c182fd05ea3ec435d879508aa1ee4410cac9117e2ae23dcc455267222fc96547958ad647dc5788ad115f22b74229870d20f23ab23a0c52f24211aee284915705fa1ba43778165242213e420881910ab2446231bc84b0c6d031e56a8ad927562b4a013c5250ce1005601393610186142400a905b03b607dc35d86590ac206dc2a180c7019a10ec221843f082e107406186590a12076c2b081b723061b748128095011e3fd41d6862100660d2c36a46bb973e416c35d874116da1c1444a866717451d060fb8b7a8df31c1428a87408d77318c6288c8108a622fc619467188a61c340998bfd0936055c413818f103a4c122f6c659018605942f680251e0117b628481650ce20d0c816852d0a624a321e6c60515250bee2fe86670e0a149422c874126da22841e686b710be1aea109c80b1025005606185091e6e3b8400a8213069614dc0ab82fb0bda1be422a8795072e11bc40d883109be14446a24795981e2ebc45c89dc8df330f45db890513d117b66278b0918fe30bc22a83970bfa11bc410884f260e2aba17dc0c3002a084c2848f3705f514de06181db0a124e4a17dc34b0f721e5422a82fb0df21c4429b890f072e365c23785ed103631845e18fc30a4a4112487cc111852225229bc455117e199c44a8adb0a6e303217dc79508aa0d2c26c86f317aa055c17d890f072e365c3028a5c921f30445d889df117314945fe42fb88aa22fc33382fb16791e563ca86f90e22312c44a8ae7117230fa3cac34b09b21bcc5ea81570f2a30fc5dc89eb120b1494411c45917f91ee65af846d88aa1ee445f8b4c8427005410980c30a123cdc57588230df21c44482846d160e2b845798b030bfa0e5c292866b246a39e2236c455121e0e5c2378345103611b497e482395d6115426c86f317aa055c482893915c2208c579493988aa243c1cb846f068a206c9bc8be0921f0d145e7490597f60d1458448238a4a0e5c81e84de8f7330c41cb8d970c0a2aca109c0c30a123cdc00a82131046243c37c87111616241457a87b91129241622a8905072e365c1a285ed17e9243e06185091e6e0054411821309b21bcc5ea81571616243c7a18af4921f13641a28a74920b0d145e848238426115445f88230df21c444828667112a2b6c29b834517bd241657285371209208e1098455117e13643798bd502ae208c33382fb17920d1456d482388aa22fc5728455117e208a482c34517ed22fe1cb85fd1b2d208e1a28bd28427030c2848f3715da084c37c87111046199c44a8ae7117314dc61d48958a4a0bec3a08157114230d41a1482395de14dc626421389b21bcc5ea815704261e5633382fb15ce09dc2fe8bfe85f71c14292845925321d0200ac0c30a123cdc00a81f705f62dda1ccc0bb0a850bee55f8b7916fa146433382770bfa29ea0fbc34d069e210a00ac0c30a123cdc4118795060e0d5c1ac8843112a2bdc2b58345121e2bec5788af90cce1c1422987431142207442f887f08de11c47c78399072a03d40fb82fb00291e563ca80c30a123cdc86c889597ce2f945f18ad50a3229ba411c82306ae0d645748843a6c2030c0b28f01205a009406783fb0a5a3562411cae90f2b3b84061850902ca493c0e993928c5b0e3c29980cf011e4cc22c9c82320210e3e28492050ea1009e1c78351004d0e3e36e870f0e2a460c5cf8acb173214dc5d140278b26416c16580c31dc24d8428486f31e6e2f540ab815f004e1bc41ae85670f2a2b1c55d8905159211541c7862d158a17a43328d9710864cca3cac0c30de64d8477082cb17aa009c1ae86f10a123cdc62e87952595210e1c983e905f11e560af80c30de6)))) (q (q (ReplayFast.packedGroup 6 0x24c637d8fc690e31bec43849178a3a315a487cef7049a3b2a484c713065d2416798824f1df522fe2fb8a4c89a31444268487f81324bd2431c9bf0a4a26f2418c9ef13f614944f844a99d0e12a2413c9fd104b144c4fc48219d7e3b923f7c053024d1ee628491568f2b041408386f08ed71854981474184b6094c772470d8a1e4722314c22d202917b637a815e8ac7119c27a4519856e0bc2268ceff23990fe63a586f085e71bd49b741d3869a46120afc5090e79009e007849f0186142481b8026818f199c80e4027801e127c061850902be0bf49b08ee1004e031c32c91830aca157436e81d903a60fe40c083431e021f0413580251fe6050436492bd0655031e498800f093e057c013835b018e13442b182f30a322b8a179c4af05e5146656d8add0933149424c44d184122dac2578b488413134424e40c7801e057c063849f05fa245c82d40c79262003c10480c71f6108260af835b068a2ce452585191669009e17e816506863c04104826b108500560138015097a129c60943f9883a477c1fc8ff88ac7406c572449d969a131c4e6415f82be0b2c007440b898e2cea17dc4bb098e278a179c4c7135d0b2e1658b3d098e26f2165c4af096626e20afc15f20b5082606181b703a6158a0afc209001e127c061815f0596142437386e9090e1d042b242cb893e44620afc15f001e031c55d415f8412003c165849f018614248ab82f302be1bbc18183051f3e12141cf8fff0aba06dc2a1415f893e030c284915705e61e540af89050ed50bce061850908be24e420584848597003c7d4933909464caa107c4a3097a26f2104d05b001e127c5eb41f782be150a063c0c7135e128c4d640c7897a129c56d4027988227b42588c04802b278425189f6801f003c1a580c30a12005400781db0dee1cf410481f72306430499d83510e3e222441280c726762c745bb8ba1138e009c5b440c7841e17b45668ac9018e2af2107d0c12676213438f8889104a083c16584d116d627240138b1e85972dbc59189cd169a116409983cf0939082622f87b883ef005400786f70186460c13f84cb04122e7c5658b6d17462d2c17e835b03ee2e9c17d8b7a84ff030c13bc509206d082637b9183018614242658b4b173e250c5b689cb164215ac386820905ea18a45bd845910fe209c013886284132e8c5658b9f03ee2dec1a882fb174d003e0078303002a030c28486ef0412121c08f822304ee1c7417e8333090a3b2c165891b04fd0b2e03f807b12123c8413e8d688413005437b918305e6005400782770186430417e8e4f11123f0c445891b17e20bd42848209090218a4165933b0ad621fc3f7845916d62dbc9b88b128fdf2de45be9371162918a63778f9f02ca20c2179c015001e030c48d82f285971fbc5bb400f802a1bdc8c1800e818f1494819400f84ee031c00782770e3a430419986251ed9082e2929272801f09dc00780c7926243041ad92ec801f24c413b8015001e031c061850921824cec38f888b10964c7c1c9848908c2243c3ca815f0416025445f836284171e540af86eb21824cec38f888b10964b8c106891b26c23ef444a8363057e033410540c7802a003c061850904ee430499d871f1116212c98f83930912118437392e312361c74199936106ba031c1758625048e0f147b48efb11a629341258f30818f0d7416585590c51003e13b8015018e0d6c487847b023e1bdc860902311123f0c49d800f173a2ddc5b48ba11042149441b8b94927709dc00a90c10e3a031c1ad847b023e1bdc48d88210ae6186c19c8f7522be4ee45d240c7818e24c23f7c71d06662e7458e8b69168e271c5998ac726761c7c22c813305a2222470d8963104a39aa063c0c70f2a005448780c302be1fba063c0c3002a1bdc23d848104ee246c0638fdf2676430438e83330e3e222c42592e3041a24ec0bf874d263922e612e88b89277030c5f88e25068640b41ae87c105de496475f8efa818f0d740634277802a1bdc8c182769273059427c427784ee416a487c0c302ca34fc7808343205a06dc296802525191d060e9817f249d09de13b87410dd20bf488c47418186142413b8015121e1d0248bc0c30a12243e2b280c30a120d5c3898733062e4d8437b8e350a121bac991891b24021574221843f21e51d0606182770e821e543b5816502be24162a180cd06c522fe06693a091730fa431a4895817202dc1b148318dde42249db84f890434d8450c47ef8a1212040bf8185263a427c20c47958186493c0db81d326391dae284855c8e83030c28480150dee09dc1ad87410dde0cec24292af0aba35d43b583331e422e7c7b7862b1ec51dae37491188e830d7406193610db7246c28486bb8aba159429992008ce30e44942446d86fe0f121f6cbdd17450be62b5862e85e7142410486ef0e821ba41ae835f067a40b417c818d05e50be6284855907da0be43a842098dde46cc10443ed8902061c20c42f9887a3802165c35d06be14240ca931d011e14cc950427781860054265905a818f030c9b0835f05964b24378817f05f24c7421d8f46802b031c1a580c706a209dc06180151a8a14445e390411741009e292802684ef09dc37191830186142406382770dc61cf417a86ef03b600543dc83510ce2083c22a856b08da1bec8eb4277818e00540fb827706a20d2c1f68acd0df62aec7258ab50186) (ReplayFast.packedGroup 6 0x23a4757c25304b60964757496f8dd225ba2c5cd1d0b16349a7d0c54109f313f427c4f9f80fe01f48c34f79818202fc040807f25e53dce0b881ca9ecb12041d64f638cba466a7a3c65d0b4108be28583a5045e035a7a1c715207d35e66bc931e9a9b18046a64f2d8cc23f5a794c421083a0e4c1f492409e4301fc040916e9e3b15ec10b80d69e0b1bd4922434186821bc275cc6f51d71338e37a86f719c643b46724ec59d8a343a77fc43d22a53a1e1ea83dd1d0d3bb61fe86449dcf1bd437986249dc32dac2228b3c9d971bcc37b84d29d0f3a1c6844ec587aa3422651c3d51a0d32866518ca1193e037c7114ebf81be0374674423783da093411b4ebd94aa2dfc1088ac09d730a4410e49e382a6278a754c6f716a5278e4f186f313953a8e02a822100660eb2575c9bb097626e24f1c6f715d6278a743cd0100aa310a73cc1ed1cd70a9c11a4e5b81220a82727c0df1671392e0fd8a6e95c31b7c39b8ae09c8f1bcc37b806098871bd437b90ec93cf310c26289e693ff12dc25f89fe9c872c1c36248279062209c50147d381ca1f4a71cc70b274938d6162884e9c531bdc8d84e1b857e4d0a1c6c38d09d6101a4f4c32b036627a40a04e1786460512700c6f10bca081415f8321048137fe15f8317268537f632f85a29bdb142c1d284849bc71a1c30986570d892c1e2218b069baf1a448814dc1880635626cbc443087647426c6cd8d049e09347624d8d9d7209547764c2f81ba096c3598c2e9af7037415280b0919f1bdc4674d658a2e473228ac7050a2a1d126b0c37907e64d2c1ce4d5d80a640226aac6fb1099353688784bb1af1344e8088453206913c6278834295b31c0496f4ab18afa2b62554cd1315522ac22d4c65d0b513516081810709e9350e33f91d09a7f1ce40c74d1382f22ac2640c4351ac931fe069806a98fb142c2454c798d4a45b43534c779a5e36340b88d94956335340b78d42955305d47234aa1954e31e45508ab10bd22aa25c8c21117212a9e63b8aa7153e17c454e4c7b9632084455a4aa78bd617ec5534c778bf2180c3048c7698f331f463d85f518f131f62f785ff18f925ae315896a98e74bfc0674c6784b601ba630c03d00d131760aa814b1c41315e53a8120978705545e14c51805e0482627c0390109312e07c8138988f14148da4c419bb60f546e84c3f89b205aa61ed0e705a930ee1bd842d077130e601c8068986b06d40a14c3380aa00d41d182228fa70aa43e98b68888f10ac1408446986301dc152827520dd30be15282d88ff71fec3c04c2d8cbe1682614c6550f712fae4e089bd0a3a273251cc5750c2a168a15cc20105720902518c711048e03240a149d1801a004c875499f933e2fac4e881c11461267e4cf8a39037e280a4cfc1c7038a267a5e7c651179d304e21b867c9823196c14d4c0f8806478a606c4fd0a5e13d2602c10121a92ff6160824697f706cc0a14bf78dfa45025fac6870bb52fc6212844a844701541114be78a06455a5f2c65322ad18de333863725c5163635a93090b192f8e42c88a4973b199c7e4485d81ca10a4837484f8ad6213c42e8b9d0b1d18be6e0862e94df01545374be18b6e16bc7ae4961854e25825efc0e522352f760c2816a97ab056c576806897a710b41bd83b697a3068c8aa4bcf8aee191a5e4c6810d8d2f1e3408646918b13fc4624bc3829637fa5dec0dd00d51d8e2be8b768e9b1c143b190b889371b9c3a6921088bb03c422e849a97770fa43224bb9879e3e1a5dbc51711392e9e02d80591de2125477c4ba1892a21ea5cfc84b10be499c5cecf8f041a097414d4b958d0235ca5c6c65b05c61b1a5c1c5691142228c452884b10ae1d946bd4b778caa47fa5b6c5d912792da61548e1695b3193c56c470d81321c3249cc50312712d863308f2881af1974914404381ae010a5acc6531bf9158e281856295d3197c5744b4789fe493220dc1011b51106620d873b08312c162db8b05002d2ce61ee803f00d12cce0338005046921ee0a58e2907aa400c43d80110006472a594c15f01852c0e27e8b028aff15fc1e04b218e1e0b0c3a84b1d89a633ca585c5350ac12c263469202960f0adc9554b038a5e158257dc89d26312be628b9044883f01ec040841e95ef01f404084f895eb0c6c3784af380fa01fc05e80bf23112bc62bc83a30b412bb63d2876e95d712fc25d89d495d315ec10b85a2922f3e9c48b8c6695cf2d4c8648b7095cb06a49274ae38d0a2b1c3644ae18d0a191a56ec6570bd92b6e1d1846109112b6633f864695ab01f403f834294df02045374ad395a63c746b0827d1d852b4e569827505023572569cd5504f23af2568cffb0bbd158e0b18562959b150427b4a93819a2a4a563c2b1056e191a4d7c5770b4626bc559c0550b412a4e05d82e894f71bb40fe938e94eb00bc8f24a6f870200d24fec9fd1b2a052c6c34a1981e204e2502c2e3054127f60a481511be127ee1a5833493f318ac13046718dde1bb43384399816e0e624fbc2bf048527be62384f893db0b0c3544959892a25624efc0e913bd27ae38c89630de120864108ebf1d6127a619589e1821a1bc24efc9ad0d9127767d083d51f55271e2879218935f15dc32590db0b45258e17f8962935b02e405d86a8904309544104963860200d24a1c6a90d9524f61608242927724ec4e984c5180124ee25f84b713b1)) (q (ReplayFast.packedGroup 6 0x19d469a4d0380ee3e423efc0e5055e093c36bc3d51901094604f85af04a242743e187e90fbe18ac36b8d2a8fbf1f7c67cc42b1a5933d635785af04a22c14678c07700ea33be6908ce1867e3462582c2a721d61e2c85781eb03e2216c1398d210cee0cfc313833b1e011b5e12880ad1a5a2da469486d7070e10e435784070c4e112c3ef885b102d1b5e69685af015a065c15386d71a32067c68b8143060e08e458287c28daf13bc69881a31a2e1b5c69247839a5a16ac1538ce10f06109c676cffb1a513386000800b20f532be2d585d90b8e347c69982a704a234b41f28caf19af01e42128782995f3fec6954ca799061cf2404c427194e20244088bde994f0aa435884270cee189c65383b9214620545ef4ca799060dd41bb8ff91a4e14049564ca5801a0aa435880e5084e43ea5b4cca5194e096c5b44ca784b6329415486b101ca148a652c3d3084e1f6c582c81917bd04fe9378d1880bb10d42db81f100ee0abc58283b90ffe201485190771b920c1c02e85c51001017606d805d1a363614077813e8b8b065c0a145bf8b8a16fa651c3cf07aa3e0a49dc93b1943482426384c113c92aa65548d8a993b3a240a78dea97832f645e04ba7829e054c0aa8d7e8393036c0e44afb95f609f413a8d3a95f734dc13c8df8942326ac50881171575220628784168dab037c87b8bf088eb1bcc171833908e912ae29991ac88eb2204144807b08ea1b5437986f705ba0b8c57d8b1d1c8e335c6d48c9d09561aac6508545029200f439c8cf101be2e9c679855d1d524aac213805b19dd32862a28149007a1aac2118cf101be3aa45d38cf2990b328c6864ba78a8a156467a8429174e20442264ba799ea068c07880770f2e211c50c821505560ab45d38cef19f211046f34b1d830e334a57dcafb0e723b2c2b24afb91021b5437986f705c64e4472384ab8956135c679488185c632146508afb05ca0b8c139888102da1bcc37b8339024a329c7234afb99da037c650865b08ea083414f803d0de61bdc17282e304e60ce46428caf010a1df4851877100d609641268cf719921b047ef820115f633e42d58cef085632941dd84b3163932be37983390dee05b47d881251c8e05e40a48caf034e3272653c17902ea32bc78f8ca699431bcc1718ce10de61bdc17183e306722c724a6c77b10d911d623a894d0cb63282676c2e319d933ee06992d499db1bcc6704c858de60ce46424ce1867233c2669c04b0251332e5f8862b1026202c1f94ca18e723f1c2104c9f860e37224f1c053025111d61718474929b0b8c14884758de611d236ac6f305c60ce436a80df19e11b56011802913c6444436a81030dea260c65c803d0e721b8c37b82e505c609cc64f8125129a064264fc0310036108c37a86f70d5604948dc81e702da32142a2808519e21e0440c844f07ba0eb467649e381961b54081802300521bdc6f389e30249326e0cf90030f521ecc09c91a702b5278e39c809903211b5601180290dc61b8417282dd1936044c36a81af019d1b5637186e11936044c64f82e30de60ce437a89831972278c67880df01de00c400d802f0dee0b7432d83ad0daa33b49678cf69937327c37982e30672391c0848ca1034e326a650cca7195e34fc0b789989937008c01482e30de60ce44f18cf30e721b7417282dd1936079a64fc2e30de60ce472389e319e6008c01487390dba0b9416e814902a2327465781092242069c9a38c9b83be15641c781930512462257dcb6d0b9e1b1236ac4230dea1bcc360862119361b543b68c6121d22ce41ea8ccb0b9e33ea36ac6f30dea18842d585e708461ce43cb8809193e328436a8439082d1b562d586df0dba1aac36a8307026e02ac0d1867b15f632941ea914c994b1bcc5a54ca18b56340c6698e230b9e342a64fd083049a4d4c84e833f19c1326e2d58ca5193e328459c85cf0eda326c841824d26a538f63798e3c9c8f1bcc19c8c9093c70b9416e82e30cb6127c01180290e72391c2b2855d255606ac21d89e29d53037c1f1844f170f43bc03449e390fe077a255c9e30de61bdc5c384a109562d725c3c6f31d5212945c34ff5a18e112a7efd2d1259a0a7a21bc437111d3f663798fd3866233da67fcc4309a633fa621c04f18853f1e39c86f50dee015420e838107593ec637b812503be0ce4657815119213eb684989011d5f00441db4a7194e23b341268efa94e3094c12c8eb0934f06bc1a149058e8224124cbc9a7132d283e376863f0685282e106828c934f269c0e381c11415269e53881bf141d265e4d389a5038a265a6c6ceaf1b193de6280915684470eb4019822298ef0f647ca4bf58cb64baa4a0c08100fe45aa0c6c6eb0dce2fd2010c021031a2502474c65d1f59116e22a811708e106367bc818d1ef2008438e807b0052006403e92ef0cb222ec4708121125e131422d88e9126a3eb426b48e98042180c474445b88b631da7d6c50b074a107a7bcc0211ef225064a0860911d13de605e80b325de079c0f092d900fe2b5406183510dda2ac47bc4acd818202f4040807d159937161f283e11b893ea6388872e9b3f09f413c8d9e9f4f19548bf4c738dd21bb42ed4947a3021922188c5e7062100864a38f9f18e600841974c73817a02fc01085e711d60d8a010c021017a030405980bf0bce23bc639801900fe00ac03e83430dd21cc41b592e70436) (q (ReplayFast.packedGroup 6 0x1e2c423885b102219dc3158d2b07a6112a012cbd101be07ac015802500220abc64d807700f2348469582b103f610e468e80cf01d6093468d82350296420c3b690e899370abc21580df03d600443c587cb10b6349415a836b06c61cfc33d86ab05d609cc133825f1a412f4601580250346066c6988d1b087e379a5dec24f177927e621380df1c46052c6928d17063230d23adc0db02aa01a2036c7c32106201c3b683b9000e01b2180c301033a346c78f82b50022320c34f430187aa037c21a82ad00ee02c4423878d20061db440383010eb616dc68f92cd131e3474183803d00d641d468b84951d5e2f423adc077055a10d418080df0f1641dc3c6880707aa00443ad90b11a2e41d468f8c9f02850c0606f878d100e0f5400885ab0eb642c468b814102860c04086900924f2260c68e4901855a27e20d7d1651a6904ee48083b680230044696813b1a52032c1ee820280c721f469940119a5a00442128d2b027633b2008c0630352346c69680df0022347c69b8d3304a606dc69881b3035e439c68b8d19250e01bc3b98173193534de0d48d1b1a5a037c09d8d29019634dc69a85c70a7a349c0db90e71a622ce42a591689a6f34b406f813b1a52004468f81970196439c15788010ee22ce41014b6da11a01a209dc13b21b11d5e1e5917c82771d5c24a813a8eaf34b40d48d1b084e038c43d4203a3c2349a031c07500c5004600880c920f2349209bc5cf0485004685c8d170022036c0a582031a6a2db40fc8d1d007a019c3b68797032e06bc09b92870271080e0a580db0022065c67c82031a6e0004001803d211e347415487571a4534de873801101b6080c8428063835e3462008d0e70192004433a8246802343648798d330b9234d42e78d29086a018c008813b836e34c2031d0f31a6602dc064824103f2347412a8d231a4a018c17886170661018e692825506d6348a008cd29092a34d42d58197060e04ec3d0880721620ef4031800d0022423c1568d36a1e7032412c8d1d1a4a0c5c6544b6d8192090c2e48d3316da34a412083070b56065c1ec81b71a6210cc4048d17092a42c4802813aa1cf42e40a590d98366345a85ec0df1a5942ee69485ab078d41e618e9078a17306a468d50b1892a0eea81ac6b11a59080e18380c904820ae40fc8d211a3a01dc15682029e870f546964dc9850e0bb2447c30704811d5e1ac906684a3016c01080cf251a0afc15a8d211a3e348c03b81f1111e03749ac825107ca34b221bc2af04a6108c21f84390cf634c46968d2b07ca037c66b8521089d0e3606f8786840706a40db8d1b086e34c209ac2011a4201dc0fc8d1d1a2e42c415f84951a6206dc0f585ab190604dc3ab8135017608041018581071a3d0c1cc84ef06850e36945838c8eaf347468b84951a6207ac0158025019e10ec09acd2d1a560dec01e90ff07d61ffc09a8756826f080469081f91a3a00ac01290350bb204dc6e48d28a06b080469081f91a3a00cc0158025269234a424a84911a6234bc2218ff30e9e40d46e980eca163080469081f91a3a00cc0158025055a34d48578ff31a62125469485d9269142be1568d35054a348c09b90349a6f34dc690497187b2094c2d88970a0f70ae46905079848200bc86a507585664b3412390091a3941be6c282591a3a349418e9066a0c3016419286f1070a04347de8468a08310941bc83f2a07f0f8481ec3c906fe349a81dc2c310fa110401680ce911f00842d885af1a52448c69a479d8012002c3ce45d3857e1f7c68f458b8d624542189c255147904de2ec8d290b9234cc068803d07b20964035876d0eea04dc3ec8d23054a09d416b86b31a5904de6968137084e10ac69485d91a6904de0758d1b1a5a034405d80b70f2e1ff401e85ab00ee320c2c58d2907aa0c4c4378d8500221dcc3d9888f01560ab469a85d30bae40ec68b814b092a04dc69883070e9e35d42a083650a8a073281dc327028a278608589e0911f223c4238d1703323464193926e8b1734b405d803d0b9e34cc1f28d850b5608343b68775210620b481b8d1f0bb2173c69a8d3304b20f94356860f23c2162a81bc1ef0556093411a50359a5a40dc0688d2d01d6346c81a8d1f017240f4694903b048540f60758d1b0296066c03b8d2d01a202ec05b83d510f612546308d310eda1ddc4238819055a34d48b2874f0d56441c2a0503b806602ec1e45037884a109c69592471a5140d603b814b055609348d2888f060e10a42158d251a6234d4819c36b1ae940ae0a58deaa0530a9494b5027892a37aa811c7fd0cea3f2c7dd8d290b5617241dd83d91a653f862148fe09f4306dc3a786411f42150a80dcd25210e347280ac5ab0b621a9c3608d32995f1aac17540a3814602b42138425085210ac6948d2b1a6234d40409247160e32bc6915009849a349418e8d1e9f8f0e1493e4fb19a4a0c7468b413f8346068409f8d169f23348c12a80e505521ac496882d704ea34823e6c7cd089d3e0e36983d504aa00f46c24f1f86d634926f5c1451a2d37267f991ba9b1706a434f4d8581be01aa6bfc0e50d66113a652c27504960b5a404c31d1a491f361ea843510de43fc1dd8ca51a56147c4048d3087a70f4c6764261855a09843e686769a7f0ac417882e904d204ac69dc43b071934de15c8675862e3492177c33b0e7e02ec15d8287119a0bbc31386970d56) (ReplayFast.packedGroup 6 0x33c06e819f014201d47d0878d10761e143d280ef0062220c39f852b09b2136c6958641080d220e4d6864111051eb60148023019e00c400d9345250a1eb41a14fa1863a005c69a8157046e34a4018801b004600a40088423086610b40678d311a564d14320867da50a0d0a18ec31d002f381c68f80b11a2e067c11b8d29014216dc21a8fa1217a08dc69484351c0e347c2db80b11a2e067c03a80a10f161e3483b8807206a19f4691824f002e004c00283bd026641b233ec0b11a2e381c68f8d25046e34a421a819f014201d43c688070f16216c3c287a5201216dc077803100220dac1b1873f0cf619f40ae86ab0c4e136417880bb1a5a101c87f8d2aa06b08dc69484350162345c0cf80a100ea1e34403878b20ee381c68f85b701de423c7f0cfe12121402611b8d29086a381c68f85b70162345c0cf8075014203bc18390bd0f161e34847909120ee201c7f0c23b002601941dc4e07805e0afc272c6750481118e3a7839885df109c69642378162345c01882370346459c6984237846e381c68f8d2509ca118c2d58307014200c400d8023005200446418fa11fc2348c1b58d2d06c6037c39f8715250a0bbc129824d1a6634742e085c70de234d40888d1900ea1e2c42d867d0c4e2332177c031046e028423185ab09ca3e8418380111a4a3f84691836b1a5a037c1b18d031a420cfc68c807521d61e2c0f6885b1a3a0bbc1e04fe19fc211048bb4fe18142037427284630b56093c6818d211a6a3f84582807519c13f8681a8d349f430ad415d8d231a4203741278d029c0f08dc183802f251106be35586b1035d2bb606f844a941f0cfc690480f8296346a231c031078908de01883c522ee10fc69880b11a2e108c0d18d2d01be03bc05084391a5601e484a848f1a5e423c3c688190f16216c83b84411a6a16ac0a58d251a36203c69985cf0e5a347c26a84d311e608e411b855b08c634841278d1d09122324691480f87ca1ab4227851d0cf51d663ac806a8f53093c5de8759800a08ca272c42322ed09460f38d1a816302c4128831d858634d2128c0b104a20ad4691425184a2347c692831d15d909461278250878700fc81e425199f2037412881091a3201d405080b1019a00c400883c11a5216dc84883070285094605880cd0172042468c810d021600c40118029015a06840cc8d311a363fcc6f382bf1a6a348c68f824f04a234a41bec7df1a5909460088c8304a20f0c69940b180620df405883c11a5102c62728d35016200a4011801106fa033c06887591a3e042468c80a10b6e10d43d48d1b03323f823d4c0d10dae1b4a272c109021a042c64184e50f52283c37847a98f520df480486a70d560044084810b09ca3e8469580b10052008c06780d11a320284077832906860d8c1b282df1a460b643ea87a51c0e203a804cc830212042c08684e51f4234ac2d585d1201234a27d0c641068513963d4837d021a042c0848031190627b435285ab0ba234a48048d2b1f4213942035009816200a4011801106fa033c06887591a3e042468c80a1085a3f840cc8d1b0da60f543aa4fe180ea42441838bfa8f5300a4011801106fa033c06881091a3201d4086810b014203bc0188c830e961d3c3788d31034241d4695842f201102c61be87591a3e043408580311906094c69980b1078634a2058c029004600441be80cf01a21d6468f81091a3201d405080ef00623f8469a85b7049e10d46918de71a3634b40cc8d2501621e2c1f5831906d61ea442d8d2b112a057439f84d90cfa189c2034fe180521d6468f837d04a634cc0118011019e04340858c830b7e41e46908fe10d4e1b04846c24f1a453f86085810d0b7e00c4017874b1fc21bc413886a30b0e0b9432d8599054141e6084810b23b541d631e8fa086fb042408590bd06fa0d0a804c0b10f52381a802c43b1a550df61be85c51a490df621180bb0eb2347c0848d1900ea028464180b10f1620043d4907710b6428c8028d35201210e46948d2d0b6e21bc0098377002e349c1278d2306fa189c33b86ab1e3e0bc21bec02f04e219841be50098212346403a80a108461d6468f80b10f52401469a8801214603bc6958e071a6210fc6948d2d0b6e43fa802c0ef088610f44418d309f43101c404c50109e91d66404875895db00440a14759805e0902050c0a1054600bc3ac82409107381c69547598cea028209ec13d200a2f4a1fbc8831a2d028605082a301de00c400d8023005200bc0088d1f055e0a9c1558d351a46348469687591bce033c68d9285067e34641fb8271119a444468e92770d4600f41268d310a963e8408684671a2e101c0a58d2b21d22bb47034fa1815e320c2e88d2907aa38ba1fbcd1f0556348419f8759055e34d400883f7101f34c43d6c74f1f42119c2a143f79a3e0aac69082af1a6a19046958627067e346405780ef0062136c70387ad101e0fdc1bd921b1a511d6668f82af1a6a10f469584411a520dec2218d3100460aac69082a71a4602bc05380ef0062006c0149285067e346426d8e070f4e1eb440783f70c4e233468e81ed007a1d627f0c74b0c7e1bc269bd103066d171618c85c499db00440a04c9f8282345a64dc03307892f460ce8fe0886f16bc1578253046a1f0c40c87e9086d0f4e3158d20804b00bc0088deb0856037c2d58bd1004a347c10085cf1a4234cc03b82ad0d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43bb882d10321844227871d0a8a151c26a8d2e87870f0c2ebc25f1a3d174e1028242886b0f6401e8423002600448ec806b1a561db421d87fd1a620eec8588fb1204d0f0e1928d3500220abc21b91151a4242f484e90830eda0f0c69484350ba50f0e81f83c300d510de1578423217a174c694843f087234b46988d2b0d5a0f9466b8437034207c467745d387b21d52192c02100220adc69680cf01be0f942118441087a34a469590ff100a201c83b8777064a175c8ec803d1a3a4b3468f909d0ba6348434b8643867e0cec46645d784a6096468f92cd1a390c9600880211a5a10f469584411a5243fc4038777100a41dc2218d3108460f9406f82b719061a6c2e98d1f0bae0c9483780691a2e34941fbc953101d0c960098c83000600fc01e8d271a3a419c0fc8fc7060e0c941fb45d380260044129897100de0c1c815836306de346a2c8c81508910f6e1bf83871a4e34ac1ed8bf08a5709d416b413b85522002006c427033605341e88491027600347d6413b829a0f4409d44e5a1c234c209dc19b092204ea1e9c427079645121decd291a3e0a9c06f8423002600443ef8d35087a110c6958d3100f20dec1ea83990f16211c40090770eda428c1db9027060e1d621ccc1a30162345a09fcd35088634c40f580df084607e41008d1d1a4209d42c8837d027d095e69186b301ba110421c8d351a56090c0fc82011a3a348412b87c686fb068c7d84367993604da15dc14b1f61097e33a898e8477004c00884911a2e0c9c0a24239849e0a9c06e85ab19ae1e0c69542379a66171c69a42298aee169a112c36714d5070e16085c92659058e1bf887c82bb198417640b1802633b2050c2b309c9008e0ce92b6802f0c546924013846e34a41778d2d0026058c68d40138386005c69a83bd02ba34c485e80131c0e347c11b8d290162345c050802300522c1c1ea8d2322b60894402880720ee1ddc3d4812f00dd089611b8d291c0e347c1ea80290046005c69a815d1a622c1c69181c312c216c469985ab0026459435e8bd3076e34ac1bb8d270812329a0e1c0171a6a381c68f815d1a62008c01481631a362c1c8464163a17a004c11b8d29016221ec68b4017a17a004c11b8d290162345c696801710f6346a00bc1c3002e0574698802302c6348c69680131c0e347c05082371a5216dc01492ab06de03ac1ea843b15260bc46fd824d1a561aac4028d1d10b60a1c1e98676838734b411b8d291c0e347c85e80a10dad058e11b8d291c0e0df468f4017846e34a41618d35056a348c2e98d2c802742f411b8d290162345c2488d2f1c0e347c0ae8d31002e346401180290026066c68d8559063a34d40b18d2d0fbe348c955836f268d058e2ac80b9019a374c7f6835502c639d2009ce071a3e08dc6948013056a0aec1618d231a4234d403b81f10b6e093c9ac401380260ef40e18d34802702c468b8e071a3e004c6928133060e08dc694815d1a62005c68c80a1002220043c687850ee21fa48538225047208a41278d2320660dac69a833f06c6348439f825f0cf609cc65742399c0e347c00b8d190142340c5074225845a0ed40374013846e34a40588d17092234bc7038d1f02ba34c40118029044a004c69a83bd08860c743a78ff30472405407642398162345c05080ef211e20043de90a31c0e347c11b8fe11a51004e1128e071a3e08dc69480a10b6e070c40090a30f7a08ec0098f430771070e11b8d291c0e347c2db866302ba34c400b8d190062008c014801100ee01e449b8d211a5610ec2778407019e0e6432181c2844b381c68f815d1a62005c68c82371a5200c400880cd044a01dc03c8d211a560af427784071a6a150c32185b7038624da112c2251a46381c68f80a110021ef411c8d35057a34841279070847308dc69480a10b6e093c11c42259c0e347c11b8d2901420adc1588d351a4216dc03b822511e50c76221874f1ba50576017815d1a3e0afc44780b11a2e068c11b8d29092a005c68c80a101de42f484a8077141d05760ae82371a520c7469a85b70162345c0d18495014203bc85e879d212905760ae8d23063a0ad42888011060e34941b58d3706c50c760ae8d23002e346400883bd063a346c1b780eb02c2077a1dec0171a3200c41de431da17a02c468b81a3046e34a424a80a101de052c849415d81ba02c468b81a3046e34a424a80171a320284018824f02ba16dc2d88d351a660c741dec07700f23484695843d0c8205a4203431d8162345c05081a31a4a08dc694849501de424c84a814b25360c1c68d836d218905768f589d10779005e11b8d290162345c0508075033e381c68f87ad1a4614ac06e85ab002e34c424a84330f1a201c1de8013049e43aa00bc2371a520bbc00b8d350e9e00a43d68d23063a008c00880dd0cfa033c0588d17033e01d405080ef0f0a1e940ae84d907311eb600b8d350162345c0cf8075046e34a405080ef004600a400882b7217a19f406780eb1a3634b40a584271a4a25648478d31060e40ca33ec0171a6a02c468b819f00ea08dc69480a1084610f4221878d1a5634c469688070cf914ae00b8d350162345c0cf8075046e34a40508d2301ba3e843c688070a5610f42218d2b1a6234b433ec37b092a0f541db452b82ae00c400d8023005219f411b8d290162345c0088157002e34d4691831d0f5a34c424a80290046) (ReplayFast.packedGroup 6 0x1ac49468d21054e03740c1876d0eea420c3ec909d05ae32942d582731a3a417c1e441839a5a015c6948017004a347c127813f040504f6696813d00ae34a402d8017004a347c153824f01ba00440c18d210386349c01f83dd0f0e01e469584392519070e02b8d2906fe015c69483c11a5a04f402b8d29002e009468f824f01ba110421c8d351a561ac403c83c50b562c120c1cd2d027a015c6948017004a347c153824f01ba01dc0f88d03258a20042d587cb0ee204fc693837f248e4d2469582611a6904fe01f83dd1b0904f609e8d31085234b209ec0571a52470c6938d2d015a015c6948017004a347c21283dd1a5608e4923412f860e004c008812f1bd5016600980110262327a02bcd2d075e005c0128d1f054e093c06e80110fbe0ef41ea84271a6a1d542d585b11a660164690807f057a033c02b8d17027a22ac42388010f0e456c3b687bd000a01bc099823280b3009468f8017049e0a9c21380dd07aa1d542d88d330b561f7c69a83af077a004c1618059027a345c8ce807d1a320684272413d80260044641819f0346066c68c8d311a36459435e873d0306139c0b54059804a347c0f88077084e0f5400b82a7049e03740098011108e20048ad876d0f7a01bc1198133193d009615f8d2d00b2005c1628011004a34cc010825b07ca033c0e182571a522da469a813f088610f41248d311a560c1c1be8fb1092a04f45e98003100e1ddc19241c39a660f9400b86b304b60b140e18d290bb21b2c54041c38b56108c1f280170d66096c06e801116d234d4221843d0d2634c469590ff100a428c3ec88151afe22142a28d1b03ce0d9461782db1a4209cc3e04025802e009469481c30b56172469a82a90d62094410f82552035087e06e8325006e001c01f803d10de349c68e88050b3a07e43ec821f04e60b5a128c6b1084e0f5406e876d0eee1ff440c87cc838700946948017058a00449618d1d007a095419287750fb23e44121813f2659046e152852a804b173c1b340179a46009469980170236347c2e7825e823734b4691801700b600440e1811b0856109469a8d2b056e0204067411b9a4a348c0128d33023634d41b5831e8237348c0e1801700b6004408d8d2b01020efa08dc11b1a420aac69680df04a201dc3c587cb03e20986315826284a3070c08d8d2103e23494691801700b60aec0128d33002202b415a836b019e0c7c17882e9010234d435582731a5618ac13041c3823634840f882ab1a4a34b406f8d23002e0aec0668423087e10e42208d311a5634d40e185c50346345a0e1c62b00ee1e343c587e90f9619dc48086ab04e60bb208dc11b1a4a093468e8d2306d60c2a08dcd2d01be348c00b805b0576004469281c3222a046c211843f0872110468e8d311a5634d40f6807926a60abc83b825121d5070e6928d2d01be348c00b805b0576009469980111a4201dc155909d20ee0ad40e180cf084610fc3c58d3104a3171499e8d168387348404088fb1a5617042e3864d1a6a18ac47e411b9a5a348c00b805b004a34cc008911504a2232421c86ab1a4e34ac02ec03f07ba1b5200bc0171a520aec69680df07aa109c02e8d2b21fe428c40a811b1a423c7c18086ab0895046e78f825d00ba34ac6948d2d07aa005c0128d3300220f0c68f811b0386442c326896b1a690f0e15d90ff0ffe429c0128d3303e20c7c69a8901056a439202ec05d1e3e0ad417843018022178c88a42518562372202ec017002202048858d1f1a5a34a40128d330d8234d41578435049a347402e82e31b4a0b7a02ec0251a661b0469a8d2d0d86320c39e82af086a093468e830b1a420c04698842707aa037c15d80110812349c1bb8e2300ba4a6c2aa89f904a10c2e1589374802f34a415d80251a66320c066842306161cec1fb8f1f063e0bc469a8d2d0d560f0c68f811b1fbe10c42e684371a5610ec69883011a4234fc00b86f0886f0f5406f90ff2146205422543c384e6108c1578435049a34741438d21060207c41e1443581be1b5a218c2b920ce0a7a1fbcf1f15250c2e0668ca71e3e0c2a1e1c2611a6218ac802432587aa361215dcd2d004a34cc78f831f1a6a0aec68f85b71a5216ac9238d2b086201e402d82af0026004464180df064a0ac488a830b05d20bc421f82870d5634c468e873d049a07b401e83c31a5e0fdc400906d0f7a08cc34f83072056346a1fbc19d1a36156c9a343c387c6151c8cb8d84864b037c0128d331e3e0c7c69a82bb1a3e16dc69485ab248e34ac690832508da349a192c62b086200fc1ee83791ac2332c2c49162863f1b0428c4315856a0bb215dc5ab04bd009601285ab0bae009401080110b5e16c469a8d29018b0adc88e4025804a016468f825311f2009402d80591a3e094c02b85e712de0aec38c832b00ae345c062801119060fdc45a42bb9a4a009402d80590bce177c062801120660dac1b1932905e1009601080130022320c012825304b2347c68e8d2522160acc83381f9063e108c18a90bd1f8e349c1928d291c460aec4a98d1a864b10e420c4025864a34d40108011004a347c21b83bf856a033a012c3c3064a34d401085e70022442c0128d2918e634b41ec80210026320c06f84351a3a419c0fc87191f8e349c1e9803f100e1ddc6c240258846004c21f83bf1a5a34c433d80371ffe08f4012467b9a5a0f9435680df1b0a)) (q (ReplayFast.packedGroup 6 0x1b322f1c4a9243a30044f284b1186d175e2858484875f12041d745c580a63d921ccc39915f634e22c6ca7511c9150e15f82468a5717d49d3451989962d1a273ce7302963812272c59b0c3d10ee419884102f6154221cc20d216d10de3298fd68453194411444358ace1b3c9788646886302d43758c0e881344ec8b543f790f21d1a1e4c3c903221d3c0db844302ca150a1edc19b03950f26281850912190f0e35f873c816315dc05a865d04522d640fd804d051602c21dfc5c917f90ef638a85330d361d421d7c0531f660eb21ccc08315f637dc1408e10870f036401c894f21fd0df61c583c086cf00bc0198f6307590c7e5118b57022e2712185c04f22e90c1e0c8804b031d0c06028804d03250bbe081816a85b7040c0d2816a85af0e2c1e242bb950a180c61342b7933e078c74442ab9dc22d8a131c64b081a0a7a130c91718e9097e12f85e90be629f212fca7f0bfa2a7212cc6531f35095e201919084a3161405a42498bf63f220a3c705231a1be470688a7028e22b211dc65504d20a7a11cc50b1e6d08de5b98a53157e26445ba42338cfe1d8a118c65b05c61b3210fc68522f5080e1d388a88403198415041f18062007c09041ef96b6045c51341c993fe279a0e1c08108764aa20d7ce1f029236f20c1c1b1273d04f68038540827724f432341358bd215a42c6412f98ba3272076c2b915a1038632a82690c9502d620191948163026c05c901f04e102be3298661018502b6330887e81470b0c95840a1824a4dea031cfd72151016e0818bdc80b3038409d405781c6467a012c5730d4e10f4325401780c236fa009c0db174100461fe80058ca64742001c013060e004468f80b11a2e000c00b800520ce3474857907a800b00140124013800a005c07680111a3e000c0588d17002e004c69090af1a3a07e405040138022347c00980b11a2e001468d814b002e0344100833f1a32421401b803d1a3a0a1c10d40119a4a02c468b80051a36052c00b80d10022347401e8003054e348c1b582ab1a42004c1978307210a3382008c003054e348c1b582ab1a420abc69a80171a5a004c0588d17000a346c0a580d10172004414381fb067e0bac1388d190d821a04699836307ca0c1c037907d20fd004e00180131a3e0a9c15782ab04a609346918d351a4234cc68e8d2506d61b0414382ea8027000c0578012800b000c00b80eb1a460a9469082a91a6a0a9c68f80af0162345c0028d2900ae1db4811823b092a34bc18e8d3080af005c0758d23000a34a400182a71a3e3e0c80d400580060a9469082a91a6a0a9c68f86751f95000e00b80b50006001405186d2800b0014012c0ed002d0016002800319f234b469a84291a6240cc692400580060bbc69480ad0162345c00b80d1060e001468f8d2d0856109469a8d2b070e00940758d1b02961e7c1298062804b000c6968017016a028c07640059a5a0bbc6948429085634c469a85d922e1000e0028d1f0006004e33a80b11a2e005c06880b90482091c8348d1d04aa09646918d3301d6173c6968d1b1a5204d443d4003800a347c0588d170006052c6928d1b062e450a001c00304061db43e280b11a2e067c68c80051a3e33c409e8d23067e348480d81ef2051000e0028d1f19e202c468b801701a241b4001803d211e34741838056800b001468e81ed002e03440c180130eda420c11980250f8a070c69190291a4208d40588d1719e20cfc118819f1a3100960028d1d03da060c009876d210608cc00b80d1025e33c44234013800a347401e81830162345c00b80d10176019c0a58d1b0da604fc192805b1a4d00160c180b11a2e005c05a8013035e052c68d86d303921db409f8d27000a1f0c3de9077100e009403b80791a42392c6954025802e02c468b814b1a361b4c09f8d2701a2200499e80591a62470c69483d5221a0c92002c183002e02c468b81af0296346c36981c90eda04fc6938055000a20440758d231a4a0db494d80d1046a08cc2d58307025e04cc86280251a6634a467a86b307b64d2469a4005827e349c00b80b50166004c0f58005006a0c941bf8d28839302c468b81af0306005c068908319e2211c097819f20e233ba0d7c1830162345c00b80d10386348c0d7836503e21dcc3ba821f0f661f6468d82d503360d240e441f18306005c0688067040600040f8421f86da34920d7c1c31a46060c0588d17002e33c40f8819f0346066c68c8d311a361b4c101876d0eee420c40c81af1a521f7c69a8d75060e41c450741af802e02c468b819b1a361b4c0d18d31043e2bb435986b1046e06ba10fc0170162345c0cd8d1b0da6068c69883dd2386349a101c0170162345c0cd8d1b0da6068c69880d1167201bc69383d5238634a20f8c1c31a46060c0588d17002e034405d8847100241b49c0876d0f7a00140378235076a42ea0e1c18319e204f60588d17002e03ac68d819b1a5a034405d884720da1db401f813d00dd060e0588d17002e034405d824f1a4603ac6968d1b0296066c678884710021db48518b390306349c0038003211e08b4437805a8307005c06880bb167201a409ecd2707aa016e8f08d2880af07e400b80b90481009600b80d11a5a0f548ad80010649005e02b8d29027a005c21f83991a61005e02b8d29002e009468f824f027a02c468b8011033e346403e805b034634c47f98d351a5a) (q (ReplayFast.packedGroup 6 0x124a42bc57b03f2168a009cf711eba10cc7ae8e8d1ed2004c712462b8c563caa3f2c07d1e191f8e9898a3316e11f4e21587d28e0f3aac2a68faa889b1c1c22640238a96008a385c42508921c1e86380888d0b3ef424446298922123c79e44f18cca2aba274c6f108cf119c2328034861f10ac358844e860715940d5855c85eb23944f185a6851b23845fc8e3104d20bd418186ed0dca15dc2be9227134e0c3c7a491910d0221d43a893511b6a44444c1828c86070bd45fc826916ee20fc348895e85eb2fe41348f3509d2284c383885716ee198c3a188a30fc6282c4d382f5060608cc511862914110c0e5fc82691416269c181830510ae2ddc34280e10caa38c47a480250e1628843f284f114de4192505cbf910ae2ddc34284e906c51a1634a868512bf0c3c7a4485789d22fe413486550dda15f44d3830f06c63d2416182dd0d9113a65fc82690caa2384718835906ae13a4146823b01d2033c341857d061e3d2410f88570c911a0e070843d16ed13a65fc8f3509d22ddc54e86631d361bec3a188a3111a1a0c7a492df14111a0e5fc8233144625bc50444e997f209a41ac865511c238c42c285770afa0c3c7a484e90c921a0c8888a8510ef013411044e98afa15dc5fc826905fa0d5c91383590caa18f443a915709d2399243aca231d360c3c7a48bf904d219544708e310c922f3c5bb8a210dda269c21c8857851a0ff4888430f94462fe4134865511c238c43558875061e1bb42bb89a71442215c74d88770cc619ac3248f3506ba2fdc106828d047603a41fe80ce90ef3a6c5fc86fd0e8e2fdc439c2c51415215e50a86ab144621d418786ed0aee159c50482d312be1adc43b887310ae3f0c71c92b514260d6c79a495f97f209a44d392270caa38c4331866b0c923cd49a8835d22064a846da8983012208ea43ac5f514110c3e50a8bf901c22ddc21e8663144619547a488e11c6213c4510830f0d6e21d44258d91041a0a3411d8ac71fba03a41af80ce861f2fe40708e31058a2a14146804d041a42dc74d8ad1061e1014942470b97f21d8c3488f350cc61c2c17e8a131a9222943b2895f0bfe28224afca1512be1ada385cbf90ec61a4479a86630afa2b441248e9a89e32fe450a82691e921bd42bb89e70cc6282416986b710e61c2c7e186911e6a352450982fd06b21c64913927909e2316a385ca151e922fe43f28a0905a6279c21e86630aee02047188a230e1610141878e9b0dfa1d1a3f2c23b081a08a2385c9e70aee1bd410c8217250a00d4913915302220fe2187cbf915a20bd41a38a9d14262ddc33180e1087a09a432a88e11c6235d41618ae31bae20fc1af8a231e92033c3858aed07022bd4504822d05a60c3c35b87650fc92bd62f385e9100a2882576c347143a0bd45fc865511c238c49428091236e2d8411d8eb31442083422a85e921552b8e1a38a1d14260fa479a8d49114220cc1f38a1f1f72286a568ca9d0de62ddc07082690caa489c4d382c30e7a0d8c274870f18b61bc254ec6f301c209a4293871305fa0d642788c5b244d2a4e7dd8646950b09a4894498980fe2622540c07521351f0624787c0804710940718023222d25861ea896094d7034c6404a33971214945b14a3198b231b2516c5170a263052514cbd91f8a3522507c12b101d15262a48ea50a8e307a2a4c549183d2816297932683df07bc4e4458b8856162a4ffcd9f000527e64b18af4900301dc152880093cf09a45e749e58dd21bb42ee49d5883a03f420b49d39b2e14ea4e8c4030009267e1be85e4933737b437580d68e8b1c0c28b874492e312dc82148bf917e2d143068a5892df1bf42fc872092d715b471c48bf8bf222fa4afc2d314112566018801f0251254e4a986030c1a2f324a9ce9714e5253e02a859d21d924f64e58a29022e2d721f6d0c107d924366cc81491be524264cd8901945a071c51948fd8216435247dc91718d503560cc80d48c9b1c0c326478b886e1e2a251c4a31d3923e621990b0801b038c00648f38e0a463246cc7131461233603b8d7a9193037463348b588562f7a013c589004d003e2c4800e915b093c7c548ab885a257a08fc6df023d1d5e2138756911f142c59b48838cb246ba43fc0d3187121ee1718c1090df00e463f483f8c9e2f1a41dc65b1409203e27f920a85b705fc16d48058ca2464a3ffc64f1a8517f62849204879b17f41e6422b833608aa3fac64f15c5005617d801485ff0bfc82b47df8c02438a3e6c37f071212223e5cc071836147460b47c79ff610720c1c4ef03051f16028904a81ab03547b947c3824204940298b468f83067c62547ad84f2313a3d4c4ef1ff10fbe15e864123f50c2618483d719450b5e28284cb0ab9047e37286ed05ad047608f811d07dd1e96262901720b11e7e288812b01591e7626e83e911011e3632d8e288f173cb406145718ad215c43fa455184864b342bd85a2827b06ac09e44b9838e12e42a847838cd62e0c41b475989960504080810d11b11d561a581428e8f4a7c39044df88aa410c26f8115107d1be67fd91328daf15d406b46d58e6a242439746d38ad238e2316c4b30c591b0e7c984f28d7f141c2b046bd874a2bf234dc52f220519f630a88ee8cf7015411146759d1e052c713464d8ada19bc2de41358cd604d217dc64d095e0bea326c64d096612fc5ff464d93a612944ea464b9c86) (ReplayFast.packedGroup 6 0x1bdc38e80210672135497b869f103e21dc286856308be2d1c5c488648d3f1c7419c84d525ee3daa193cbaf064e2b3c34382bb093e198c4984327975e0c9c288849f06b61eac15d4327959e0c2c28286f70bce1c64193823f06b21a7a43bc2bb181218343008c53152d0c2e325830b0cc62b3c3438931057515fe2ef85dd087e15fa433c29b10ee0a72325ca890c96180c60584a51805192e53c84a514ed0c9e2ef89e50bba1b7c1be80cd0176219a185cacf0e3a179c00a865911e20aec18585110f550c2e2f38acf0e3a0ce400a84d319e6192c40f89530cb21c6419083271c420c2c38e83391ed63d6424a8baa86173fec440830b25e9254e28787190bbe27947fd837d01761b2c05691c4903f078c7448953132e180c306881f18390aee15d860d15452ece1a38edb0c1a2822551c60115451a7e2f386cb0d3e15825d8c6590d892ebe3258ace9513183430084bb1511192e01085e70cb247a432581f2975b1bec28b901897572cf43008b6497070fa44074acf8e3a49aa51ec4fd17052836080832a8f3b142c20b43ed840202b485a8db284df49ac1f68b4304de1e7448d80c3001e24ee24f82768f3b02bc5d48caf07da2d0c137879d1236143437b91088f3b246c4458a0d168220cc49d8653167648d41c9901f167e11543ce4a0d89a609da349ca3d069228321f6cb4917522d0c0578caf11220fb43308c171bb10fb65a180af175232bc13783ed168a09a493a87631f4e1a4c0e943ed91221d94445884b0cd636444398eb4860f0cd47b6426f96862ea41f68ace84bb22247e1888b10be05942818af3208a14449088d511ab21bbc12e83e9249e47bc0d4830704de37621f6c3ed164a2d2485f88891f8635243318701115e494c8a38b450ec637625d4c0af16992b3e5d58bb3176202bc5da8ba9068a2b3c7e486630cd6199c5d68763175d335e32c86cc999730d47104c098f96145c2928c088e9b04cc3a64c178cce305a3cec5170f39064e2878192995f1c8485f87011769329e3498695019d17962f291d095bf2b7c1a48a34984710fc1be49d3a65206dc4e94a0f8bf2308a429cbc70a5e283a057c351015d1f0e42488531f1d080e6a287c2815f2c940578c388227044c1018034994b02e47f24ca3834e050a40dc0bb0196077a057c0af0a1a1bdc40d4bc3978639c40a78de8993f08445a14c25937212cc59e49db984a276c2598c0a993b143437b8c36933f1bac377899e99370a0451e40af86a202ba48dca1706922ae236dc4d30db502be0578b248877030c5fc40af88761bcc057878b187109be48d826e8d0b246c3424989923626223f2c91b0fc913a648d84e888cf246c23347c592361f124fcc91b13f1047648d811c8c97246c3254409923610220e1c91b03850d9e48d83669907246c99a421f9236087a640c91b207529be48d8a6e8147246c05149eb923627aa619c91b18652c2648d8b08960f246c5834671923619c20e9c91b03a5258e48d89628ec3246c3b04c7f92364a12461c91b1185219648d886498eb246c9554c7392364a32636c91b254131ae48d8de698cf246c8884c5d9236479a62cc91b240117f648d85fc8dbb246c7f942df92360b7a067c91b019d00d648d80348957246c7de443b815e1334030843b1871126e3408b7704d21bb437291910686060c3a8443b8f160d6c71e438f90aa38e2057cb25187202bc5a1850925f2246c1c7898b08761b7436f802706be0d74255883f019e0cfc816438f923614bc24d838e815f02bc59d4c4f8de61e2a057cb25015e30e2625c117137102be05786f30f1602bc3798509103730dc5a146bb97422dda057cedb0a1e3b6c59e86bb189601845a58453015e1bfc5a485fb0e3e2c948a3881b1681312e0308bcd181630740578c2508a60d1456f80991e76120a35dc6bb1db530e61a38a168d772d0c61b86e315aa0d74269891b0d7530de7f48437004d17967fd85e486330c645fd481f838e276a40dc0991e751386340865908ea1b220c9c0990e1a064c1f484e0887719647968099015a11d483992d323bd05de2878be482e7144c0bb90432092206c0b9881e82ef05dc21d92a4985f198404c829e982f1d9471a86b697672ec42fd8bb2982b0ba407481909673188459c4a7f8c0617ac53f4c118c9e1a043624c0792364c9c1de82c326693006017939c97ff187c4754bfd9f1a3e0426d8e6297ef246c6078169243e100c327833f081219247f9808b1b852f7e5ef833f181d1506221854097bf194c20180b50c9215f48b24bdda43e1bac5e4c501080602d419f84f68c7b13f429786eb0dca13cc31e8b62978f13f4340864f240e2d8a5dcc4ff09962e0a5d0c91b22752e261d38484970714bc2ae4b698d221d8a5b1c52f0ea12d7628091089673193c5e44b378d224c9a582c91b00f6334c01a8fbd0baf0e7c2eb4afb86de362a3eec23d0fb929ae080814093c327840a042af855e29aa57ac37707352bb67ac8ef715c716dc7b74ad389fa4862568d21904390ec611685f507612b0e32a8646955f13fc9194a9d849a380a519cad3029e0e62510c65f1c51282e0998df08403026410049e3813e01a24afc4810fdd2396388873291c315a49b4457184b21bac90f456f8ade15c2137c6ef08ce09bc1a148dd8caa488491348d391ba2b0a451c45f18b521d64698bb91f2d124e32e83a50a16)))) (q (q (ReplayFast.packedGroup 6 0x14ac056815f14922c5c58f9387088a2c3a35bc9c70c5b02b412e8b190e4a222c42f884b0ad62b3c3c7452b961a02b629580ad15a514ae056852b0f1a0d1c0328a168a571e7c525445b868a26aa1f6c9c1088a26e2056c3ed0e3a0cdc22d852b0c5a02b417586b705a63cbc3aec71d09a51ade05692fa8c5b0fb405692ca8a57116c1f6871d066e02b41758b3514961c7455b82cf09a63cba056c0ad0dea197c0af80ad04fe10ea22dc45b0fda02b222dc0ad144210ea056c0ad15a6097405683ed0c5a1c0438f845b11221d9442c871d066e1e34169852b068e1adc5118a291436198c9938133186a1894712445b88b6292a316c0ad07da3d22056c79d0c5a0fb412e87010e3e224442c875d14ae14ac49a88b9177e2e2c3308099015a0ef456491de8ebb1e741f68b8e8c5b18b43ae8ad3981626da3aec25d07da18b4569871d066e078c5e6875c95a7078c38e8337142a2cb40e0875d8c4a3a32316c3ed0eba09bc032825d0c591d7612e87010e3e222c42f825d087630744e1462d8e021c7c445885f04ba10ec60e8a5688b7019413743ed8eba0fb412e845a8a633fe4095445b96621c7419b845b0a62302c1a3871d09a618b450d445b8e021c7c445881d142a26dc2988b2708b62b4c5954b3183c61c7419b8add179a13547444add949626dc3cfc06516491e361a38a088ebb0fb456e83ed0b6b1bd43c544b9845a2cc21f6cc191d9e30643ae878d1a9e270c5aa84b916fe0fb423a85b489730974380871f112621143cf84b898331d7412e879d1d021c0438f888b10960d1c759910f142d1e363c688b898170d1c4cc479d8e02097438f8c1911151d7612e87010e3e222c4258c0b165e1e743ae8b268f3b0974380871f1116212c6138b2f263e0e4c32d8c47142a26dc59687a50a2204ac3ce4c0b84ba2cbc380871f1116212c613885f0ad6302a613cb2f25c608465258211156d308e1a38a12983b3ed42b588fd1af1306642f825d1f6a15ac6bc820d07261c34007462d8c5a050c60281a714f9302e9718acfa63e23f610683930e191eb69708ac8847b13f411e426f8e3a09ba187c50f186d0396072830e8aa31c0c2a8436781a61eb2015c02b06cd1f762c087dc911f15e45674323864623f23c1c461111d162e154858a8aa317fc3c142b3856615421b3c01d06cd015e0ce8056980f0f947434c038bf22e724d7c651135d22e600793968e1b30bc45c870c979b0d1c7428a1e9453289c5148a2a977f2e4c58c8a29171d267e373899e93eb131c25789f4976b01847b64bb38dde0cf46064bafa17e305c4484adf86be0d7463641938726064a514c66714512b262978c068aa707042a94a7b8bf63d224f2c6ef0dd24d0c4f2493198a624c2531c305117d28d60b381b709ed22fe6338287134d1dfe09584f6890f1bf4243469394120d2451d423d83aa08f2243c6ff0e022efa13fc6f51e59097645f825d090e09fc349850d0dee047438e8f89248a09ba243c25d0efe0474349827f0e3a09bc2438eda84ff1a4c08e825d0e3a09fc137877f8bce1dfa13fc69304fe271c48d427f8d264e6451a849f04fe1a4c48d4a358d2628d40078b42946b1a4c4408ade925b030c48d47ab8cc246da349c6930c0e1804306825d0bce2a7c3bfc57514fd0a4614886ca8e870f941ec8f568d273a0412e464b8df61d0a12ec25d258d0aee5648349144d097615d825d138e192c3068eda8c972ecc52542bb890e09746f089c70bce195c37a873d14ea29ec806834f0efd097638e926b176a1c74935864b0d26196c12e82bb184e302c2438bcd0f5614442928c19068e24b451a42bb84ba183452b425d85761a4c5d7811d0c02180c531865b1cbe179c39188891f86300c514904504ba198c60485b508ea1b1a601c6011db52ebe24386938d262ebc5a146938c02180c0078692976b179c32c88f0975f18343008a56975704048704b89a692468c3a84acf87423d1a345d2d10d152b16048841c823b0d6c08e4aa394ea417c10d84691ff92a5e2ba936706fe1782544c68d0d8912ae1d184aa94ff0e947a34a798cbe057a53bcac50692030c51142ed819202dc176468b8d16090a08ec11d258d12ae2ba83ab0955283e27e823c8a63195c2829230847b14c42b0411d823a125c11e453f836e14fa09dd2d102751a2e159829a847f1c64345823f0bb908f697b8a0f047a1c7408e89c70cae0d2c19c85e7023a29e453b4a7d9b7e05447444a79874a49446f64a7783c604946df8e89063e17e44cb4a0f8e3a047426b89098cae46da243c5e7046108f638e811d141e2bf46f080550aea1c644e386f50042179c1d283a1099a01842f08963047a13a401a85390f2a49e4830811103c6121c7538ddf1cd2265c0b7860d121128c605d80cb03c9283e57e8de100aa15d438c85e70742178411e82310435254e01085e70fbf196c63386cc823b04743ef4931946231923efc7df14fe1f7c5078a7c823b0d2c08e48818c02180c3494877816e02ec29f4865816e4e3240fc6f70de112ae37b84ab13d51a7e33f857d16ee2fe22edc64f0cfe1b12243cff113fa209a193c35706b2033a185c7370d99047617e8acf023a1a1c15d8663064e1a7c28892f710e1047617e832706161c6438e869f09aa1bdc38e80210bce0ce497b881f023a308c2ed411d8a1a1bac08e84868d3f2b3c99483270616) (ReplayFast.packedGroup 6 0x126024850b0dee3fa402f404986a201240f78b5f1cbe35345a641ef80be19848db81ee872b14045668bac85f31984280840316ba1b8436f84f323c609640d88ac5043d07be02f8dd906a201245158e5f16be252c5d68b7d1d06273202fc04906a23c92024c4bf0f5642fc44884bf00be222c42592e309a2213c37d884d0092198460b82731126211442f8833103a25845c28b5b12e20e542808b5b096e27240f787a508e21444228845705f213ca4b0d0bf00be12fc28386610e7a224460b84d10e3a2ac2427c05f217e12fc4488661182e289c268c66109830b8c4278663169d017e02f8dd8897f2e7c85f88891f861bec25f9253057512fe512805f9322130426884bf0ca642fc4448fc30df6162413789610a164b9459a805f0a2e1f9c56d8b1e80bf2e1402f8b810afa2efa59ad0bf11221d945bc8b7100be11145ba86b515cf198c3b14961a17e222c40e871d12c2018459a931516622d4a4c8c4c109a212fc32982e3236e42fc4448fc31116207438e8061166a26445738b41072e2d4a59acb3f262a2d42260c4d1097e2afc5cf84c095ef359459a931089830aec2c4826f09822cc457b4b9f8b123a045cf4ac1958205ec91c4bad880603843758bac897f194c8db8dab0a0e442436f84bf177f09a4341927503a52b6e5bc8af9170925c65138b7916b62e1425b897115b64b5a268cb5d0dc21b7c2684adb82de48e2558c335024a07bc648496196f225845ad44d184b2487c33184d08d2b09a43b186950f9525861cb8ada91630d94146c34705190be61f482f88bcb15f44f543cb8c9e2ac415c85e480bf42fc448876510b215a402f9223079622c2296cabd0692286a11ec4fd1ac608f42b086e30a5a31b2369c5ef0da5160e12789608803160c20045d788c2175a089c78302252c160258b04977713f42b24bb581c62f42531c02914c52bee06182ba93a7193c4e942b5856a2bea5d6cbf717be2f724b0c42712c11526288854880c73ae4031420389fe080c91b4b9f897e234a5c5c3350ec10b7e16f86c8944327ec8524991a102359225fd0bf111612fc8d093151235137e19a8a20846f20cc40e884b23ba264426f8236942328441a486a0967301f404084f68ecf12ec3b3470b81b21c2a59ac66317752cce4448fc31d2a3cd49388672966311145d645ed8ca217b2593c34915692afe55f834914392c663408bce8f3f07543cf44bf933212fc8d0499993560d244cc44c19236130457bca1f15830d24560444d81b21132577c40301c1098e134826295d7100c12c8a6913a92b1e56390d695b712ec8644a8b8bce259c12e4991989a3124545899115dd2b3e18880ae946f30041024a2f98ce2ce2348c691179d288e05b929c8bcb1a0438a857d0bc90a1616782848f871f0c971440b8742102a34bc6990d2e033a474c64f25a50e3e2f7856b173e0e3a026c4c50099215e328824511d2215a3a3c2cf0e8d280659086a293b7288c0574883887a1d42192c03d0649146e4ff8d9c883f0e1428d402d805a0eb420f440991062502202c035080a10224e7c71d0ada276a2dec5690b79220e3758af68c7b14bc31e8bc8838f280444181c7146d267679c866f173e2282441c9cf140228ba3e5c9a706c518e62408638873305241cc41c5838a267231cc9590f9516162c28ba10c7201fc4414ac9819a425a55bc83d0b1d0e46377839094d302e405d86a68c7315cc5d0863f0c7202fc5344a9b87ca31da548c445202507a632981e8940307040df8be8838b28040e289ce94f3432c6344a698b06220c7ff86a6880310048ca49ef93de13d248bce8d0296389247dccfb1af9098648b826111f6144c6314a458cae169a51fc65300492886312926b144128a6200916e8c5718ac9854a238c361ada510c4d71769281e75283d51d3d24364868151029636224f9c031075926a626384c3153523fe7168e3a91fb39040a48dde81db19fc3ff80ed15611a164d4868514d123a615c83bf179d1e1e0a48e1c829f3bdc0a78e04871b0e343c380d31acd191e77883d51de90096012864691733fec2e38d729107191c324808117411f263e489a090eb21d4126824f1d8521d677582551d6d1f2e02983ac8f9329045228a07084228fa3cfc1dd16111e7676383d51d91088e2ce82228c57093c78c862b1e651e3e2e5837c8f1b02e406481e081bb037415382d50fae1dc43de8b328e8730243e58a2d18410c4618888748137026c1f283dd1ea51ade3a186b6839f073c47f8e488d6f3da41ea8f5c87231bb41c8468582662a42210c117072e394c990432b9ebe3bf42d88f74845f27dc195409b9ed20f847a6404d845e23a41d2850b0cba2b6c210804d0d0a3c7404d80bb080e4082316c50723d2220c181909e8adb131c25789f28327410c8648115032514ae03f807b053d14362b6866f1c710bce32f82f285f347e417c91ef055a1f22262c3a5155d102e32e812c815b3764056840b136902b6056840b098e2c3a205c4c50816116c4db44c5815a131c612440b898a102c56944c5815a131c76d840b815a102c57587010dee13142868a791385143612e87211116217c2b5884d11fa3f52262d2bf1381102e05684c5097e102a262c0ad0a1a1bdc32f815f098a4aca286c0ad0a1a1bdc2638f8904dd02b66ec852b015a4d34586452b8a5618b40568c228c5b1adc316865f0dea)) (q (ReplayFast.packedGroup 6 0x2b2e1ee8ef4958b190419d8d3b0b7e4d12558d13d1ca11e460b681711ca2040c3c84a9f99f6010c13982791d622a761f78ee295370cfc7284a8d9ce602dc53c4a8789ce05445d58da694f721fc53cc4e714e705445174a65811209e419f8ee294b7139c517ca6b1b4d28a67288da31c0928966c18da68f7f39cc27381510f7e369a510c42701be112440a90a30ee22db2506cc970e79026604c8f28940f15cc7ba48dd82ca2372500c11d23b9030e0f980c293ff1c4c30c8f9c88cf478c9ab84668d77111474845e1a3ea17821e1c9830786025435d45718cbe09a42b8440582d210124fed1091bb127ce50b8c4b16751e963d2887493df12c482848ff88da0f1401890d511fd238625384a11381146e23c83ac87331bf44708d4680070e64001851a93d3007462841f5940e0f640fa49dd8d5a112a4dac4d90a71005e26b801683af075c06749ab94be2e4456549a7a4ae2e4a4d2c25d1f9121de6e18fef10ed102e38e840a8d2b0fa43318d731bb117862bb8b610dea2eb41348b7701c228a463f8eff244e2efc4d3869518b61792239c6f3061d098e32f857704c608a2160c5750c2a1c442f08ca9019a0b041e0847293430d6c1fc41ff8c9e09a4171887b10ce07fc5df47478c121d1a4c8c57d0ffe3fec52d497184ba48aa166c2cd17de29cc1678ad692c309a46a042198432085c01a4943962e2c4458981471369250606d806e84230844597493ba272250a498c6151bf9240600780ac8e8b3f0c3a247b78f6e24c462f48b1a6921b1244ac50f15a1220e280865315de2baa238d2270dda0382229c6e30685051e250851d08a6051a1fcc6f5175a15dc4f3826916c2100463f82c3244e269c2388c5b07f1220612e872084271e5c10988b290f3222c44488331f862bda427c5c7254d080610080b08f2f109444344338f2e1ff424a84331d5e085241fc03f00d2393c06d8e76906f30047fe47b7926229e2314cf450c5238642468e148f4b1e943db8255049e37d23facba713f90e2e1c58b888f9b129c2568a868f4b1edc2488a9d1bf11e2606691048ebb0ae44c782988e53006c4f9470394ca04cc54642f181d60bc236dc9a1068a2692354cd93029237ba0dfc901038206fc5e5469f8e261cca34bc7291b61180e0f8812112c62832300d171254e1d422d4c3a50b5117ae28189ee866f1b9c19b45db823a3f22168c6410d510b3616882cd15fd0b4652082d1153d16ee500910284c30474130457b8cbe15ec10b85a68b43140492145538a3a154a2b8c5770049154e3828f3917c616ea2a0ca9b13b914fe13e8f1a84b315dc12c44df8a3a134208fc11f08da1682268c54f24b620da25fd373100912d633587888487090c60085d288730e841d489628007000c4ff82811b5d0ff69d689aa879307c43e6439f8bd221e495a436385fa13a21a7cda313dd0cde37586ef13d10c061f48e9085cf12d438183b50a3a344a16fd357090902d690f8259016a303c43281b1131109265db91be847b457c6ec42378192032c35441c3801e02b4024850f038608dc04c8a8508ea3e2211bc1c3001e02b411b85e70bd6180c2ed8a58846f070c00780ad0ca6012438e823725de057c36f87f5047a2b241b181b7190508f6329815f0dbe1fd471492ef0db508de007871d009202b40e18589047a188411b86530cfe225494886c8847b162410e871d001e0cc402480ad038608dc57982011d9a3af47b48ac9112a14fc9488f710d96152c0518e8c846f143c47491830dbe46ac41f835d067e30520e1c1c3046d025628780951eed08de17d800f0b1208dc38e8337015a09bc31286b701363fec1cf846d2436001211bc71d001e0cdc3ae871d0b1218948608f6c8023329c008420185be1bac11e41f38ca6143c7c982de801f0124007825d0402076c38e823703e50806024850f001e097438e81f31d02492419a84d700c233ca0f9d0c1001f003c0e1c6f7061e01220c8c1c31105003e024850f03e6003c1b7930d04023cb419f81fb06024752007c04903e61c7400782490132143c0c882e3067e4c320f9c1f3001e030c02441f38e3a003c0f9824885bf100c49c423d8a1e100c12c8dc1146a15020f9c65300921c748128941046e07440eb81f2846f194c8128941069e08dc05d8b8a846f0d3c4a0865303e7074c10f8eec801f07cc024871d0b12003c31282371e59003e024893b0092003c0f980490e3a162428791090c4a08de19a8cf683e7012496e81db0a1e162432c81f30d7e127c11e82df0e4a08dc44542df961614cc3a782de847b02641e48b4e846f003c0ed81f3093e196481286bf0a1e1fd40db851125ba076c38e833514421d84173823d1b2e08da1cac033220109262c484de809309241ca804914f50e5602480ad0d3e09242f580490ce5092602480ad04922fe45b48395087219ca1cac65304d208ec04b8091080201ec63f89a715be1a5c1fe86488493012405683951e6a3d24124845797f2198c33587630ce50e5602480ad0e3a162422b83950ed209a4119919106be0ff45174395809212fc1ca8e5f0e4222247e18f35015a13444588b2b15f22c32268c0ad11622cb21cac049097e02b41ca8456897f012405684570a0e09a47c48ae10dc61f2a238c2690f95115e0248bf883df14442b84049809218042f3858903de08c413741ef9102012202fc4450aa5) (q (ReplayFast.packedGroup 6 0xb1c6ab80e71ce6055477a854d00462b2c02c883f05df1ddc40c879715c10b1e02e8ef7016e0eec1638eef016602ec01180b905de39cc63a8ee500ba3bdc5658ef510fe33ec3b6877704e60a0413c87f110323ac4771909923f63bf4313864120823bca163c0b30176008c05c82ef1ce631d4772805d1dee2b2c77a83d310fe33ec3bb8273050209e440c8eb11dc6426402a88c723f63bf42ce8641058e13ae2128ef287a7017477b80b70777053c0a98a2e876f332439e42ef8072017477b802315963bd42a6875b0ede1ddc3bd881915963bd406880b71b06021c2248da7084a2b32164c7911b4d088e1778e5080bb01746ab8ef500ae3bc42138023159602ec05c80b303d239cc63a8ee5058e089416482231ddd0b2610680b3017602e47398c751dca3bd421382c70bce00e456580d106ee0b243be878121461fe440c875707a60e7445a844b0e1216f441e8d90859302ec2ac803901a2021c0b681e306a2374a112cee51d620c948678042844716740578dd283d3355c01c8ef5084e2b2c06883b70efa203440a84490a8a288c26c80d1016e360c04388ab15ad017602b8ef100462b2c77a80d101d2039c77281e900b23bbc027805d064a01a4464803b1df6369c24080910445017677a80571de2109c56580d10eda1ddc40c844b0ffa008c02b80e703d2016477780e91dca3bd477886ab0d623bf48b285ab21fe1034779405981d23b9477a8ef1084e2b2c068803f00ba388c03485ab0eee1dc440c80590d561ac48b28efc80b33bd40738e7301d23b942138acb01a233245f8844f1de615140c18e5100ea066402c88011dfa2b1477141e9950e39ca02ec0e71ce603a47728ef5159602ec05b80b31df624143598b490ec2089202bc02315963bd405d8cc923863bbc02b8efb03d2355c07489051dca474c359877500ba20b477992470b56183c308811d038507a666480bb0046015c77d91c315963bd406882c91dca03ac1dd84eb1dfa07a492393951de61d245f886ab1fb913ae21589dc83d3020c0118cc90ba207a420c43bb9ce6205440987710ef629ac51241e989d634ec0f48a228593008c77a8cc90176015c77d8acb058a1acc8b8837d1692175436540578f1e45c2011cef5017602dc05c8cc91df210a4011854b1ce631740758d571dca015c77882c7109e0f1c4cf9000858f2b2c77a80d11df622b4359928e80af3be402b8ef3016e02e405d8ef50a9639cc62e8d5700e603ac772842915960b1c139828104f23ac477183ef23f63bf431382a90d62162c44b85210cf2205a163c0b7017202ec77a854b1ce631746ab803901d63b942148acb01a221b43be878121461dc440c88ad10de0c9422586ab0592226c28f875707763bbc2d5859d0c3d015e77a854b1ce603ac77280b7017202ec62e8d5708522b2c1bd805710da1df43bc90a30fe22f4c28983f080af3bd456580d1017209cc14082791d623b8c8fd862707e620343f88771102221bc167844a80473bd477c84291596296c77880231aae164473980eb1dca00e402b8ef315fe1c2c1638e2e80af00e40758ee500ae3bd42148acb01a21124717881310421dec436827304f22a722c8cef508522b2c0688591076f06e456580b70e95015e77e80571dca03ac7398acb1dea02dc1db863f110a20543a5c77114f518fe02b8ee501d639cc77a8429159603443368591159602dc851877111f221fc5398e04876f39cc0398af71de9015e77a84291596034415480e5102620443bd8a811ca200e4532402394b63bc477c8acb1dea03a40738ee51ce6015c779807900463bf415486b11769008e779837b01ce39cc0748ee51dea3be4565866300460edc7774023885200fc3cb8e2f102a204c011825b04aa1fe440582a5073a1f0c82043b79de601e40738e73033a03a47728ef5159602ec05c83b71dc60a941f58bb50b561aac53486a322de02ba1dbc04f1de603a477a80b9076e0c9414591fb118e16744d7432590420c9475843b786f63bd42148acb01a202ec05b80b919921db43bb87fd103243fc1db844f0b5612543558a690d4638143a5863f13c1015e02b877710322a6a02bcef508522b2c068805708912a6e5658ef508522baa02bc0e71ce63bd42148acb01a2204402b80e91dca0a9477182a91dfa2c2c77a4a5b9dea3be42148adb14b63bcc54d8d5701d23b9415482a5162e3bf477188150ee22c2e048840d07de3bbc410813e95373be477a842915361e0440c8b1695373be456d80ab1dea10a456580d116163b940758e731536369c0a88179216621fa585cacb162e20543b8886f058e21b254dcef508522b2c068916914d72b2c05b8a6b10fd296e77a8429159602dc58b881510261dc4405877b15363b9407480eb1aae39cc6c18a5b10fd29ae53584e695373bd41528ee315362c2c7774a9b9166136c54d4b0b81764782456c8ad10dd2b6e77a8ef908522b6c6ab80e7162e39cc77a842915960344408805780ae2a0458584e6962f2b2c77a8aeb81a2112202bc81510221dc402b800100d12b6e77a8ef908522b2c068807315d638140d18ada95d73bd477c842901a22bac5408b0b9b46394257fc0391dca3bd42148acb01a21c2c224827910223b8c5408a9a95ef10a402b8aeb95963bd4068911695c33fec7794adb908e445a56bcda7159b1e447794acb8c8e02ec56591e11ddd) (ReplayFast.packedGroup 6 0xa40b68d5700723b940428eb1104244948678d84810b00a40b68d57008a3bbc01c8ee501b2015407288ad0ede1dec1b380890109039602a859d043a39bc986405d805205b46ab80451dde00e477280d9001a39cc0a48da700a605fc728819f00ba3bec48283e51b0a1dbc3bd912506ce021475880899dc609cc86d405d8902355c01c80e51de2191c04484270d560172072cee500e6058c4a78efd1d62208422340899aae3bc432380890b8a187c1c085ab070e3bca044cee51aae16742cd8eb110420a8464d4029808a3bbc7728d5701121aac35886b31dfa3bec0b18ef10c8e03940148e050292369c31c859d044900a60068e730002069c0f080f91b4e27cc3ac81431b521894311802f005212aa07cc10112bd02260228eef0112039677b814f02a635746d3408981123bec00080451dde00347398cc901ca01944108b490b3a18e46d381491c0a069c0f0855b1f120872072c00d1ce600048978ef90852022477d80451dde3b946ab80d900e6039432381631dfa0aa407c85450ebe06840d18a2881f307840f1819706ca1f4a072c03901b24a3c6c2408980023b946ab80d9001a39cc2f3874107ca22b45a487770d962064044912f1df210a422540898042179c0a78735034e2a0c10f825c80bb03647fa8086808b0f74022805b801a39cc66482b4808b355c772805b0ff23b946ab804500b71df4406881510da010c45a827304f23ac477e8ee303f60fbc15e82711de6189c82040459dca0114039800d1ce6428c3b8886f115a474c410825500b6369c028805d01123bc420d8e0501ca162c4278efc81cb04c459e40899b4e00347398377084e0ee457a8757073a1c2423585690246106c931817f1c0a2154728819f0b1616f202ecda7006203bc08081031c0a39440cf858b1dfa21f47788377084e0ee43ab839d0e1215bc55b85bc80b700347398cc90292381402d8ef100b236a4018810d20020f1202dc377073a16244c18da880af36a47024023885610a477e8b071df100360dc84e7036606e453c4001816602dc00086e900ae39cc02d8d57004605b400681510f7e369c0258602801b016c6ab80e91dca003477c80571ce63bd456580d1011201747714089833a152c2148077054a23344008bb50f661dc40e682d31281017619d80008047016c0118d5680b7003477c80571ce63bd42a584291596034422488130ef64a5402e8da700ae39cc02d80b702da05c4111405d9dea003477c80571ce6152c2148acb01a201040bc82f7010d015e0068ef9017602dc05c8c5d01d6355c772805d1b4e03943d3808900ae39440d0817501e60562044c0e50efa02dc05c80bb18ba355c01c80d10111039602e8da7016e02e405d8c5d1aae0004565877110fe052402c8e0480bb02dc05c80bb18ba355c01c80eb00b6003477c80010dd21bbc5658ef50166332408282db1ca2068402e80e503fa1f141ba80f9120a088410d85890b3a09cc77791c10ff60e7207cc001016e02e405d8c5d1aae01cc01c80eb1dca3bd40068ef908522b2c1c682a50305039605b80b9017631746ab803901d63b9456580d110423ac443782810ede1dec044405d81d63b9405b80b9017631746ab8acb1dea014402988211d623bbc4378281219e470202dc00d00021bbc404833d000101660858da88047000405b80230216385a011cef5001a3be40738e730a9603a47728acb01a202ec70284e707b61ec43d787b50ee210cc40c883f00463bc40728eef0a7a171c77e400d80022b2c068800d1ce60b1c02e8eef00b620fc3b687730f461ecc02c8e5102aa072c2a28a2309b2056c07c81e882ab05546ab800d1ce60164728816f1b4e012c00081050592048202cc05d1dde2b2c006805b107e1db43f882c900023bd405b810f02d636d402c415580ba3bbc565800d00b620fc3b687f1059239cc0008ef5016e05c40aa8e511de6043c0b584d911650b260b6805d1dde3bd402d8dcf011e355a163c19b03d30c8c702415582f20b2202ec001001a39cc8e18ef103d203a4772805d1c0a066c77a842701a2016c02781550ee220040c1c33b1dc505560008ef5064a008c0fe927e80bb000408590e080b72a34006c0010dda1ba405b8cc9001a3bbc02d89e11c0a053c0a4855921ea369a02dc00d1dde02cc05d80b918ea3b9405b8c5d1aae2b2c43f876f0ef600e400086e90dde03440598cc919f6010c043827300ae3ac40b68e5100aa452c0ba8c7f074625646d3400d816602ec05c8c751dca02dc62e8d5700021ba43778acb1dea0344664800d1ca2016c6e78cfb02ea09cc1408da71d62041402887c522960dd42c48e0a80b7003472880b7017202ec62e8d571dea01cc0598c751dca000437686e9159633244f08e05029e067c2c5831d1df9003605b80b9017631746ab8ef5016631d477280011596015c4368cfb0ef200343f885591446060c02cc4d900b10036006814e80af000437686e90dde332413c805680b322cc779405786823b8a011cacb10fe25046ab80e91209003617e926e80030164777805d1dee0b1c6ab80e71ce6055477a854d01d23b940118acb01a202dc0598cc900ae3bc421383bb1dfa0aa435880e5001a3aa44088e05000200ec01e88470286369c758819902020ca472883850f8a13b402d43bb858e355c02e80e7004602ec3a7846317764ec202cc05d1dee))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc878845c810b01ec02e8ef3085a0dec3fe83b900f2000442382a3019e110c77e866d0895010600380411b4d011e06d800d000e369c777804700ba3bcc0318ef1085a0dec05580850ede01a2055ceef00ba3bcc006854500723bd2042c7f31016001c6d3804700ba3bcc04283f0813f1fcc40588b3010b0e7426c8589015e14e2031c43f0782001c3c1806280df13642034057800e369c07780f100ad019e0848da880bb01746ab8411081e0eda020c179008101760038da702fa01060038da700ba3bd406c80071b4e010400692950efa1e4c08c40638042133a02ec0f101e628a201fc0f1092a14a410a4021807e0dfc2a28ef5000e369c006803b01be0f04065842300ba3bec1f28b870041017677a803f06fe3fec77983c10846037c0038da7007615140068cc9129e018c7f5881510261dc43bd8067104201bc02e8d5680df001c6d3844d1b0609cc8d58e7280c700fc77a837f24363bf41e080cd0002332435586b11dca0174283815d0f8d017620a8fcc80470dfc1e0843f1df2486c77e8423019611b477a80071b4e00ec2a2800d19923bdc1f18ea9167a1ab42478efb00463812010c0210002113c6bf86ad1dca031477e403f9dde15140728ef48073393c87787968047172c2e089e0800f017401c8063000e38140808ef5007e008c055403f8a0a106c2b240079dea00fc0378ef1000e3bbc664809f0856226477e403f800e3bbc0318ef707be021472880fb1ce6001c77780631dee00e402e8545001a00fc3b987b301aa44c46ab40fb800e3bbc031803900ba000466480fb1df206ac2ab8ef50046027c6ab842b21423bf48a78989163a0b7c58240fb810a39440318ef700ba1514006848f0f821e84801882f0ee613242358039001a21fc055ccd31aad021600380630072021416d8b47024902160428ef900c63bdc24780071dde00e402e8545001a39cc01f87730fee13242358124810b001c031803900ba35c492a8124807f00fc3ad406f9dea001c7778427013d001e77a80071de2018c77b800d07a2021440a877100de3bcc206887f1aad02160038ef100c63bdc1e8842700ba151406f844880df018c77b83d1214602145e940079dea001c6ab80ab004700340318ef707c621fc3bb88190ee61ecc3b7877b01a600e402e8545089210a421584251df23bf47798db501022a7c7288ee501aa008c739400780c63bdc01c800d000242842068ef51de6109406f83e3020e2054409877110163184034806f1d62001c854828b07e624140b1862a81570dfc0318ef7001a03bc08081031c0a39440cf80fb1aae02ac09c87a11032041e77a80631dee01742a280df07c6021a07dc37f020238140818e51033e03bc0318ef7001a02ac09c90030ee621fc1f18ef480c7017403180fb020e3bbc029848121da141c32e87c6820f3bd4031809f084a2b8207dc05d000200e428390a100c603ec24086f881f700e4092406380ba15140068ef11dea191c21380df013e3bbc51084490b5620543b8806310fe31846ab8eb1082a141c2ce91570c41027e02e8545001a393c8778886807301742a2800d02da00e46ab8187030a39cc7288199013e3bbc77a80e303961ec43b88e4e813f00e46ab805d199210540af4087881a13ac224403980ba05b40838eef007239cc77a809f263a470c323403982da05fc72880390836381201cc0fb0072034c3bc8086820f05b40068dcf1de903ee3d19292813f038c00680392331018e006877110fe01bc6ab890514e21054031405d80ba133c77b85e300bb003477a805d1dee0f8c04f89d88157123c07d409f81563bc404f837f1dea017477b854701f7459c77c40f980a601f408188c2813f3bd402e8ef701563bc47778b47013e039600682ef1c9d02ae02e8ef71dea0f440428b3c813f15342a38e731df210fc7f64085891a124477c8bab1c09017677a84811dde0f74235800d007e393c3b787f315ea0e6c778837915c101160068539104e3be2006c00d1de900a60928121020e1212006c029010a00347398001008a35b2014c08500520034739804501f60004042800d1ce601140ef80e5013e02ac1b28cc90052017477882730e7a453c14a8ee5104230f4192404580ba3bc40068e73034e38140d580451df1039607c80850052003473981d501ca03ee83588db1b4e006c0a481411c090396664802901be0d9402e8ef1084e453c39e8eb1051e0a5407240f9801a39cc000808503c2069c7028029199205246d38fe920d5021602e8029001a39cc00081870316369c32381491c0a069c04281e701f23be40c580f9034e050c0a083530ac61d0a07cc1a721c230d40868353069e14e2072cee5104230c4771408580520034739818b19921cf404284151ddd0216014800d1ce6060472881871b4e054c77b85591df215140428ef309b6084a042c00d1ce600a40c58cc924750176014800d1ce6332402e80851b4e41ac33080e50096437a072c14f0e2e0226835804b030e44ac899408580ba3bbc0068e73029238140d380591b5200c46d18e511992050c19b83dd1ff645e41e28b3d1de610fc93c8ef909f602bc26d8c1b0a3a084a02ec02900b7332407d40458c8e125459e402980b6003473980291dee053c0a9841b1b4d00a60228eef001a39cc664805d1c0a069c01483e50c8e3bec1bf8059078a050c19b90008053) (ReplayFast.packedGroup 6 0x13444e58131138904ee4e4873f17d626ec4e0882b137104c62ba8615137226f453f8f4713760e4c3f689c1099e40e44c989c915222732091c4cb02462714094c6151f51048e4de8705137237b422f8863096904861a88ad301ca11cc4e540e58e3a039409089cd06b6070a090c71d0242048a025cb5908be2abc0258c0e81cb272c48080e506b62732072c9cb1bb2097437d90bf01ca22247e1864b0cce27244dc83971d0226ea091c9cb08b6037c4db4121939622ec0e18bad023a176c50089bf217e198c28b88890ec62ddc4e08fc3138a1b7c4c588af1391046e369883d12ed04664dc84af137904362ba85b901e22a8a085c1d3064e02b2083c8bf0d8d04061ad80ac81ef014462b40f19566168a045c59d07220862027c08b0c610036198800c803303c42808ad10a02486400c402d9e722f8c32640198a02196407b802d00320ffc09587a91a95006602786590a02006207fc9ab197103461fe89c2809f03c432c80f7005a03fc027806d86a22fe2027c6590a02107420b804f01ee03c401680ff13aa03a436486cd0202172423381690b56058c07380d107261aac39e81070d4201b4740812880db01b4659817b192901b60858ce319ce33546638c8f195a10b412683d502a201b481b410b82163314666827507aa0c4a085c24b03da0a9c11a87bd0fae0b6408d8cab19b2336c0dd83ea820f32f465b8cbb0b0632d2016c6590a02100c204843104a2095c8ca8649080a059c375821f09e6022c43b40198032422401641018cb210744ef89d481ff05942298b2881ef3a04280865901ee100c07880ff0e7a1b8c780826b025606dc42183fb1e6e0ffc0db86e31e02007403f83ad0c62236c5fc89fb0ec103fe277812a81ef1964280873d0dc20cfc8f140f18cb2140407b80f1146a1cf423a80ff05420a6c04889890d9103fe07886590a021cf490c80f701fe0a2c6e140ff88ea2fd432c829d01221b7436440fb815a3a6a078c0f70cb2140427783fb01f61cf43718475036e0d0c639809101e10036006800081f703dc1fd84ef0102196418281b7068631cc63380910542140490c898281ef140459c8bad0256140432c86c281e3196414e82a10c62099c53740998a1e198404c40e183ba07541aa83bd019d036e08b8b1080bb03d45bc80f101b62d6c8fa8a2700ba2e9437d80fa80bb03fc07880f71bb2098c52e82170aee0384328871d16d20d6c5cb813b163e08b402e8351066103fe07891f5057503de07b8b8501ea2de406d8b5b188a189c0788afb04fe289c0b98b6a81f73a0c4e440f78fda03c207ac501242603c2079c501226d03c65c78b6b01b62d6c2528483111620747f18b4881df115443c40e59bb2038e12e884c81bf0d2c00740db81be2e3c64e80da81bf47d406dc50b0dee3fa415d40d9a1b62f3a06ac6670311012e0258103030a0482062c22d0157150c000409f8cb21b22043c22d0001021612e8085136e08cc22d40858cfe2e3444a899880f716544e1406988aa064a003c0071559019e28188dc80c749bc61a938309e9016602c926b043a189419c8ecc80b34b2c108805905a64bea02cd26b05d6189419c8f30801b00345cc405798b2011e1618b62808b368412a8db080830c541b940398a921c1c60f402397320c7c0e48dbe80433c3c7d785b71f2d005678885b11f3100365f0832a800f19ac3338aa480033bd402e8ef300023bbc1bc80071b4e00ec00680df07ba393c01c8e0b0eda1dbc2a285890fe2027c05788b3145a3be2000c00106fe00541e0843f1df23bd490d846d008239cc02e8ef3001a332401080591b46328c19b8e51200213ec26d8efb07ca275a010c001087e3be477a80df1dfa108c2d580071b4e00ec02e8ef300f2003470281a30046008477282a920da2414410833f0b3a01548d440238346037c77e805d1de601e4771930b055a4cf43c2885b1016304c29283f48043000421f80411ce603341b782f126524574564401580423bd4000801502c60dfc1e08b3d087e0f8c77b84d52206133c02e880f00890086000801506fe332423680210782008c2e585c1074e11e40608046802b3bd477d83e51679000600a805b008239cc0d380010eaa077a00ac0411ce6016c0d3805d1de6001c6d3800d02da00ec00a8da900ae019c08681431ca2018c2ac8ef91dea191c0d084db01be2f52031c0411ce6000403181e6802b3bdc0208e7300b6069c0038cc902860cdc34f80ff0029018e1a985eb0089016e7028ef100ba3bcc0038da7001a00ec031864700b62f4a031ce051de212542488ef91dee191c0208e730ab206ac0038da7007601747798ef106f610b40068ef501be01a43b687770ffa1fc440c8c3b11560fcc225866509b24e1477e405b9006201c801877713c62862023cc7f0de101060208d57008e016c7774047808e3bd42a5805d1de6003401c4047808e3bdc02e8ef3000e369c0068ef50082038c2a68d57007600e41f1875b1dde1ddc40c8086808f3be40318647001a001c6d38ef90076036c034877710321db43d180631de23bd40208d57008e38140cd808503622ac2023cef9008e01046ab804f00f63bd459e80631de20174779842d06f600340038da70076036c034876d0ffa0ee438487771032127c03c8001199206d40428199058e3944084926f0dba0ca477e83850b6600d40f5875301ea)) (q (ReplayFast.packedGroup 6 0x23942a18001045a293a016c02d1fce036c530822d11ca413c055402d81b61ccc016811b016a00142538133010e236471040b584ee02d4504411b805a09dc50d80b5822e0012016c46b01b61ccc39a85e70dca1b9c4728fe7209e1bcc0cb813114a208b40cc861909522cf45b28397023600b46ec864f016a0efc54940b59e2602d429c411b96ca4c4c08d866f16ba37620ccc19716d604c423587330dce3f9c15584a909a2144498985a1157a0d249088a1a832f036c827813109421474002813319963daa0c9c7330dce04548b040db8e660454373916101b623947f3904f14262c8c58d827718aa2c7c335894281b7413c06d800481c70f241e0401180224bdc3f689ce8023376417d87ab0022038c104819301c6004455e84b3136212644d940118b12004426380ae81c74bdc38e817912020d6c0c9819701c61bec24e4197893e0e4c31641938326097438e82fb267e011c24f845f168e37b41c98c25093a35542b6419393ea30920c8c55b1e090626209918a830f20843968d8c80a3376412e92e2809b223c1ca4029874a01344cd80510051048608e8720805715d430a83550cfa05042d2812100560902014c029091506063798fce826b17841a8813482fb05040be414f85a6060208fca4f022e282207bc0f70d7a03dc4ff814e81ef03dc4ff86190cae293408f83a5062103de07b8619099e0cbc39886e514fd03de30c8657099e38a42d48493046203da0c2c6e1133d060e38087468303189c4b8417f93021d720bec575126105e602e8ba282eb15f42c24173897a108206ec24f01b905c6187816fa3ea2d0a0b4cb6921b61a420a0c6150281059e08e90be82cb0a1c3664107959227b456a810682c73c848fa83f882bb1674209883a82b7052471f4159a6e235240aacae71bb101a640e883300d1054e30980ec829f185c6f08141911e0b0209ac27f134104c652a8b410247019400241218e22185454b85a4820b23ac50340f9865e1daa051c65b0bce2a244a94057820a1bb413f83a505e9012e6ed83dd1b8d001e556800709e1011e2978047166e0d44080805700960d4474d40578f5a011a025c35b008e28f427e83510a5e281459b8bb925c20ef434e804b019e028c581871500ae31745d986f306fa04845fd832f0de6127c34e88eb0ed6179c2e485bf015e11940e7851b1c8a00747f488210f921b6c1388002814703ac581404b8352283a023cb0325c214bc27e80a3009607640bf8c0d09ee1b9c023819100ad012e27e852f0aba13f4297804b0dce13cc92386e501460d6c0908d4506a20ccc092895f10a603e406b89da8097028c27e852f1a8a0d4451e804716c6206c092895f10a6012c351412197720492051c35b0145046619c822e81474b8429784fd0146046437991c70d3631ac8188cd68233028c08c835101462f1c05692e10a5e13f434682c30bfa31ac19988530efe091c000893d1b46048208ccbc70a5e13f45b186e7025613ca051c119024614bc05180b90176039c098863d0b7504c627e813116c6481c330835100b104c61a886a3150a0162051c1a906a24b842978131014610f46ac81de826306a408c812306a22d8c3738c0d067e077c986852f06a2440c02c412386a24b843c48c6a8233125c1a8852f09fa046427b84f30dce011c5b1833f02ca45bc40d86a2823313142978119220613f47914119892e1bd427e843d023218ea090cdb11b02093c342411989fa3c142978b210d320d44056905a81cb4dfc9bb40c7803214c2042c36d1fcd0016002835100f700444e191f515a500460908005800a02144e489cd13961bec4d192df11123f0c07289c300f6142c1d2865d025a47d400880f9137e26f4063922f04161a5207cc45f09ea2abc1328f40818f26f40028085139227344e586fb13464b7c4458833137e218c7db4011810a272400289cb01ca270c08c807b074a273437d89a325be22247e1888b1066182428888b724e6198c6ec8d7300960fa44df8fb71379001604289c9000a0fb404289c91346031c4e185ff139a26f4382807b0dee141426582d7060615942888551138a1c444dc85d702460e4c008912d2496117c07c84f9181e0fa49208dd8802327344e180851392268c2888551138a01ec45d80bb0022376485687ab01a1048e1848b4720b9031e002807b010a272409889b9088a270426582d7074a175c8d18308800b27344de807b010a272400289c3024604c44e08141138900164d1807b010a27244e680c71bb200144e28551026a218c5f583930a31031e04289c9134617fc4e689bd0e0a01ec333856b018e18bc2888b8310c5001604289c9134617fc4e689bd0e0a053c4e08beb2636407433189d1000a0c044df414f87ce02144e489a30bfe16244e686530cc23764068863682834c6c26f407b939a05044e580e51386197437a8fcd00f505064de89bb1372083c0a089c3072e053c2c98850829f273404289c900f626e40a089c313761bcc2838ead13f905064e6807b0cba0f9a042c9cd010a05044e1849700f5050603d80e51b36272a042c239010a272a09dc67f132102160728909138501ee09d89bb137a23844e089b9099e128c449807b1396039482a9319138627142f38085151501ee25188a711e6198c81c89c505ce0e5c03d413b937626f447087050e7e2fac4e089c90276270c4dc84450fce) (q (ReplayFast.packedGroup 6 0x1e432788f1120501e6038888b010201e407287010e4218344b6808100e601c444580e50e021c84306801112de24dc2be88a11a920d143318b7712150396072807900e2222c4ae819b12b5039603c808100e2222c3048ad9217e257203cc08100e2222c69e807900ba020203cc011010201c4445896f034101de0b3894880e304dc3d581371066060c0088071175901d61a28072802301d4040825d1bb200448fc40759bb2020412e807500232184446801080eb0404040807306ca02b403a80e5129101d6040807306ca02b4080807500f201dc4ca8167111620cc076897f09c625e2076c0f5010101de040807306ca02b40808193126e01e403b81990d9e04844458833033a03b43318632833b01d403c898d003225f42718974833301e403b863481db1964040807306ca02b438c80710dea15d46f0861315fa08fc07885dd0fba234421c84e901da190c365419380f201dc6b74101810201cc1b28100826f33f403940ed8102097403c8077201604dc7934073833a066448c80810326003c076898d00e6067c0d0c3cb126d01ce0cc80811232064c00789570e0201cc440419f8332020448c8193001e03b44c689570e0201cc39085f7015d03b648c819d0332064c040800f00e642fc2f3825d01da24dc2fc88f68333067424b80730102067c49b8de30332066c4b68fbf130d066e04086fb02ce066a0ccc0811206059c0cc419f8e3a1bf44b78723000a26a4526419d833a01cc04088d51f8225e20cec08100e6067404086ff0e02064c4a8419da5be1c843038a4c80230044392419b81021c844b785e704ba03b449b41998102293447688f50e0248b2039c073127e0064740888b1066060e03a8079033101ce48c81930102003c49980731116060c3558071026a37620c1c85f196101ce040800f1116217c03c807700e648940c183511319060e483834923ea237a039cdd9120e0204007888b1266245447385770fa220cc3e7808100ea01e40c180730cc6083432280d70806066649091ed1251064e1a5891880e701cc03b828481cb020403c80771daa059a040c0e5123202040c98944832f138479641938326313a08bc34511c503960728945032603944a2802d093e065c3e8800511be455c08b84fd208e24a20cbc0e5128a00b4265892083271f443dc40e58326065c4a28929005a127c03a8079000a249448e84590a2643340728835122a20a419689ef126e31bc35d893e832f064c4c2897b06a2261c1a5895512e600b424f80750a4a208c4654193928a1f447bc4177823e00120abd2d900fd05263348fb902ae0fa4238414782ce10ec0f982488183325464786b1193102fe6d881491c2502061a388de80ff01fc04080bf0182251a08acee90d5103160168bd6816b3a6c0248ece815706f4110407b826201ec5e681c11429021649e8d8e80c7071c0e240458da2403a016c0630fda02140168005209e0114031850702ee1fd41b880b50326051c3798115131602ac06240858326018c0a3802d0a0e065c092899b209e01140bb8005016a1bcc08a8bc306e2262c0558b0f156a12c404240ab826601940558df8832f413c031850702ee064c0a38005016a076c5e187ed022b019464f8ab880c700b48278063186a00140cc81150a1e142c0924115a4d21bcc3c58193043a01148278063186a04c400280b503e227a408a819680c71bcc3c58062810b064c0168005016a413c1b8906b10ea0ae45194063805a0214280904f00c60014101812503330db43fa40858de61e2c022802d000a04c42568193016a413c0428c05024a27a4434899b032e0dc43c6824110e9065e2568bc30d4231ec0e08a0a810b01140168005026212b40c980b50632065c3fa85d718fa0dc4803808507820e943f18629043a095476f4193805a16840c092430a1e142c0c98319032f04940228005026212b43fa80850fc623f20c9d2430a1e142c09281810b421984002904f0de630d45118fdb0fe905de6518c350abd051e3f6821c82370ae44c7829a822b02d4022802d209e0dc43c6900704820f043d240b5822a1eac05a8692822b02d45048115008a00143e680b5023e04948278005149204c409981c11b0e328c6ca4115800a02d408f8125008a413c08a8a4f149228240998dd51b0e144465185070abd04560028045094e293a06dc29721a102d637991f5061e295a022c04514a1017e261805e81572d241678ab8810f167c10e4045800a019459e402da09e2394055802d028e2c4a016c0ab005a239482780451492293408a8004808b02ac01688e5209e001405a813104ee011404380c580ca2c3a022c24513d2011205ac8e5209e150c062873501b6186405585e70e661b944728fe7209e021c62a8a13164e1474171865b17ea02d46ec8553133a2d0a062c0ab11ca3f9c82780c51645036e06d904f161e048c52440db800a413c7f388e5005a02ac08d80da828f0314528411b823604545b783b114a10456099811482372d341d88a4c81b702ac472904f01b62c7a08ac3b5096223fc7198c051b9901164c0898f0089036e0628a5c816b07fc341915316ed02ae4728b4502462962016c8e51fce00b4055819317362d5c05a80db04ee04c4002814702ee08f206dc02d11ca064c18f40b5805a23940c98c55063d02ae01688e516cd00b639981150dce458401680db209e) (ReplayFast.packedGroup 6 0xc9c08585370019004e00b865f00261bb456a803995120d7c3ef401380f6005c24b865f06be00e4095801280732a2429d4013a652005c616865f092e022c1ad807b0b462a2429e835f014e2ba4120873f04e61b3405182e514c6319c8618adf028a01f413f805703ca2434009892f007e0cc401c8075010a03cc73d81f51d42136c59f40f381e63e9471f8f971aee10b411540f38a96150447d40859cda39342a58e6680f7005c1ad82f3011631c407d4075892e03da00bc075002e167432f807b050e0a2c04286c880f701d400b85990dea2b0c8b786c12062103c894407580ea01ec08b827f0c26022c1ad8b3280f7022c30c827f1d3500ce0198a4a80eb09fc04580751e420fe203ac619011609fc07d407383ca040200bc65f04c61864309808b092e1bd403a857b148a1a2c37686e500e60d6c08d838b0f560cc400b80ad00c203cc5768b9880e7125c045827f0cbe024403a8a450dda04841318579018e186400c85e7204201ec19c807309ae018415b8a7d1062477203dc075148a098c2bc80c704fe4084092407580ea125c1d286190116098c30986f506b6046c0c48331015a05fc030890f14bd01d632f852b07520e8463f83a50c32022c048827f092e048419c807509ae01ec7444121994a28c43f281e506b22b92048c2e51cb5005e30c811b1336125c030808b066209fc3098091002e03240658247078e243c76b8a4c802f0cc40f28e89024a005c0a880048237186424b84d481e71b04150408b869608c45a78619066a046c32f82e306a2022c30980f30dea0cfc39e847113da11040ae81ce8237198c045861325a218642f38351149a2c3c08d8001045a2e647e48c2a8237186419a40f3857a41cc168408b84620d44079865f05c60a7437a92750e7a1b24207916f046e320490a83510cbe0b8c37a8231053a1b24079873d081e45bc11b89c7023605ac43d92d901160d0a08dc65f05c61bd4118829d0d920d4490a80f30e7a103c8b7823710f616644e38619060a0d0c62d871b0de103ce309823080a7125c53b404f899e00b2019c4b91619008e08a83e51219000e0018a3a80230d4400883a500222c642bb8a4521b6142c136804f05d223a2008c5770046291444a858d0021008e1a886810b2a2e546f18b1906b6491c01180111f76014c86d84970662103403080011ad2243c7b78f591dae0aba008c02306a20042011c6810b2a125c2664011892e0d6c340859506622c646f18fbb00022e5492380231732018400840238d02165424b91f500c22c646f1849706b63eec5ca92470d021c7419880011eb23dbc2db8022805f19748db835b06961fb438e84cd00c2047401790d31ed900be37a811b005e00cc17f80f308d1046e08b88930fda04c408d89271246252c251891e8237184c02e87ed02621c7426680610cba15d437a8719022e222c40e812105d6046c2d3840b07260ea421c89eb09d21144989853908de3d145368aba8237184c3f681310e3a018432e8117112621142ce821b025e4c4c04a811a825f080421d412182621bd408b8893108a2d8413f811b06c64c4a08dc05d0262153c2228eda822f0d6c08e90bf1fee0482082c4430e9e4ec2080d37b000903d631084970c4503b6097800481cb260408d40dd8b122fd206dc72d039d034e38793290d0e185c2bf40a9899600b2053c68f05ba1b1a04ec09d183502960a08a38813b444c54a40858c821062040c27905023aea004c6c105d5001e0c088ef17f600241b98007005a127c98188eb0462020404280a50009021698188ef00120dcc4c78a7105260272040c98f000216bc1298a5d000a17a433a808114ad0026003802d093e23bc98188eb0462150c042890514ba002400280a50be62932052ca6715562a3c54c81330e9a147436c8514810b00b43798007010a0a4c39e855b013b46dc6ee4085a60623bc2a187310dca08c45388dfd04be2972004c02d0322097a003c00911de00b4981827306ca2fec712809d0a86000405280e7000e44bc7b881a306de241479882a710ba3da2003c0a5010a4c0c4778543013a23ac37982310316036c91e8a71000e0412052c8ef2606150c04e836504e635ac1b780d30002241479882a705aa25343ea409d91de2fec48b8004810b02144778bfb000a0dbc48b4085a60623bc2a1800104e60d944828f3114ce2a3c06e813317f63892040c573058615c201fcf151e1610bc78a8e0f1cfa3c246d68f0f0346152c01f40799dba0f5476c40778a1e194c13f930d185e11d41e14075892e0182039c33900c704940f18063010901c620a92db032a040c4af401195c63d62005c9c714550026004835b010201c44458077001301c444580110c4e0204004800b0e021c842f385fb0be224dc2be8075122601cc54580f102d2027403c8902813b002c038807300ea01e445080111a92198c4f388e280e701d40048081001601c444587010e4217c449b85fb114200444888b690ec6418c4c6400b80f223b2004c07911da01e403888a1002201cc0728d49208a198c00480ed13ce045a004c071111601cc0408bd90fd61f840088627013a002c00480a9014a029c33b886b0fd21e6c3de87db046a0c342478139029a148c1b440ed810201c44458d4711ed0396040807111161c0439080e5126e17dc48e40e580f22974008808100e2222c38087210bce)))) (q (q (ReplayFast.packedGroup 6 0x33431280fe81f703ec06685cf0bb2343c68a86b114ba095467b9087198103fe762809281f701840668ceb0b9e01846748ce501ef0f5404940cd80c2033467480f387ca024a066c0cd0d5e1acc68885d91a0a03b61ec8092819b096c52e4043998201846758043191502be433821c80c30184052cffb0e721cdc07687c680c3018404986f50de61bdc0578d0507ca0f8c6848d070c4a133435584750d82151410e8d0b19760294215803d089902be04986f30dee0f5405740618dea09cc10e8061014b024c39c8737014a32241ea87c7190d029639c8737014a03347fd80ed9886105a066c0930de61bdc68280af87ae134c68640a581261bcc37b83d507ba0f8c05284d31a0d029637986f719fd020e66f827b19810186765827301060ac439c86f30dee029495e856500c20a0c65f40a5814a1bdc17d8cf281071ce439b80830f8e02bc04983d519ba09f465e40af997609f466c40a58dea1bcc10e80fe8133343c0498ec522920f7468040938132024c07b83e68133026407b8e290211026609880ed015e2d3406680f301da2d0c08380a50126247c59f8517021630e404c813b0afa2ddc134808d22522d243318a4d058a17fc1fb4099821630e40498c551bb203340768b43169203ec04c410b82160292066c0cd0149042e1a58b2481db03b45a28093099e04a2083c10702da042676d834b0149041e07b80930de64dbc50b40a58126029401684cf01ee46da052cb25020e02945a64107949a2c3c1b280f301ee024c9cc8edb04fe2d0c0838c551691041e0ac85ff114a1d9460b8155107102960798093015e03dc05240f3968a03b60858dd9149a0444337810701260d2c58780f3005a042c08485ab01ee039411680010e5a03b45a1803f169217d42b98f1681db0444337810706962c3c07980f70bde0e3c07682e31691042e085811182122d32085c10b169222bc450884b0cd603cc08480f700fe2d0c6c88873073d01fe03f8134821703cc08480f7012600fc085815703fd042e088810b16490446526811101e616ac5928093005a0b8c43d92d1030d044607980930de63cb461c410b841a2934049803f168617bc1b280f301ee3b6c9338c2917ce21240988745167d03ce04986f301e504261a89399015e09fc1a88eda820f024c37981711db503ee2ff8a4c81ef024c379866101e705c448d40ed8c4e1aac39f85ab0ae61624333861f0a863c5c1168b0e81272d2c07680930c9e1954328826f019b0d2c9cc4093969603dc049811711123f0c445884b020e03ec39f80f301da2d2c579826923ea2d0c049808d047610d4106811d0b1d024e07991f5019a2d2a046c08d01260bf419392270d0605845d0410781e64e645a580df16861bd49b780fb01e64e640768b4b01be2d0c2f692f7209a22247e1813106962c3c57c8b3e81f703cc8fa8ba881ef03cc5a580df02dd03ce5a580ed1db6246c48f80df06962d0c06d813481db2d2c07980ed12020d2c76d40f3969603b448081171116217c425825d1bb215ac98f92e307260834386802681db37640798edb06a22d345a18b4b01da24b40798edb01162d2407ac667134903ce076892d04fe2d0a076c7ed1685036e0458163001903360e18b42809b31041ec804c814f1cb4427889e8023033405383510e3a036c053835100223c8409a8bf881b70d6c05a40cd86b6028a053c35b014e033406d83510e3a16d402c40db81460d4438e91f516d218745538fd9086d03361ad80a3032e0d440e180a300224e5a053c35b0066029c06680ed0a12028c91e835116d23c1438e80da81db14240518b691e0a2a9a06dc61b1fa503361ad81c300660d6c05185ed06a24e5a053c35b0e3a029c051403386a200cc5fc40a78d022ec41e580f480670d6c019804906a23b3a019c35101462da442b871d06620004146803281470d4405640118d02279c0084085946e091203ec0db0621008614c802080f7049452e8005023e1a5a010c0030009005600a802080eb09746ec805312d62ad2039d18f0cc214aa02fc00500be04c2031c71d060d015e0028023149901366e583e51ba100fe30c803f005a1b5201fd23f092e142c2674015802a16bc2d68f02801b003424b8013003214e2006c013002e022c32f800d0b4630b401f804d152e1ba4388871900ae0dfc1e0921b019a1b2c14387ca80af0cc40568ad50bbe1a2445f890514bd01360458057002e197c00680f10b46004c56489ed009a018c39386ca80c702f463f810680af005c0068c2d0cbe004c04584970dea0bf40318af107060e1429391730636271c266805680c70d6417e8f9f0cbe005c07885a30116125c37a821900c60d0c0b081110212040c4fc807305ca26b4148829c80c7005c32f81650b45015e0f180ec807f005c57489f7002e2ba494480170cbe168c6168ae90116125c7cf802f095609fc8438c6f00c500364e3812b0026022c0068ac9007e125c06580bb03ce1bd47c480cd0aea1b9437686eb002e2ba432f85d300ae0ce408c81ad0686059453889971d160984746405781761b9400b872f0dea15d437580cd0ba6125c065808b03ce15e432f89ff116211f41888a4d0e8600140df8e7a807f1bb42ba86e50dd6005c574808b092e197c46784fb1b4627fc08c400d8dda15d437286f5272a15d400986ed13da2b5437280170116197c36382e50566) (ReplayFast.packedGroup 6 0x214090821a810b36341b582ea80b7031400491c309961564023870f0c2a16742cb80a1023e016a015c65d018a0024049896522e201f2004c0c506b62fec881870f0126132c0218109001219ec1d785071c1215848d5802b0a6e0cbc42780a70f3a034450880bf0bfa041c166402b818a132c00485070ac23824881879f01c20db45ff400986a2011c06284cb0e1e0d6c0158085021211b48818093008614dc19780090b3a166c2cb882101aa227c3dc817680570314265802b01f10426062910301260424396884f039d04261ad870f06a214da06ac0931f66035490d87ef00f903161ad80c481431c3c5fd83610211016e049872d0f3a016c050824d1345012e6e2804a8247459c03e407b8e5a173c410807a806f00dc90b4085806e0212086c0370219048601b8836823f00dc121411b806e179208cc037083d044601b9108821700dc4f24109806e2782083c037061d03fe01b8fcc81f700dc7f440f1806e0df2077c0372491039601b8e0081b700dc70d40d9806e37fa06bc03722e9035601b8794818300dc7c440b5806e0812058c037268502be01b8206814b00dc7fe4063806e1bc200fc0370f15007600e801f0b0d014e01480670e3a024c052860d0596014c057806280a71c7403380530052024c19a82cb0b3a1fb426b8f4e815f1fb426b40a5812602942638004814b002c04980a50126019c005871d02f21c944448fc3002229245308701015e494c6ec40af8e4a22443b280af0cc609643f6803b166204c2057c6b5088a028e3f681308137026c04940298146002c033871d0a1602bc01487ed09a902be1d288050c460e944028335012622e40e740a58c1a181c52e40a3806e019c32e91b080a7019c32e80530a1e01d601b873c80a7019c005809300a62a2c2bb80d7002208a41c98f210bc246843b3852c80a7019c02986d70b521c74005862280a7019c04980530976002c38e865d025a0e4c54587251116207444988450fda404423b805d143605ec4b4813080a7024c03380530fda3282029c00b0e3a05e40338093014637645af80370cba2a2c06a84451f9a2d4a005c0a500ce003412e8e81138e024c24b8ca100162bf41c98019015e1c92005c067014a003412e8e810022271c049849719422f1438f889110b23764029869300160d2484580748017271c005850d142502be445881d194202ba052c06701b6019c2bb8e810022271c04984971942195c05285e70c26121c38f888b1126207442280b5016200ec8d08f25208603bc5608a1e816b024c03384971d0232840528613138e179c243871f111620741c98019015f00ec86491a0814b019c0a980671d02024c24b8ca1015e198c0088bc5100a0e4c24b92150e4600ec4458889103a3f0c05240af8aee195c07880d912cd029600890c916a635945af40698aee220c31184bf0075019e0e1800f801e4e5c3d5800f01261c7400880ad16aa02d49cb84bb00ce029401d8069111502968268bc0813b00dc0af81db00e1026601b8f2c811b00dc8c1400f801e295c041c123012500ee01b803b061e47d45b9407f839e024a035c3a30756258a030c5f30125017e046823a809300dc4c54043806e3f3a01dca1d068e2cac4958abf00762dcc0458351008617846ec4043943a2afc1a38b2b00762dcc0218b7b06a202740458b7914a618245ce404381162de432f834b005a010c0be8b1506a2294c6ec857316ea039404e8667045a17d478b872d000100ee55f87ab143a00ec5bd83471656012404983cd16f200b424f8abf16a24c54420818100bd012650e803b16f62afc04983471656018411c8b50807700ec02440618b1224ac52981ff0c0a37640b98004808700fc1a8803d8cbe01fa01dca1d068e0d2c5954037814a00dc04983d707c6341201bc03700c21cdc364830b109e024c37986f709a6321201bc08300c21bd437980990b5602bc0218a5d007a33546638ebf213a420c3b680370c1603ea01bc0610dea1bdc8de806b196e00dc01d8983024e323a01ec6f30086297405780990b56020c03086f50e6e00f410e898304e6219c00e81eb1d7e030466782a71cd61ef484187d70eda0b541b280ff0c16189468740c180c23afc39b86f5043a219c0f5801d04e6260c52e85ab0e721bdc359810702120d94085806b0076049c6468a0d0182160c2e38c9282171db43ba90830fb239ac16a82a51989042608386f30e6e018437a821d10ce07ac00e89830b5603fc3b690831cd60ce400041078dea1bcc3128c0681ff1bdc035803b024e391a021c08301fe1bd4379804281ff018437a80830de6331c12980fb8c4a33aa066c3dd0125010e12d824f008502be05790dd03f6475402a87371b7102be03086f50de600f4773926b19d500f63798083015e297437a803d199e1acc021c62519a100f604c86f3010602bc52e80cd007a16ac37a8e790f76420c3bd876d177a182c07d86251a1e010c09f8c431a0103362d58083196a32f42c186b30d6232ec66085c7198502be0578255049e32d2057c061196e093466340998106018437a86f30c3a2a846758d0f19a2093c52e86b101323452041c0610dea1bcc39b8227019a187455092d119d6343c04180af19820a6c12a89ab148e290c52086b1073102be03086f50e6e07e405740838dea09cc10e808281f71bd437986251d89033637986f501f6)) (q (ReplayFast.packedGroup 6 0x86016872d0c2e02cc05c80bb004211fc240807f1ff6038c02280390831008605d802d0e5a02a4388835110ca008403f8ffb01e20f041c48013067a008a010c02d0e5a0d2c5fd80a90e2202ec30a847d08f247840158053005e0cf419f80630b0202ac02c83731042039c010405985c203ac0144053835e0012015c02b0642036a017c0bb23c211e423e80b3005e01c408280e50dda1604089402f8176478405b879900a20e04088806e804700bc066802280a303dc7ad8e5709b63d52026c661117901261d7815b1bb5011e7338fab09b63e92022c1d103ad00be0178f60807b040c61f403b9d8e03dc764403986e601d40748295008100d601a8e9901da3a9201ac0f701e63a7a019cddb1b6e1ac46f2402f9ece136c72c400f948603b40074013802601e2012c3cf01250076032809280330f84049401789ea00ea009c4ff00750046006893a801f00440078d5b04ea357a007c0810a7d0036046806d001a012424d400d801a1c3c000400d8026030401980170cb6003c02480191d0200bc3a8835f00020094364800d06be180429d9351006a0d0c14484190e52035c00e8118806b0cec01a829f012e19c2017c0130cb60034048802e806b104c751829e806700cc32d8013007100ce0248c1106a210ea017c02f036e2c22017c75106be2c22012c16b18b6043c01240138ed2004c5fa4029843a024c1d7937b01a21e72012d02f00c5006e05a824480233aec6a982791d81003e0268000801b00345fa801913060e5402280c7006a025c02a84188003024c00280650002297a005c45f007500060088001001e011c00580671f3e006c32a826900be0d5c4c18077004a02540ba401b808e002c033834b0e3a0164327800f0c421b1400580670696198c00d85db1601002e8fa80018016011c00080330052006c5c9893516ca00bc5d6803a805f14945004029808e002c01980010052125c90a805a805300cc023803d001500060058047003600040148935175900a6023800b0aee2bba000c0670fda04c400780470016019c42b80290022014438e802f16462e6c5af822d12de12dc000888b066220740458068805f002c03e804680172fe4017834b001500be15d806d1e4a1aac007804700363cfc46987ed1e0e15dc0988883261d003e00d802f001e0bf402980470afa1c640318451022e222c419802f00360044039867f0ffe27441f4807b0075014e023871900a615f4031802f010a01cc28386530afa19fc4e886b9013e0d2c2348ac70e5218c2042ce8100e7014c017871d06960162029c04700a601ca03dc7b709b901ce023802f1f4e045c5d6801b00222e4c3db889c80a715f438c8fd100c500be0178052808f014c1a5804680bb1114049404780ba01cc023800d08750176008804700a201ec02e827f015a00bc79a8e95180619ca03dc43b00e71fb4023c04700e6006c469404780f6376438e804701ea05e2023c0470a0e0302023c01b16fe021412e91dd0a2e011a042c25d217e22247e186fb24a60172039c0730696019a03dc01b00222e4a039c01100362e4c028808d00e601740a78dd880e71bec04680ad022e22247e1801b17da494c5f7405180a20044530405180a24854028807b0df601cc01d851700fa00340428a5c80fb00ec28b89e70cc64b04438407b80e6151403d803b01861a4a03dc07325822f6c039c01b0146295a028c01b14ad012e35b8092804f2abc01d401b8386009c2c4805101be023c00d8051004e01ec17c81c300a201f401386610b121c7402d89d30d02012a02dc03b0262045c445883300b605245b7401b80e6006a047c099004d02163f3809280a3070c08b8891023a009c3308dd900a2130402881c31bb2009c08e866100ba2ebc07f8351022e009c44581310f562d7c98b809280a3070c08b888b10960144106885f1bb2009c2b5811d263e0e4c3868661010a01745d780111e690216008807d0386045c445884b00a2083442f8dd9004e15ac08e931f07261c3400c8131023a00ec73f8f3480fb010c013407b81ba009a00dc05d022e22443b2888b10960474013826905fa0d5c1ac8343175a0d6c200896118b6006c08d8a3f0ace163c1069135058a3ad422b8f3480b7045c4448fc3023a176c8298e7f0cc6016a03cc4f30075009e06f802680e3231401d404b8c421b12013cbf9004e01c45fc85090b121c74025407180223e8c5fc81c3028e473a02dc1ef0075002601680930e76076c04e8008809b1c3c30b8c6f01a64ca434382bf062e0364085818d087e03c2025c0ef00b1011e00c803a8057170c2e6806280473d447a584db1ca9002635f84cb0056002418891671f66008c002402ba1c200c409140098e5a132c004807d22ce256408040098aaa132c004807d1ff6459c21f838912723ecc0fb818e80130d7406284cb1c1200242aa85590a6614d402380cf0056012c03887b88097023c20c83b31cba3ecc3298ff8805703142658e09001214d429980cf0056012c062872d001214cc04984cb00860874026917123c23fec4278617083203a403d404d843a04943ce8a11113d012e01580c50996049400480930086087402591c3009a4cbc0bb8a110c0a01e2025c21d024a012c99781771422181476e83dd1da500ae32e802b00b623ac1d480c50012470c01f84cb024a024c02180470e1e043408f804d02ee) (q (ReplayFast.packedGroup 5 0x2c42ef823918f10016000800b005a001c39684810106015a001c001001600b423c80070e560014006832d00362fec3968481008202a40018d8d00ae1e340d48014801b015401b4003800a000c00682ed002d0016000802d009a002a001c7ab0002005c001823905d9000e000802d001611e4003872b002e02f4396846d065a03241238013008202dc07e80cb090202a46c6801114ba1a9c00180af04e2259c5fd8044800700140018ca3006a0064030800e803305440194017800e0dac000802d0016001c23e9157010e0cb42a1834d002b0004003832d005a050c005872d0e56120423c8041015236340028057200e31740088003015e09c44b38044802729d40528c32800f0004016800b08fa001c20a9156800f0004009802d001611f48ab8017002a13940034017800200b4005847d0181005600080172605004e000802d0016006400b80130d5611f400e4013800200b40058019002e11f40098015003b139403a40198002002c981846d00950056000800b005a31bc236803f090201040148ca3007200bc0024013800200b4005847911de005c2368013002a00fc10e80d10075005600087130c3e235c01040138026007452e40138002002c460802c8017000400980270016005c016872d008202a41a889b500fe3fec1e383c5019600c461f802280270004016800b002e01040f883c50e5a01fa005c001005a002c395809a8017142c00088ef0082016c00a80251ff6038c21f80130196002c023803d0911005600080410152007c029878d200e23bc8ab8be50cba3a0407d8acf043a04f43528019009201642ef8015134e014475e400b800200b40548041200e032c230800b08f6228c01589b522ce43f4567402b8002011c7fd935100a6012408a802a80b730149c1848880b3000412380b10dd62fca00ccedd00323b42012c05300b200947c3405980320162029c0f300a500960128f9680b338ac749814b0009011e023805901e600647bf84db1cc1016607980191f09011e5fe80cd008d014e06680f71ef9012602480cd01ee3dea024cf85004a3e52020c0410001011652e800508da097c022804900ba1c0a028c51d16cd00ae0158825140500ae292802a808b38dc07b8e3e8057145c4f840218b2e01ac40f40138016004a00fd00701c5005e016872d002e01fc7fd85cf109e00ac0548419011222a40c2801f200d005e01580210c2a00b439680a9090211f423c804103c2401c89781a5034e038c00b804500a20e045f2806e808b1eac01c40418152007a01cc21d035e0344764402f81ee1e1c6dd4029843a00a46d18aa90d4200ea015c021005a1cb430b87ab0081) (ReplayFast.packedGroup 2 0x20c000809900062822000c00125f5000e000834715b900060008003005a0014267800100120f9a002c00500860004001804e800b020c34940038002001c1968bfb00020d44001800b005a001c396872b065a11f423c804101520014803878d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35042 : (runProg 6 (evenMask 217) (s35042,get4 s35042 0) p35042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h95 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35042 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4887 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),(R Z5665 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2680,Z7212,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5135 u84 84) u100 100),Z1088,Z1088⟩,⟨Z2177,Z5872,Z2177,Z2177⟩,⟨Z2853,Z7437,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5302,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6622,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u57 Z3022 57),(R Z7607 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,Z4654,Z680,Z680⟩,⟨(R u65 Z1692 65),(R (R Z5398 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3380,Z7806,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4946 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5692 u100 100),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7253 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R Z5181 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6206,Z2243,Z2243⟩,⟨Z2873,Z7477,Z2873,Z2873⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4275 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1378 95),(R (R Z5325 u26 26) u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2411,Z6889,Z2411,Z2411⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7648 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4751 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1744 102),(R (R Z5414 u26 26) u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2607,(R Z7085 u28 28),Z2607,Z2607⟩,⟨Z3430,Z7830,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5067 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5759 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2761,Z7287,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4002 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5201 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6394,Z2259,Z2259⟩,⟨Z2911,Z7515,Z2911,Z2911⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4304 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2452 u107 107),Z6917,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7723 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z771,(R (R (R Z4792 u26 26) u76 76) u90 90),Z771,Z771⟩,⟨(R (R Z1813 u100 100) u107 107),Z5498,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2642,(R Z7136 u28 28),Z2642,Z2642⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3805,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1046,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z5808 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7372 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4060 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5254 u100 100),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z6490,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z2952 121),Z7565,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4442,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 Z1598 95),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6988,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3328,(R (R Z7754 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4847 u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1834 4),(R Z5621 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z7169,Z2663,Z2663⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1955 102),(R (R Z5673 u100 100) u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2684,(R Z7222 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R Z5151 u84 84),Z1105,Z1105⟩,⟨Z2187,(R Z6082 u104 104),Z2187,Z2187⟩,⟨Z2857,(R Z7449 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4192 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,Z5309,Z1355,Z1355⟩,⟨(R u126 Z2390 126),Z6646,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u57 Z3032 57),Z7616,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z691,Z4679,Z691,Z691⟩,⟨(R u65 Z1700 65),(R (R Z5402 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7051,Z2560,Z2560⟩,⟨Z3386,(R Z7811 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R (R Z4950 u26 26) u90 90),Z919,Z919⟩,⟨(R u7 Z1986 7),(R Z5699 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2731,Z7265,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z310 7),(R Z3895 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5185 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6266,Z2247,Z2247⟩,⟨Z2877,Z7484,Z2877,Z2877⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4283 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1386 95),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2426,Z6894,Z2426,Z2426⟩,⟨Z3106,(R Z7690 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4766 u76 76) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u102 Z1757 102),(R Z5431 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2612,Z7100,Z2612,Z2612⟩,⟨Z3446,(R Z7844 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R (R Z5073 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨(R Z2052 u38 38),Z5778,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2769 u125 125),Z7300,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R (R Z5205 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2264,(R Z6410 u28 28),Z2264,Z2264⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7526 u28 28) u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4311 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,Z6928,Z2461,Z2461⟩,⟨Z3254,(R Z7741 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z779,(R (R (R Z4796 u26 26) u76 76) u90 90),Z779,Z779⟩,⟨(R Z1817 u107 107),(R (R Z5589 u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z7152,Z2646,Z2646⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3818,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u93 Z1058 93),(R Z5100 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),Z5827,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2829,Z7392,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5269,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2330,(R Z6514 u104 104),Z2330,Z2330⟩,⟨(R u121 Z2957 121),(R Z7583 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4498 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z5386 u26 26) u90 90) u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6997 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3339,(R (R Z7761 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z810 u76 76),(R Z4864 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2667,Z7188,Z2667,Z2667⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R Z4921 u26 26) u90 90),Z877,Z877⟩,⟨(R u102 Z1960 102),(R (R Z5677 u100 100) u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2691,Z7227,Z2691,Z2691⟩⟩,⟨⟨(R u102 Z289 102),Z3862,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R (R Z5163 u84 84) u107 107),Z1114,Z1114⟩,⟨Z2198,(R Z6130 u28 28),Z2198,Z2198⟩,⟨Z2862,Z7461,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),Z4231,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5317 u26 26) u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2401,(R Z6686 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3046 121),(R Z7626 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4710,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,(R (R Z5406 u26 26) u90 90),Z1706,Z1706⟩,⟨(R Z2584 u58 58),Z7075,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3413,Z7819,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4990,Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z5706 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7273 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3947,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1158 71),(R Z5190 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2251,Z6322,Z2251,Z2251⟩,⟨Z2888,(R Z7491 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z500,(R (R Z4290 u26 26) u90 90),Z500,Z500⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2431,Z6898,Z2431,Z2431⟩,⟨(R Z3119 u128 128),(R Z7695 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4776 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R Z5451 u100 100),Z1770,Z1770⟩,⟨Z2623,(R Z7118 u28 28),Z2623,Z2623⟩,⟨Z3471,Z7849,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z977,Z977⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R u126 Z2803 126),(R Z7322 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,(R Z4034 u76 76),Z334,Z334⟩,⟨Z1197,Z5214,Z1197,Z1197⟩,⟨(R (R Z2291 u76 76) u107 107),Z6442,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u57 Z2940 57),(R Z7541 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4335 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5374 u26 26) u90 90),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6942,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7745 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z787,(R Z4837 u76 76),Z787,Z787⟩,⟨Z1823,(R Z5595 u100 100),Z1823,Z1823⟩,⟨Z2651,Z7156,Z2651,Z2651⟩,Z3534⟩⟩,⟨⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1072,(R Z5120 u84 84),Z1072,Z1072⟩,⟨(R (R Z2159 u46 46) u58 58),Z5846,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2839,Z7407,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4154 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R Z5277 u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2339,(R (R Z6550 u28 28) u104 104),Z2339,Z2339⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7590 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,(R Z4594 u107 107),Z654,Z654⟩,⟨Z1649,(R (R Z5390 u26 26) u90 90),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z7018,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3353,(R Z7766 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4869 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),Z5642,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2671,Z7198,Z2671,Z2671⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4942 u26 26) u90 90),Z909,Z909⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5681 u100 100),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2703,Z7245,Z2703,Z2703⟩⟩,⟨⟨(R u102 Z293 102),Z3868,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1123 u94 94),(R Z5173 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6166,Z2210,Z2210⟩,⟨Z2866,(R Z7469 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4263 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1373 95),(R (R Z5321 u26 26) u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2405,Z6885,Z2405,Z2405⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R (R Z5410 u26 26) u90 90),Z1732,Z1732⟩,⟨Z2590,Z7080,Z2590,Z2590⟩,⟨Z3424,(R Z7826 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u3 3),Z5041,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2016 71),(R Z5755 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2746,(R Z7278 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,(R Z6362 u28 28),Z2255,Z2255⟩,⟨(R Z2901 u54 54),Z7499,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4298 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5351 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z6905,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R u126 Z3205 126),(R Z7713 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z758,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z758,Z758⟩,⟨(R Z1788 u3 3),Z5470,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2633,Z7127,Z2633,Z2633⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z986 4),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),(R Z5796 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7357 u28 28) u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4042 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z5244,Z1207,Z1207⟩,⟨Z2295,Z6466,Z2295,Z2295⟩,⟨(R u57 Z2947 57),Z7550,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4358,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z5378 u26 26) u90 90),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2487,Z6964,Z2487,Z2487⟩,⟨Z3321,(R Z7750 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z799,(R (R Z4842 u76 76) u100 100),Z799,Z799⟩,⟨(R u4 Z1828 4),Z5614,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R Z7164 u104 104),Z2658,Z2658⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1079,Z1079⟩,⟨Z2164,Z5855,Z2164,Z2164⟩,⟨Z2849,Z7419,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),Z5289,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2346 u125 125),(R Z6566 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z663,(R Z4611 u107 107),Z663,Z663⟩,⟨(R u1 Z1666 1),(R (R Z5394 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z7030 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3372,Z7799,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4875 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1898 102),Z5647,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2675,Z7204,Z2675,Z2675⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4888 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1905 102),(R Z5666 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2681,Z7216,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,⟨(R u30 Z1093 30),(R (R Z5136 u84 84) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨Z2854,Z7440,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),(R Z4187 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5303,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2384 126),Z6626,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u57 Z3029 57),(R Z7613 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z682,Z4666,Z682,Z682⟩,⟨(R u65 Z1694 65),(R (R Z5399 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3382,(R Z7808 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R Z4947 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z5693 u100 100),Z1977,Z1977⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7254 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5182 u84 84),Z1129,Z1129⟩,⟨Z2244,(R Z6214 u104 104),Z2244,Z2244⟩,⟨Z2874,(R Z7479 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4276 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1379 95),(R (R Z5326 u26 26) u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2412,Z6890,Z2412,Z2412⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7660,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5415 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2608,Z7088,Z2608,Z2608⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5068 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z5769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2764,Z7289,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R Z4010 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5202 u26 26) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2260,Z6398,Z2260,Z2260⟩,⟨Z2917,Z7518,Z2917,Z2917⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4306 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2453 u107 107),(R Z6922 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7725 u104 104),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z773,(R (R (R Z4793 u26 26) u76 76) u90 90),Z773,Z773⟩,⟨(R Z1814 u100 100),Z5500,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2643,Z7145,Z2643,Z2643⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3806,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1049 u29 29),(R (R Z5090 u84 84) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2119 121),(R Z5816 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,Z7375,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4123 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5255 u100 100),Z1223,Z1223⟩,⟨(R Z2321 u61 61),Z6502,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,(R (R Z4478 u100 100) u107 107),Z632,Z632⟩,⟨(R u95 Z1604 95),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6991,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3333,(R Z7755 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4859 u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u4 Z1836 4),Z5628,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2664,Z7171,Z2664,Z2664⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z4908 u84 84),Z859,Z859⟩,⟨(R u102 Z1956 102),(R (R Z5674 u100 100) u107 107),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2685,Z7223,Z2685,Z2685⟩⟩,⟨⟨(R u102 Z286 102),Z3859,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1108,(R Z5156 u84 84),Z1108,Z1108⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨Z2858,(R Z7450 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R Z4207 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z5311,Z1361,Z1361⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6650,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u57 Z3033 57),Z7621,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z693,Z4682,Z693,Z693⟩,⟨(R u65 Z1701 65),(R (R Z5403 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z7058 u28 28),Z2576,Z2576⟩,⟨Z3388,Z7812,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R (R Z4951 u26 26) u90 90),Z922,Z922⟩,⟨(R u7 Z1987 7),(R Z5701 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,(R Z7267 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5186 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6302,Z2248,Z2248⟩,⟨Z2878,Z7486,Z2878,Z2878⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4284 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R (R Z5344 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2427,Z6895,Z2427,Z2427⟩,⟨Z3107,(R Z7691 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5448 u100 100),Z1758,Z1758⟩,⟨Z2613,(R Z7102 u104 104),Z2613,Z2613⟩,⟨Z3447,(R Z7846 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R (R Z5075 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨(R Z2053 u38 38),Z5780,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2770 u125 125),Z7303,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4023 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R (R Z5206 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2280,Z6418,Z2280,Z2280⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7527 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4312 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2463,Z6929,Z2463,Z2463⟩,⟨(R u95 Z3255 95),(R Z7742 u28 28),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z780,(R (R (R Z4797 u26 26) u76 76) u90 90),Z780,Z780⟩,⟨Z1819,(R Z5591 u100 100),Z1819,Z1819⟩,⟨Z2647,(R Z7153 u104 104),Z2647,Z2647⟩,Z3524⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3821,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u93 Z1060 93),(R (R Z5115 u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z2830,Z7394,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z368 71),(R Z4130 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),Z5273,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2332,Z6526,Z2332,Z2332⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R Z4500 u100 100),Z647,Z647⟩,⟨(R u95 Z1637 95),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2512 57),(R Z6999 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3341,(R Z7763 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4865 u76 76),Z811,Z811⟩,⟨Z1883,Z5637,Z1883,Z1883⟩,⟨Z2668,(R Z7192 u28 28),Z2668,Z2668⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R (R Z4937 u26 26) u90 90),Z883,Z883⟩,⟨(R u102 Z1968 102),(R (R Z5678 u100 100) u107 107),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2693,(R Z7238 u28 28),Z2693,Z2693⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1115,(R Z5169 u84 84),Z1115,Z1115⟩,⟨Z2204,Z6142,Z2204,Z2204⟩,⟨Z2863,(R Z7463 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z436,Z4239,Z436,Z436⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2402,Z6690,Z2402,Z2402⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4722,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5407 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7077 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3415,(R Z7823 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u3 3),(R Z4995 u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1995 7),(R Z5707 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7274,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3974 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5191 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,(R Z6330 u104 104),Z2252,Z2252⟩,⟨Z2897,Z7494,Z2897,Z2897⟩⟩,⟨⟨Z503,(R (R Z4291 u26 26) u90 90),Z503,Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5348 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2435,Z6899,Z2435,Z2435⟩,⟨(R Z3120 u128 128),(R Z7696 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4783 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1771,(R Z5452 u100 100),Z1771,Z1771⟩,⟨Z2625,Z7121,Z2625,Z2625⟩,⟨Z3472,Z7850,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),(R Z5790 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7352,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4038 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1200,(R Z5235 u100 100),Z1200,Z1200⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6446,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z2941 57),Z7544,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4342,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u95 Z1586 95),(R (R Z5375 u26 26) u90 90),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6952,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3317,(R Z7746 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z788,(R (R Z4839 u76 76) u100 100),Z788,Z788⟩,⟨Z1824,(R Z5597 u100 100),Z1824,Z1824⟩,⟨Z2652,Z7157,Z2652,Z2652⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5121 u84 84),Z1076,Z1076⟩,⟨(R Z2160 u58 58),Z5851,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2840,(R Z7413 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R Z5281 u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2342 u125 125),(R Z6554 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4595 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5391 u26 26) u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2524 57),Z7020,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3355,(R Z7767 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4870 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u38 38),Z5643,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2672,Z7200,Z2672,Z2672⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5686 u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2713 u100 100),(R Z7249 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R Z1124 u94 94),(R Z5176 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨Z2868,Z7470,Z2868,Z2868⟩⟩,⟨⟨Z462,(R (R (R Z4266 u26 26) u90 90) u100 100),Z462,Z462⟩,⟨(R u95 Z1374 95),(R (R Z5322 u26 26) u90 90),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2406,Z6886,Z2406,Z2406⟩,⟨(R Z3069 u107 107),Z7636,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4739 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),(R (R Z5411 u26 26) u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2598,Z7081,Z2598,Z2598⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u3 3),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2018 71),(R Z5756 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2748,(R Z7283 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5198 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2256,Z6374,Z2256,Z2256⟩,⟨(R (R Z2904 u54 54) u64 64),Z7505,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4299 u26 26) u90 90),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R Z2449 u107 107),Z6906,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R u126 Z3207 126),Z7714,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z761,(R (R (R Z4789 u26 26) u76 76) u90 90),Z761,Z761⟩,⟨(R Z1790 u3 3),(R Z5473 u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2634,(R Z7130 u28 28),Z2634,Z2634⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3799,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z989 4),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2097 57),(R Z5799 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z2813 126),(R Z7358 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4046 u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1208,(R (R Z5249 u100 100) u107 107),Z1208,Z1208⟩,⟨Z2310,Z6470,Z2310,Z2310⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7557 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,Z4359,Z621,Z621⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5379 u26 26) u90 90),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2493,Z6975,Z2493,Z2493⟩,⟨Z3322,(R Z7751 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z800,(R (R Z4843 u76 76) u100 100),Z800,Z800⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨Z2660,(R Z7165 u104 104),Z2660,Z2660⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5130 u84 84) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2166,Z5860,Z2166,Z2166⟩,⟨Z2850,Z7420,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z401 1),(R Z4172 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5291,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R Z2347 u125 125),Z6602,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u57 Z3019 57),(R Z7595 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4623,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),(R (R Z5395 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7033,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3373,Z7800,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4876 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z5649,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2677,Z7208,Z2677,Z2677⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4899 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,(R Z5670 u100 100),Z1914,Z1914⟩,⟨Z2682,(R Z7217 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z268,Z3840,Z268,Z268⟩,⟨(R Z1099 u54 54),(R (R Z5137 u84 84) u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2183,(R Z6062 u28 28),Z2183,Z2183⟩,⟨Z2855,(R Z7446 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4190 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5304,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2386 126),(R Z6634 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u57 Z3030 57),Z7614,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z683,Z4667,Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5400 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z7048 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3384,(R Z7809 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4948 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5696 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7255 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z308 7),Z3884,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5183 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6230,Z2245,Z2245⟩,⟨Z2875,(R Z7481 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1381,Z1381⟩,⟨Z2413,(R Z6891 u28 28),Z2413,Z2413⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7668 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4755 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1755 102),(R (R Z5416 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2610,(R Z7090 u104 104),Z2610,Z2610⟩,⟨Z3443,(R Z7835 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z5069 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2047,Z5771,Z2047,Z2047⟩,⟨(R Z2766 u125 125),Z7290,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4014 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5203 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2261,Z6402,Z2261,Z2261⟩,⟨(R (R Z2925 u104 104) u128 128),Z7520,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4307 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7727,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z774,(R (R (R Z4794 u26 26) u76 76) u90 90),Z774,Z774⟩,⟨(R (R Z1815 u100 100) u107 107),Z5502,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2644,(R Z7147 u104 104),Z2644,Z2644⟩,Z3517⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3808,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u93 Z1051 93),(R Z5095 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),Z5817,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2826,(R Z7378 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5257 u100 100),Z1224,Z1224⟩,⟨Z2323,Z6506,Z2323,Z2323⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4486 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1606,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1606,Z1606⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6994 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3335,(R (R Z7759 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z808,(R Z4861 u76 76),Z808,Z808⟩,⟨(R u4 Z1837 4),Z5629,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z7172,Z2665,Z2665⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4909 u84 84) u100 100),Z864,Z864⟩,⟨(R u102 Z1957 102),(R (R Z5675 u100 100) u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2686,Z7224,Z2686,Z2686⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨Z1109,(R (R Z5158 u84 84) u107 107),Z1109,Z1109⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,⟨Z2859,(R Z7451 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4218 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5314 u26 26) u90 90),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),(R Z6674 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u57 Z3034 57),(R Z7623 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4691,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5404 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7064,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3390,Z7815,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z4979 u100 100),Z926,Z926⟩,⟨(R u7 Z1990 7),(R Z5703 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2738,Z7268,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z3927 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5187 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z6306,Z2249,Z2249⟩,⟨Z2884,Z7487,Z2884,Z2884⟩⟩,⟨⟨Z496,(R (R Z4287 u26 26) u90 90),Z496,Z496⟩,⟨Z1427,(R (R Z5345 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2429,(R Z6896 u104 104),Z2429,Z2429⟩,⟨Z3117,(R (R Z7692 u28 28) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4772 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R Z5449 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2619,Z7105,Z2619,Z2619⟩,⟨Z3449,(R Z7847 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2054 u38 38),Z5782,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2771 u125 125),Z7305,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R Z5207 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R Z2289 u100 100) u107 107),Z6422,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7529 u28 28),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z553,(R Z4322 u100 100),Z553,Z553⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2472,(R Z6936 u28 28),Z2472,Z2472⟩,⟨(R u95 Z3256 95),(R (R Z7743 u28 28) u104 104),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z783,(R (R (R Z4798 u26 26) u76 76) u90 90),Z783,Z783⟩,⟨Z1821,(R Z5592 u100 100),Z1821,Z1821⟩,⟨Z2648,Z7154,Z2648,Z2648⟩,Z3525⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3823,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u93 Z1064 93),(R Z5117 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2151,Z5842,Z2151,Z2151⟩,⟨Z2832,Z7395,Z2832,Z2832⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4131 u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1231 u84 84),Z5274,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,(R Z6538 u28 28),Z2334,Z2334⟩,⟨(R u121 Z2962 121),Z7586,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R Z4511 u100 100),Z652,Z652⟩,⟨(R u95 Z1638 95),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2518 57),Z7009,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3351,(R Z7764 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4866 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5639,Z1885,Z1885⟩,⟨Z2669,Z7195,Z2669,Z2669⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3691,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z887,(R (R Z4939 u26 26) u90 90),Z887,Z887⟩,⟨(R u102 Z1969 102),(R (R Z5679 u100 100) u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2694,Z7241,Z2694,Z2694⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1118,(R Z5171 u84 84),Z1118,Z1118⟩,⟨Z2207,(R Z6150 u104 104),Z2207,Z2207⟩,⟨Z2864,Z7464,Z2864,Z2864⟩⟩,⟨⟨Z440,(R (R Z4255 u26 26) u90 90),Z440,Z440⟩,⟨Z1369,(R (R Z5319 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2403,Z6710,Z2403,Z2403⟩,⟨(R u121 Z3055 121),Z7630,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4727,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1720,(R (R Z5408 u26 26) u90 90),Z1720,Z1720⟩,⟨(R (R Z2586 u54 54) u58 58),Z7078,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3417,(R Z7824 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u3 3),(R Z4996 u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1996 7),(R Z5753 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7275,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3978 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5193 u26 26) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2253,Z6350,Z2253,Z2253⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7496 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z506,(R (R Z4292 u26 26) u90 90),Z506,Z506⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5349 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2437,Z6900,Z2437,Z2437⟩,⟨(R Z3123 u128 128),Z7705,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5453 u100 100),Z1773,Z1773⟩,⟨Z2629,(R Z7123 u104 104),Z2629,Z2629⟩,⟨Z3475,Z7852,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R Z5792 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2807 126),(R Z7354 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4039 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5239,Z1203,Z1203⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6450,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z2945 57),(R Z7547 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4343,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1588 95),(R (R Z5376 u26 26) u90 90),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2481,Z6955,Z2481,Z2481⟩,⟨Z3318,(R Z7748 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z794,(R (R (R Z4840 u76 76) u100 100) u107 107),Z794,Z794⟩,⟨(R u4 Z1825 4),Z5609,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2656,(R Z7158 u104 104),Z2656,Z2656⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5124 u84 84),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),Z5852,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2847,Z7416,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z395 1),(R Z4163 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,(R Z5282 u107 107),Z1235,Z1235⟩,⟨(R Z2344 u125 125),(R Z6558 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z657,(R Z4599 u107 107),Z657,Z657⟩,⟨Z1659,(R (R Z5392 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7027 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3357,(R Z7768 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4872 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u38 38),Z5644,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2673,Z7202,Z2673,Z2673⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4944 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5687 u100 100),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2714 u84 84),(R Z7250 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),(R Z5178 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2213,(R Z6194 u28 28),Z2213,Z2213⟩,⟨Z2869,Z7471,Z2869,Z2869⟩⟩,⟨⟨Z473,(R (R (R Z4267 u26 26) u90 90) u100 100),Z473,Z473⟩,⟨Z1375,(R (R Z5323 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,⟨Z3071,Z7639,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),(R Z4749 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),(R (R Z5412 u26 26) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2602,Z7083,Z2602,Z2602⟩,⟨Z3427,Z7828,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3757,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R (R Z5061 u84 84) u100 100),Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z5757 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2757,(R Z7284 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R Z6382 u104 104),Z2257,Z2257⟩,⟨Z2905,Z7508,Z2905,Z2905⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4300 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R Z2450 u107 107),Z6910,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7715,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z762,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z762,Z762⟩,⟨(R Z1791 u3 3),(R Z5475 u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2635,(R (R Z7132 u28 28) u104 104),Z2635,Z2635⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R (R (R Z5085 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R Z5800 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7361 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4058 u26 26) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1212,(R Z5250 u100 100),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6474 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z2949 121),(R Z7559 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4367,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z5380 u26 26) u90 90),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6978,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3323,(R Z7752 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z804,(R (R Z4845 u76 76) u100 100),Z804,Z804⟩,⟨(R u4 Z1831 4),(R Z5617 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,(R Z7166 u104 104),Z2661,Z2661⟩,Z3559⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5132 u84 84) u100 100),Z1082,Z1082⟩,⟨Z2173,Z5866,Z2173,Z2173⟩,⟨Z2851,Z7421,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z402 1),(R Z4176 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5298,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2377 126),(R Z6610 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u57 Z3020 57),(R Z7596 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4627,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1680,(R (R Z5396 u26 26) u90 90),Z1680,Z1680⟩,⟨(R u121 Z2544 121),Z7034,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4882 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),Z5651,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2678,(R Z7210 u104 104),Z2678,Z2678⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4904 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R (R Z5672 u100 100) u107 107),Z1923,Z1923⟩,⟨Z2683,Z7220,Z2683,Z2683⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1103,(R Z5150 u84 84),Z1103,Z1103⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,⟨Z2856,(R (R Z7448 u28 28) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4191 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6638,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u57 Z3031 57),Z7615,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,Z4671,Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5401 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z7049,Z2556,Z2556⟩,⟨Z3385,(R Z7810 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4949 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5697 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2719,(R Z7256 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z3885,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5184 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,(R Z6254 u28 28),Z2246,Z2246⟩,⟨Z2876,Z7483,Z2876,Z2876⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1384 95),(R (R Z5342 u26 26) u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2415,Z6893,Z2415,Z2415⟩,⟨Z3105,Z7676,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1756 102),(R (R Z5417 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2611,(R Z7097 u28 28),Z2611,Z2611⟩,⟨Z3445,(R Z7843 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5070 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2050,Z5772,Z2050,Z2050⟩,⟨(R Z2767 u125 125),(R Z7297 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4018 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R (R Z5204 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2262,Z6406,Z2262,Z2262⟩,⟨(R Z2926 u128 128),(R Z7524 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z547,(R (R Z4308 u26 26) u90 90),Z547,Z547⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,(R Z6927 u104 104),Z2459,Z2459⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7731,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z777,(R (R (R Z4795 u26 26) u76 76) u90 90),Z777,Z777⟩,⟨(R (R Z1816 u100 100) u107 107),Z5505,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2645,Z7150,Z2645,Z2645⟩,Z3519⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3809,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1054 93),(R Z5097 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2827,(R Z7390 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5268 u107 107),Z1228,Z1228⟩,⟨Z2325,Z6510,Z2325,Z2325⟩,⟨(R u121 Z2956 121),Z7581,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4494 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u30 Z1620 30),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,(R (R Z6996 u28 28) u104 104),Z2507,Z2507⟩,⟨Z3337,(R (R Z7760 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z809 u76 76),(R Z4863 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u4 Z1838 4),Z5631,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z7183 u104 104),Z2666,Z2666⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R Z4914 u84 84),Z871,Z871⟩,⟨(R u102 Z1959 102),(R (R Z5676 u100 100) u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2689,Z7225,Z2689,Z2689⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1112,(R (R Z5160 u84 84) u107 107),Z1112,Z1112⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,⟨Z2860,(R Z7452 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6682 u104 104),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u121 Z3045 121),(R Z7625 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4698,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5405 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7072 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3412,Z7816,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4989,Z932,Z932⟩,⟨(R u7 Z1992 7),(R Z5704 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7272,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3939 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5189 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z6310 u28 28),Z2250,Z2250⟩,⟨Z2885,Z7490,Z2885,Z2885⟩⟩,⟨⟨Z499,(R (R Z4288 u26 26) u90 90),Z499,Z499⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5346 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2430,Z6897,Z2430,Z2430⟩,⟨(R Z3118 u128 128),(R Z7693 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4775 u76 76) u107 107),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1765,(R Z5450 u100 100),Z1765,Z1765⟩,⟨Z2620,Z7107,Z2620,Z2620⟩,⟨Z3469,(R Z7848 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2055,Z5785,Z2055,Z2055⟩,⟨(R u126 Z2800 126),Z7313,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4030 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,(R Z5210 u100 100),Z1195,Z1195⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6430 u104 104),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z2939 57),Z7539,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4334 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6939,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u95 Z3257 95),(R Z7744 u28 28),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z784,(R Z4836 u76 76),Z784,Z784⟩,⟨(R u4 Z1822 4),(R Z5594 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z7155,Z2649,Z2649⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3824,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u93 Z1067 93),(R Z5119 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5844,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2836,Z7404,Z2836,Z2836⟩⟩,⟨⟨Z387,(R (R Z4142 u84 84) u100 100),Z387,Z387⟩,⟨Z1232,Z5276,Z1232,Z1232⟩,⟨Z2336,(R Z6542 u28 28),Z2336,Z2336⟩,⟨(R u121 Z2963 121),(R Z7589 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R Z4554 u107 107),Z653,Z653⟩,⟨(R u95 Z1640 95),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2521 57),(R Z7017 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4868 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5640,Z1888,Z1888⟩,⟨Z2670,(R Z7197 u104 104),Z2670,Z2670⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z4940 u26 26) u90 90) u100 100),Z897,Z897⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5680 u100 100),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2697,(R Z7243 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1121,(R Z5172 u84 84),Z1121,Z1121⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨Z2865,Z7465,Z2865,Z2865⟩⟩,⟨⟨Z453,(R (R Z4262 u26 26) u90 90),Z453,Z453⟩,⟨(R u95 Z1372 95),(R (R Z5320 u26 26) u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2404,Z6884,Z2404,Z2404⟩,⟨(R u121 Z3057 121),Z7632,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,(R (R Z4733 u76 76) u84 84),Z705,Z705⟩,⟨Z1726,(R (R Z5409 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2589,Z7079,Z2589,Z2589⟩,⟨Z3422,(R Z7825 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R Z941 u3 3),Z5040,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1997 7),(R Z5754 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2745 u61 61),Z7276,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3982 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5195 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6358,Z2254,Z2254⟩,⟨(R (R Z2900 u54 54) u64 64),Z7497,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4295 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5350 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2441,Z6903,Z2441,Z2441⟩,⟨(R u126 Z3204 126),(R Z7707 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1787 u3 3),Z5469,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2632,Z7126,Z2632,Z2632⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R (R Z5082 u26 26) u84 84) u90 90),Z983,Z983⟩,⟨(R u57 Z2093 57),(R Z5794 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2809 126),(R Z7355 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4040 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z5241,Z1205,Z1205⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6454 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u57 Z2946 57),Z7548,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4347,Z599,Z599⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z5377 u26 26) u90 90),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2484,(R Z6961 u28 28),Z2484,Z2484⟩,⟨Z3319,(R (R Z7749 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z798,(R (R Z4841 u76 76) u100 100),Z798,Z798⟩,⟨(R u4 Z1827 4),Z5613,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2657,(R Z7163 u104 104),Z2657,Z2657⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5128 u84 84) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5854,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2848,(R Z7418 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z396 1),(R Z4167 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z5288,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u125 125),(R Z6562 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4602 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1663 1),(R (R Z5393 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z7029 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3359,(R Z7798 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4874 u76 76) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,Z5646,Z1897,Z1897⟩,⟨Z2674,Z7203,Z2674,Z2674⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z4945 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5691 u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z7252 u28 28) u104 104),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R Z5180 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨Z2872,Z7472,Z2872,Z2872⟩⟩,⟨⟨Z484,(R (R (R Z4268 u26 26) u90 90) u100 100),Z484,Z484⟩,⟨Z1376,(R (R Z5324 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2408,Z6888,Z2408,Z2408⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7647 u28 28) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4750 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1743 102),(R (R Z5413 u26 26) u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2605,Z7084,Z2605,Z2605⟩,⟨Z3428,Z7829,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3758,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨(R u71 Z2021 71),(R Z5758 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2758,(R Z7285 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5200 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2258,Z6386,Z2258,Z2258⟩,⟨Z2908,(R Z7512 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4303 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2451,(R Z6912 u104 104),Z2451,Z2451⟩,⟨Z3211,Z7716,Z3211,Z3211⟩⟩,⟨⟨Z770,(R (R (R Z4791 u26 26) u76 76) u90 90),Z770,Z770⟩,⟨Z1803,(R Z5476 u107 107),Z1803,Z1803⟩,⟨Z2640,(R Z7133 u28 28),Z2640,Z2640⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1044 u29 29),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2115 121),(R Z5806 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2816 126),Z7370,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4059 u26 26) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1217,(R Z5252 u100 100),Z1217,Z1217⟩,⟨(R (R Z2318 u46 46) u61 61),Z6486,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z2951 121),Z7561,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4422 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R Z5381 u26 26) u90 90),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R Z2503 u128 128),Z6985,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3326,(R Z7753 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4846 u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u4 Z1833 4),(R Z5620 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,Z7167,Z2662,Z2662⟩,Z3560⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),(R (R Z5133 u84 84) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2175,Z5870,Z2175,Z2175⟩,⟨Z2852,Z7427,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z404 1),(R Z4178 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),Z5300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6614,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u57 Z3021 57),Z7605,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z679,Z4639,Z679,Z679⟩,⟨(R u65 Z1689 65),(R (R Z5397 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7038,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3378,(R Z7803 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R Z4884 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),(R (R Z5663 u100 100) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2679,Z7211,Z2679,Z2679⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35042 ok35042)
