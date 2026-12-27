import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 8412724203990356328502) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130507971886301232) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 828753601639006240) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 131954281152576) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 136352864600136) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 882790193923571720) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 7010528451209908797478) (lf 991349) (lf 991349))) (node (node (lf 33537051025421) (lf 8486276978811053899804) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231053472) (lf 128658162139236) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241755165) (lf 111056043720712) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 107764488208452) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1130507970141470742) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676963) (lf 828747003763834900) (lf 15906676963) (lf 15906676963)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 7822338327135587500096) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487368) (lf 1130514569895690302) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856929871) (lf 7969849211738563002400) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 125358016593996) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 8634103159368411021388) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 107756703219720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7969876236634862157862) (lf 2039929) (lf 2039929))) (node (node (lf 720662262378037388) (lf 7822320292945868685340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 137998641561608) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926440472734) (lf 7231790286609372577804) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 1071978769453793374) (lf 3227927) (lf 3227927))) (node (node (lf 100617059360931) (lf 112161729380396) (lf 100617059360931) (lf 100617059360931)) (node (lf 118760746303684) (lf 1130512368456482842) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911015) (lf 6272586621870053474326) (lf 16040911015) (lf 16040911015)) (lf 3211601))) (node (node (node (lf 9887797112474236461060) (lf 131951865233436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 963886882651390098) (lf 1130522267282505802) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1076488969238724782) (lf 101166881308708) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 126458199326806) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 117661971955796) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 882798990016725000) (lf 136903762043093) (lf 136903762043093)) (node (lf 1711431637323710524) (lf 8781505956480817807402) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10805829787) (lf 9150539909450900865052) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 138004682096648) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490593) (lf 693631313797922828) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 7969885260326791331908) (lf 3260711) (lf 3260711))) (node (node (lf 7181017131) (lf 8634112148975479734316) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 137999849668644) (lf 1679437) (lf 1679437)) (node (lf 16712081637) (lf 7453367393773962166294) (lf 16712081637) (lf 16712081637)) (lf 3473755))) (node (node (node (lf 385041) (lf 109963377180726) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 112163608428616) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 891789696731021320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 107757508788260) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 8486529212276024311894) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376022043) (lf 130854232637448) (lf 6376022043) (lf 6376022043)) (node (lf 3187075) (lf 891809488611885104) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919820304) (lf 9150638988642703196188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027664488512367419458) (lf 1130491477332590612) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15772459235) (lf 7010555458514021908492) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 8781650089261079969866) (lf 3473723) (lf 3473723))) (node (node (lf 90673421238059478307651620) (lf 8855337975369133785142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 1130511269750145062) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 7231871359099246788634) (lf 131407411962027) (lf 131407411962027)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 138000521101360) (lf 13893198023) (lf 13893198023)) (node (lf 15906726117) (lf 828759099197227040) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 8486457149184428113996) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 747685501624123400) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7969786164642314584102) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129505521677) (lf 94568469331996) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033730115) (lf 136354877866086) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 122052099571720) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 108863999836230) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 137998776270870) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 720657306655916052) (lf 1892455) (lf 1892455)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 112163071557696) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461298454544) (lf 1130525565012131902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503516619794991923246) (lf 7969876233336327274528) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 4228276251) (lf 8634112166567665778764) (lf 4228276251) (lf 4228276251)) (node (lf 66526426882133) (lf 118753161674760) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 8191327237512327004198) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 990879889489035404) (lf 7822338307344378200092) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 16844619784) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 7969660049559096819724) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391773) (lf 8191237178713918963774) (lf 3391773) (lf 3391773))) (node (node (lf 126455515504802) (lf 8855392013067104190508) (lf 126455515504802) (lf 126455515504802)) (node (lf 7181295691) (lf 1130534358689366042) (lf 7181295691) (lf 7181295691)) (node (lf 131407143526599) (lf 7010483406417541988374) (lf 131407143526599) (lf 131407143526599)) (lf 3375445))) (node (node (node (lf 112710479126669) (lf 105564659515436) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 8486529200181396406336) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632900) (lf 138004682096720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 96762392346660) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1252030385236402194) (lf 1753174) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362592287) (lf 9150593983432754987092) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493385) (lf 882802288551657480) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105581) (lf 855785096081817648) (lf 2105581) (lf 2105581))) (node (node (lf 10671579287) (lf 117658213859356) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1130491476795719692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 828750301761896460) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 1071964470836330564) (lf 3260715) (lf 3260715))) (node (node (lf 129204361732267) (lf 128654404042796) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132727140421) (lf 138001460477988) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664420122824) (lf 909809593470238742) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375457))) (node (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (node (lf 12349489300) (lf 9150539933640156676168) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573102740) (lf 693635708220506120) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13651122103079349665842) (lf 972886377069330468) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 221203) (lf 136355146301546) (lf 221203) (lf 221203)) (node (lf 106115691389105) (lf 9150666042126304673878) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558297154291384346) (lf 972881979022753800) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3252619) (lf 8191327243009885143088) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (node (lf 118210990497987) (lf 1130507970007253012) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 1130525563401519142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234498218) (lf 972878684917268506) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 138001998348358) (lf 16040714439) (lf 16040714439)) (node (lf 16175177933) (lf 882806692772347936) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 8265105227498765598796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 891800691847462920) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397525) (lf 100066027552796) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 136355548954736) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 111063023091786) (lf 3244303) (lf 3244303))) (node (node (lf 1017911383730471075) (lf 109962706092076) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 48933166948361) (lf 1130491477735243802) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219142) (lf 720657309608706068) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 8634031095177303195712) (lf 7583703085) (lf 7583703085)) (node (lf 696403) (lf 138001863278660) (lf 696403) (lf 696403)) (node (lf 132507192058031) (lf 101166210138148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (node (lf 1414164371881738266) (lf 9150639015030982262860) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 53332287332425) (lf 882796790993436680) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018073) (lf 7969786166841337839658) (lf 17249018073) (lf 17249018073))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 16845832200) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 828744804203675660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 8191246185913173721150) (lf 3178785) (lf 3178785))) (node (node (lf 3288653861) (lf 8486511174787770613804) (lf 3288653861) (lf 3288653861)) (node (lf 129206509478091) (lf 1130500274231050272) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805189808295) (lf 7453250300183650320406) (lf 135805189808295) (lf 135805189808295)) (lf 3490133))) (node (node (node (lf 112711552835717) (lf 117659287601196) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880016) (lf 128655746220096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726248130400518164) (lf 693631310173929480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194349) (lf 108863999754276) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777044239291965458) (lf 131956428636256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11732417495893667069982) (lf 8855491114249139077204) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008925627905638600) (lf 972874282441244680) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249018097) (lf 972878686393663536) (lf 17249018097) (lf 17249018097))) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 1130500272888872972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430691488) (lf 101164465291276) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522861) (lf 8191264204709729747014) (lf 3522861) (lf 3522861))) (node (node (lf 128654538801323) (lf 7379562420672666271798) (lf 128654538801323) (lf 128654538801323)) (node (lf 51132458639373) (lf 16844980260) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355549855944) (lf 828750302701420570) (lf 136355549855944) (lf 136355549855944)) (lf 3490145))) (node (node (node (lf 1695903) (lf 109964048269376) (lf 1695903) (lf 1695903)) (node (lf 34638307680295) (lf 117661166649416) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 101165136265224) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1071967769371164708) (lf 2023603) (lf 2023603))) (node (node (lf 10470252690) (lf 2031736) (lf 10470252690) (lf 10470252690)) (node (lf 141300197744817) (lf 125359358771296) (lf 141300197744817) (lf 141300197744817)) (node (lf 761941) (lf 909834881834975240) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454609) (lf 7822239236948668891180) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 1130534358286712852) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 7453367388276404027404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961)) (node (node (lf 129754184655018) (lf 112162400469046) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472097415308) (lf 1130507971483648042) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 8191237158922709663770) (lf 1941613) (lf 1941613)) (lf 3309935)))) (node (node (node (node (lf 106663500726404) (lf 3219847) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819226795) (lf 7822320312737077985344) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 138003608961118) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 972878685319921696) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1638472) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8634085144969901506636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 91262015537160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1071957877524906022) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 8633941003393546321948) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 138000118751274) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 6272559594774731063308) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 122058139484240) (lf 3178773) (lf 3178773))) (node (node (lf 3691307043) (lf 8486421102795223040044) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 1130500273828397082) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007367) (lf 8191264177221939052564) (lf 15504007367) (lf 15504007367)) (lf 3440973))) (node (node (node (lf 1188989885118226436) (lf 123155772080156) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7583703057) (lf 8265105220901695832128) (lf 7583703057) (lf 7583703057)) (node (lf 14295916739) (lf 138001997496390) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913796782) (lf 101166478606372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (node (lf 499757) (lf 136353133035596) (lf 499757) (lf 499757)) (node (lf 12691792317210438565960) (lf 972868784883023880) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056427) (lf 999900283755282474) (lf 2056427) (lf 2056427))) (node (node (lf 6375596059) (lf 7896161312436369653788) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 138002265882632) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 693631310845132812) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293473) (lf 1071961172301447230) (lf 3293473) (lf 3293473))) (node (node (lf 162730942447652) (lf 8634103141776224976940) (lf 162730942447652) (lf 162730942447652)) (node (lf 1053955576194228418) (lf 1130514567882424352) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15504023753) (lf 999900282413105174) (lf 15504023753) (lf 15504023753)) (lf 3277145))) (node (node (node (lf 918828891648401540) (lf 128654404042796) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405347) (lf 7822338331533634011208) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237829) (lf 765688905285599240) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175177905) (lf 972881979022753828) (lf 16175177905) (lf 16175177905))) (node (node (lf 117658348609682) (lf 128658162139236) (lf 117658348609682) (lf 117658348609682)) (node (lf 105565935485086) (lf 8412724221582542372950) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454554312) (lf 111063023042568) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248952513) (lf 8781505959779352690736) (lf 17248952513) (lf 17248952513))) (node (node (lf 35736342732817) (lf 9150611967044938924060) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670172896167501956) (lf 137998105182220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 8191327255104513048646) (lf 3522871) (lf 3522871))) (node (node (lf 26941055131685) (lf 105565330604086) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 1130500274633703462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475786) (lf 7969714100451206758426) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613))) (node (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 126457259802696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 972859988789870600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 999917870841004068) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 136354475212896) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321741) (lf 1071964470836232200) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 999903583229689918) (lf 3178761) (lf 3178761))) (node (node (lf 8265006124671624773776) (lf 100067101294636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035945575462789314) (lf 1130494776001740822) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 59930162274341) (lf 8781559983183671934988) (lf 59930162274341) (lf 59930162274341)) (lf 3547567)) (node (node (lf 1433647) (lf 8265105215404137693238) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 138000118448170) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 792721498568949792) (lf 7315742765) (lf 7315742765)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 8486511180285328752694) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130511270421233712) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 7969741125347505913888) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 136352327729216) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 7896161338824648720460) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 972862187813158920) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 7453250308979743342630) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 8633850931400998748188) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027619828400288) (lf 131956697071716) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305045) (lf 972888576092618760) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1130511268676403222) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789637) (lf 7010456383720266088468) (lf 15369789637) (lf 15369789637)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651750) (lf 7896125303430559924288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 138001460625470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 61030076833871) (lf 8191210140623480274976) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 126457528238156) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 8855464088253328293964) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 108856349065224) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 891803991053746214) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084564) (lf 8265042150715703230492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 137998775795720) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 7305577262904345001996) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277079) (lf 7305793463174249873470) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427555) (lf 8412670155297269645356) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 7010456384819777716246) (lf 16577781959) (lf 16577781959)) (lf 3244369))) (node (node (node (lf 9887797121270329483268) (lf 136349911810076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751766673) (lf 8634085138372831739968) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130525565817438282) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 855780690384781348) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 128657222615126) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 972870983906312200) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 882798990822244394) (lf 2105595) (lf 2105595))) (node (node (lf 10805829783) (lf 116558702215196) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 7969687071156861091852) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 909834882237677636) (lf 3309863) (lf 3309863))) (node (node (lf 7181033515) (lf 126455380754476) (lf 7181033515) (lf 7181033515)) (node (lf 44535388921925) (lf 138000118136868) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112393) (lf 882787995705966614) (lf 16175112393) (lf 16175112393)) (lf 3490139))) (node (node (node (lf 647185) (lf 112162400469046) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7896161336625625464904) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217428) (lf 909804095508938760) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974899) (lf 972885277557686308) (lf 974899) (lf 974899))) (node (node (lf 1946378259) (lf 136354877866086) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047702576) (lf 9150611998930776129622) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6375956507) (lf 882809985133166600) (lf 6375956507) (lf 6375956507)) (node (lf 3195139) (lf 7969885249331675054128) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225552) (lf 128653330300956) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106405347394) (lf 1130494775867523092) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15369789635) (lf 792710505600253964) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 999917870841004112) (lf 3506491) (lf 3506491))) (node (node (lf 90673421184014633310388236) (lf 109963377180726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 1130512369261789222) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411765419) (lf 855785094605422618) (lf 131407411765419) (lf 131407411765419)) (lf 3408231)))) (node (node (node (node (lf 1161964990027153412) (lf 3408249) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1130525564072607792) (lf 14966972619) (lf 14966972619)) (node (lf 15906726093) (lf 7969786161343779700768) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 8634031101774372962380) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 792721498568917000) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 855785095410728998) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 7379517370382741323804) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 9150666053121420951658) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 999917870841004040) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 972886383511928902) (lf 3293453) (lf 3293453))) (node (node (lf 15235080355) (lf 8265042159511796252716) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1130522263792844822) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808365639) (lf 6125039689778361270292) (lf 61029808365639) (lf 61029808365639)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 7896161332227578953792) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 1130534361105285182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192090855) (lf 891800692518862880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 1671244) (lf 14161207443) (lf 14161207443)) (node (lf 4228210715) (lf 9150621000632472748108) (lf 4228210715) (lf 4228210715)) (node (lf 53332287348809) (lf 130849265975304) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018103) (lf 8781623047872106397734) (lf 17249018103) (lf 17249018103))) (node (node (lf 1302559) (lf 7896125283639350624284) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 137999849668616) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8781532989073698357310) (lf 3440925) (lf 3440925))) (node (node (lf 126456052375714) (lf 116559775957036) (lf 126456052375714) (lf 126456052375714)) (node (lf 7181262915) (lf 137999446999072) (lf 7181262915) (lf 7181262915)) (node (lf 127008828350631) (lf 101165136379926) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 109962706092076) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 8855464081656258527296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 1130534362850115672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171696) (lf 972874282441244708) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1252047977422446610) (lf 125359358771296) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 35738356211759) (lf 123159530176596) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930389) (lf 891809487940616200) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 891813893100847152) (lf 2105565) (lf 2105565))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 137998104821772) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 7010483400919983849484) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 8191327254005001420868) (lf 3309867) (lf 3309867))) (node (node (lf 129204227498147) (lf 9150666019036560490540) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162629) (lf 138001863180324) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355549855972) (lf 972859988790345750) (lf 136355549855972) (lf 136355549855972)) (lf 3408225))) (node (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (node (lf 1458324) (lf 116561655005256) (lf 1458324) (lf 1458324)) (node (lf 1761367) (lf 720657306387382280) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 999907975236206628) (lf 2056439) (lf 2056439))) (node (node (lf 86871888846994) (lf 1917034) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115691389089) (lf 131955757547606) (lf 106115691389089) (lf 106115691389089)) (node (lf 1558296054108602394) (lf 999903577189629960) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 7084369473998944649260) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 1130512368053829652) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007331) (lf 101164465651724) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 130304007577771) (lf 8412634131997808754742) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 1130534359494672422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 8191210137324945391642) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 9150666024534118629430) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 138002266783818) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 891813892027105312) (lf 16175177901) (lf 16175177901))) (node (node (lf 96767761850508) (lf 128656283091016) (lf 96767761850508) (lf 96767761850508)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 87966299193352) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 101166210482214) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 7822284264148849655836) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 16845283336) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 5903624713299868942348) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 972888582535184458) (lf 3260687) (lf 3260687))) (node (node (lf 6778298403) (lf 7822338316140471222316) (lf 6778298403) (lf 6778298403)) (node (lf 48933703852041) (lf 137999044345882) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219110) (lf 7969714097152671875092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 8855392024062220468288) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 1130522266879852612) (lf 5704933395) (lf 5704933395)) (node (lf 131407411994831) (lf 891803990382395428) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1243008891726479364) (lf 126458065109076) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414163271698956314) (lf 128656551526476) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 66526963769429) (lf 891803990382395400) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018041) (lf 882806693443436586) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 138001460477960) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 7231799293808627335180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 7969903271426765963326) (lf 3211553) (lf 3211553))) (node (node (lf 2617548809) (lf 8634085127377715462188) (lf 2617548809) (lf 2617548809)) (node (lf 129206375243971) (lf 138001058627616) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564863632) (lf 9150666030031676768320) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530389) (lf 720652908340805640) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952559) (lf 111063023042596) (lf 17248952559) (lf 17248952559))) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 128657088397396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454570708) (lf 104465953177608) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018081) (lf 999900284157935664) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1130507969470382092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 855760899175383052) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 8781560015069509140550) (lf 3309873) (lf 3309873))) (node (node (lf 128654404575394) (lf 7527136373262611120182) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344827939109294114947140) (lf 138003608223780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355549839560) (lf 7010483408616565243930) (lf 136355549839560) (lf 136355549839560)) (lf 3514795))) (node (node (node (lf 1695919) (lf 112163071557696) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 882787994900283400) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 118753162035236) (lf 2056419) (lf 2056419))) (node (node (lf 10604470418) (lf 6715389547731715719196) (lf 10604470418) (lf 10604470418)) (node (lf 106115288670369) (lf 126458870415456) (lf 106115288670369) (lf 106115288670369)) (node (lf 761933) (lf 107757508788232) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 909831590682116158) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649808) (lf 8264961094718503436332) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127008023109831) (lf 1130488178931875862) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 8781532961585907662860) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 1062946280693907596) (lf 8486457137089800208438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1130511270018580522) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 891797393983979546) (lf 7584194667) (lf 7584194667)) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 8265042170506912530496) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 138004682702958) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 999900283084193824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5570207763) (lf 116561923440716) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 93461307228168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 8191210143922015158310) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 9150449837458353291292) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 138000521404464) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 6493920523659648335884) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227925) (lf 130854232637520) (lf 3227925) (lf 3227925))) (node (node (lf 3691372583) (lf 8633995055385167888428) (lf 3691372583) (lf 3691372583)) (node (lf 13490512069) (lf 138001058578458) (lf 13490512069) (lf 13490512069)) (node (lf 15504007335) (lf 972858889278717972) (lf 15504007335) (lf 15504007335)) (lf 3457357))) (node (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 8412679173491640680512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 1130525565549002822) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 855777391849848868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408787) (lf 1736788) (lf 14295408787) (lf 14295408787)) (node (lf 499741) (lf 8265105231896812109908) (lf 499741) (lf 499741)) (node (lf 12691900407449987498056) (lf 1071947978161569800) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 893021) (lf 1071957877793341482) (lf 893021) (lf 893021))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 16844980232) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212121) (lf 6125012663782550487052) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 8191327250706466537534) (lf 3326241) (lf 3326241))) (node (node (lf 162730942447624) (lf 8855464070661142249516) (lf 162730942447624) (lf 162730942447624)) (node (lf 128656686547147) (lf 137999447359520) (lf 128656686547147) (lf 128656686547147)) (node (lf 16712081639) (lf 1071957876451164182) (lf 16712081639) (lf 16712081639)) (lf 3359067))) (node (node (node (lf 918828892453732493) (lf 131952938975276) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499315) (lf 8265060189303468556360) (lf 1499315) (lf 1499315)) (node (lf 121510599237781) (lf 792710503452475400) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952497) (lf 999903577189629988) (lf 17248952497) (lf 17248952497))) (node (node (lf 117659959222418) (lf 131956697071716) (lf 117659959222418) (lf 117659959222418)) (node (lf 864796144030826654) (lf 8634085150467459645526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376103963) (lf 12348686344) (lf 6376103963) (lf 6376103963)) (node (lf 17248821441) (lf 7305793455477668479024) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1130525561656688652) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 7010528436916257636364) (lf 7181459523) (lf 7181459523)) (node (lf 3359035) (lf 8781650087062056714310) (lf 3359035) (lf 3359035))) (node (node (lf 26941055131661) (lf 7527172402059630149686) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 101166210785318) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475754) (lf 882790193923653658) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457381))) (node (node (node (lf 2214731789) (lf 125357211287616) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 8855491107652069310536) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110882003) (lf 720660604922314760) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 1071975465952673828) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 7822194192156302082076) (lf 33537319477275) (lf 33537319477275)) (node (lf 869299194036617376) (lf 126459138850916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321693) (lf 108857020432392) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 1071961177267748926) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079184) (lf 7527136367765052981292) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035945575865450695) (lf 1130496975025029142) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13134604257418382426180) (lf 1071933684510752780) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178821)) (node (node (lf 3288719403) (lf 8412679167994082541622) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1130525563669954602) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 972865486348124192) (lf 7584194661) (lf 7584194661)) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 4228243499) (lf 8855446061760190873654) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1130512369932877872) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 8191102054232423186464) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 1572928) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 8265096220299510841420) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 1071941381091704840) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 828759099599880230) (lf 958549) (lf 958549))) (node (node (lf 33537319477269) (lf 8855211860285916020764) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1071967769371164680) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 999906881764573252) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1130512368188047382) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 693635711844433940) (lf 15906676933) (lf 15906676933)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 8265060184905422045248) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1130522266477199422) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503521126143666798638) (lf 7305793446681575456800) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161191059) (lf 128656551526476) (lf 14161191059) (lf 14161191059)) (node (lf 4228358171) (lf 9150611993433217990732) (lf 4228358171) (lf 4228358171)) (node (lf 53332287348821) (lf 111055640756232) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 7969885243834116915238) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 8633977032190565351452) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 137999044263944) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269275294) (lf 7453151215494289850380) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293463) (lf 882809985938522174) (lf 3293463) (lf 3293463))) (node (node (lf 127005875298467) (lf 8486457131592242069548) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996995) (lf 137999044706330) (lf 5167996995) (lf 5167996995)) (node (lf 16577781927) (lf 8191048005539336503318) (lf 16577781927) (lf 16577781927)) (lf 3293521))) (node (node (node (lf 9887797121271134814221) (lf 1277980) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 132504104607917) (lf 9150593972437638709312) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995625029) (lf 1130534361910591562) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946257) (lf 891809487940616228) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954848892909928580) (lf 131955757547606) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 8634085149367948017748) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930391) (lf 101166881308680) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 7969876238833885413418) (lf 2056429) (lf 2056429))) (node (node (lf 12819112095) (lf 8634040082585348653084) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 1130485979237498892) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 720652908609404940) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457321) (lf 7969903274725300846660) (lf 3457321) (lf 3457321))) (node (node (lf 10994736874783114616866) (lf 8855491092258906521644) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535388921869) (lf 138000520839204) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711983305) (lf 7969876227838769135638) (lf 16711983305) (lf 16711983305)) (lf 3162463))) (node (node (node (lf 647199) (lf 116560447045686) (lf 647199) (lf 647199)) (node (lf 12416606357) (lf 8265096218100487585864) (lf 12416606357) (lf 12416606357)) (node (lf 972894631594852500) (lf 76971182751752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 811091) (lf 999906875724562468) (lf 811091) (lf 811091))) (node (node (lf 237595) (lf 1884262) (lf 237595) (lf 237595)) (node (lf 1441187619047702560) (lf 125358687682646) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 5570650139) (lf 891817184522125320) (lf 5570650139) (lf 5570650139)) (node (lf 3219847) (lf 7969903263730184568880) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910173) (lf 9150666010240467468316) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504854519879) (lf 1130496974890811412) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15369789603) (lf 7969786150348663422988) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 1071978764487606352) (lf 3522875) (lf 3522875))) (node (node (lf 90673421238059478307651596) (lf 7822338321638029361206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1130514568285077542) (lf 130305886822541) (lf 130305886822541)) (node (lf 129207851638955) (lf 882806692369694746) (lf 129207851638955) (lf 129207851638955)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130534360165761072) (lf 16040714443) (lf 16040714443)) (node (lf 15906726061) (lf 8191147090228696973344) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8855392030659290234956) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 101165807435784) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 8412535038512355262492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6644359235) (lf 131957099724906) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 1071975465952673800) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 999907981276201030) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 1130525562327777302) (lf 48933703852101) (lf 48933703852101)) (node (lf 65428391780423) (lf 828750302298767380) (lf 65428391780423) (lf 65428391780423)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 8265096213702441074752) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1130512371275055172) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 909815091028377632) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 117661971955796) (lf 12013756563) (lf 12013756563)) (node (lf 3422904347) (lf 126457528238156) (lf 3422904347) (lf 3422904347)) (node (lf 66526963769431) (lf 765703198936973320) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 828759099868315690) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846491) (lf 8265060165114212745244) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 138000118136840) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 8781316788803793485836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 891817185193279550) (lf 3490077) (lf 3490077))) (node (node (lf 126456052433063) (lf 8634040091381441675308) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175328513094859710530) (lf 1130494776672829472) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383)) (lf 3424597))) (node (node (node (lf 95118293049477) (lf 112161729380396) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 125357211287616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974708232082422267924) (lf 1130534363252768862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792661942320) (lf 104465953177636) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1252047979033059346) (lf 126458870415456) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 35738356211743) (lf 125358553464916) (lf 35738356211743) (lf 35738356211743)) (node (lf 136903762026697) (lf 909823886718533640) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 909828291610361904) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 8634085118581622439964) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1130494775330652172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 720652911562194956) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326251) (lf 8781623064364780814404) (lf 3326251) (lf 3326251))) (node (node (lf 95669055742114) (lf 131952938975276) (lf 95669055742114) (lf 95669055742114)) (node (lf 44535388872717) (lf 138001997414436) (lf 44535388872717) (lf 44535388872717)) (node (lf 131956832239816) (lf 720660605190799386) (lf 131956832239816) (lf 131956832239816)) (lf 3440993))) (node (node (node (lf 1695889) (lf 136351656640566) (lf 1695889) (lf 1695889)) (node (lf 1507476) (lf 8265105225299742343240) (lf 1507476) (lf 1507476)) (node (lf 52232775721031) (lf 972858889278226440) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 1071965570347876388) (lf 2023651) (lf 2023651))) (node (node (lf 86871888846994) (lf 136355548954736) (lf 86871888846994) (lf 86871888846994)) (node (lf 141300197744825) (lf 136353804124246) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810525) (lf 1071961172301299720) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8781650074967428808752) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 7379517379178834346028) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023060679) (lf 1130514567077117972) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 972878683977744396) (lf 15772442819) (lf 15772442819)) (lf 3375425)) (node (node (lf 130304007577741) (lf 8486421108292781178934) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 1130500274902138922) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224435015574619766954) (lf 7305793443383040573466) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 16845832272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906676941) (lf 909828290536620064) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8412724216084984234060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 972865486348091400) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 972878685722574886) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 137999045009434) (lf 15235326147) (lf 15235326147)) (node (lf 6510338127) (lf 666609713080860684) (lf 6510338127) (lf 6510338127)) (node (lf 3293455) (lf 999910180299456586) (lf 3293455) (lf 3293455))) (node (node (lf 6778363941) (lf 8265060173910305767468) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039095364) (lf 1130494776270176282) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13208400238163494748198) (lf 828753600833699860) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375437))) (node (node (node (lf 107762072780933) (lf 116558702215196) (lf 107762072780933) (lf 107762072780933)) (node (lf 4362477585) (lf 9150539929242110165056) (lf 4362477585) (lf 4362477585)) (node (lf 712787) (lf 1130534361507938372) (lf 712787) (lf 712787)) (node (lf 131407411994799) (lf 972868784883023908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 128657088397396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371210584090) (lf 9150666036628746534988) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 66526426865737) (lf 909818389160312840) (lf 66526426865737) (lf 66526426865737)) (node (lf 16711884985) (lf 101166478917674) (lf 16711884985) (lf 16711884985))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 138001863180296) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 7453160222693544607756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244321) (lf 972881979022901310) (lf 3244321) (lf 3244321))) (node (node (lf 3288653833) (lf 8855446056262632734764) (lf 3288653833) (lf 3288653833)) (node (lf 1053955576194228418) (lf 1130507970812559392) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175128805) (lf 891813891356016662) (lf 16175128805) (lf 16175128805)) (lf 3178841))) (node (node (node (lf 774704907479523460) (lf 125355869110316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 76968229961736) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194289) (lf 118759604551716) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782210711) (lf 1835104) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 131955623329876) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117012018962530504) (lf 107764488110088) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018049) (lf 1071957878195994672) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627843104918) (lf 8486529180390187106332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 1130512367516958732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 76971182948364) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 972886377069412422) (lf 3359031) (lf 3359031))) (node (node (lf 128654538793122) (lf 7822284278442500816950) (lf 128654538793122) (lf 128654538793122)) (node (lf 100344827939109294114947084) (lf 138004682096676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 7231844337501482516506) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 113261375897744) (lf 116561118134336) (lf 113261375897744) (lf 113261375897744)) (node (lf 65425170161703) (lf 123158724870216) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 891795194289242120) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056403) (lf 122052099571748) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 128657893703776) (lf 141300197695665) (lf 141300197695665)) (node (lf 761885) (lf 972885277557686280) (lf 761885) (lf 761885)) (node (lf 3547567) (lf 104465953325118) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505680) (lf 8486322023603420708908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 963883583378350274) (lf 1130491477466808342) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 59930162520133) (lf 891789697402585100) (lf 59930162520133) (lf 59930162520133)) (lf 3506497)) (node (node (lf 129753983303820) (lf 8855392018564662329398) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465227) (lf 1130512369530224682) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 909811792493494298) (lf 7315742821) (lf 7315742821)) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 9150485886046581620800) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 1130511271360757822) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 117661435084876) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 123158993305676) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 96760244764680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 7305793449980110340134) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 105563585773596) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 138001460928574) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162911) (lf 828743704692031500) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 999917876880851032) (lf 3162391) (lf 3162391))) (node (node (lf 6912663591) (lf 8855355984270085161004) (lf 6912663591) (lf 6912663591)) (node (lf 14564270279) (lf 1130507970409906202) (lf 14564270279) (lf 14564270279)) (node (lf 16577847527) (lf 5903651740395191353366) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 42334217805837) (lf 126454307012636) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 1130534361642156102) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317913600174) (lf 93463857414180) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312389) (lf 123159664394326) (lf 10537312389) (lf 10537312389)) (node (lf 4362575917) (lf 8855401042256591503444) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 792726996127137800) (lf 123709622509781) (lf 123709622509781)) (node (lf 892989) (lf 7453340383171314171946) (lf 892989) (lf 892989))) (node (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 138003205521416) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490649) (lf 828747003226963980) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 8781623061066245931070) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 128656552321218) (lf 1130525562998865952) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175128777) (lf 8191210135125922136086) (lf 16175128777) (lf 16175128777)) (lf 3391835))) (node (node (node (lf 918828892453707908) (lf 136350985551916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466531) (lf 8486421118188385828936) (lf 1466531) (lf 1466531)) (node (lf 119311307415701) (lf 101164465094664) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 1071961172301299748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117659959279767) (lf 136354743648356) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015575691422) (lf 9150593984532266614870) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241804315) (lf 118759604551688) (lf 6241804315) (lf 6241804315)) (node (lf 1157561459784024256) (lf 882802289357127728) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10625612834976808796176) (lf 9150620974244193681436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 1130534357749841932) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181459491) (lf 7231889365801174908940) (lf 7181459491) (lf 7181459491)) (node (lf 3391803) (lf 999910174259544138) (lf 3391803) (lf 3391803))) (node (node (lf 24741897609229) (lf 7896107283534492270646) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 138001058676774) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355929156955920744490) (lf 1071941381091786778) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506533))) (node (node (node (lf 3288473613) (lf 126456722931776) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 128656283091016) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 747682203089190920) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 1071978764487606308) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 7895981168451274506268) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 8855491123045232099428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820749) (lf 972886377069330440) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453062800) (lf 7822284272944942678060) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035945575865442498) (lf 1130500273559961622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13134604257418382426148) (lf 693635708891643924) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195205)) (node (node (lf 3288719399) (lf 8486466144289054965814) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1130534359763107882) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 999887084515000352) (lf 7584194637) (lf 7584194637)) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 9150593966940080570422) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130514568956166192) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 7969759139746015428640) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288604689) (lf 112163608428616) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 8412670172889455689804) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 87963346403336) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477261) (lf 9150359765465805717532) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 128658296356966) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 118753162035208) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 909835988728627270) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 9150449846254446313516) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1130514567211335702) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741859012) (lf 7969687075554907602964) (lf 129757741859012) (lf 129757741859012)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 8633995066380284166208) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461298487312) (lf 999903578733396030) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143398363182) (lf 882793493264105504) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 131955086458956) (lf 10403111059) (lf 10403111059)) (node (lf 4093992987) (lf 125358016593996) (lf 4093992987) (lf 4093992987)) (node (lf 48934106603593) (lf 5369004040) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 972868784883367974) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990878240020267148) (lf 109961632350236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 137999446966280) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 666609716033650700) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326231) (lf 7969876249829001691198) (lf 3326231) (lf 3326231))) (node (node (lf 100067236438178) (lf 8634031084182186917932) (lf 100067236438178) (lf 100067236438178)) (node (lf 7181279307) (lf 1130525562596212762) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 828750302432985110) (lf 15503777959) (lf 15503777959)) (lf 3342673))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 123158187999296) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 138003608223824) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 909823886718533668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8855446078252865290324) (lf 4362592303) (lf 4362592303)) (node (lf 136903762043081) (lf 855780690384781320) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056413) (lf 8781650071668893925418) (lf 2056413) (lf 2056413))) (node (node (lf 14966595743) (lf 9150548916650155622428) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 6125039685380314759180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195179) (lf 972885277557784644) (lf 3195179) (lf 3195179))) (node (node (lf 96218878664867) (lf 9150638997438796218412) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 16845832228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081609) (lf 891795194960723990) (lf 16712081609) (lf 16712081609)) (lf 3318163))) (node (node (node (lf 1216014783430770704) (lf 123157516910646) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1507506) (lf 8412670170690432434248) (lf 1507506) (lf 1507506)) (node (lf 990909030104334484) (lf 972854491231649800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 679987) (lf 108857020432420) (lf 679987) (lf 679987))) (node (node (lf 253979) (lf 131957099724906) (lf 253979) (lf 253979)) (node (lf 1441187618913386528) (lf 126458199326806) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1558297154291384394) (lf 104458973855752) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3227907) (lf 972874282441506864) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511682) (lf 1130500273425743892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772475619) (lf 882806691430170636) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 90673421238059478307602444) (lf 7896125297933001785398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472097464516) (lf 137999850012710) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234498250) (lf 101165405175834) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 138001461477438) (lf 14966972615) (lf 14966972615)) (node (lf 16175177957) (lf 855785095008075808) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 116561923440716) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 882793492458504200) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 9150404801462079504412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13356277955) (lf 136355146301546) (lf 13356277955) (lf 13356277955)) (node (lf 1008927826794610844) (lf 5534689831825006821388) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211535) (lf 1071965575314260038) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 8855337969871575646252) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1130534358420930582) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 7010483405318030360596) (lf 61029808136231) (lf 61029808136231)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 8486457142587358347328) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130514570298343492) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 972865486348484640) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371881738282) (lf 8855491109851092566092) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 66526426882121) (lf 101166210138120) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130745) (lf 7010555475006696325162) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846487) (lf 8412634117704157593628) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 138000520839176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 5682272791614206427148) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 7969885257028256448574) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652258) (lf 117659287601196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455107) (lf 1130496975696117792) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 828755799991205910) (lf 131407143297191) (lf 131407143297191)) (lf 3473749))) (node (node (node (lf 112710479093893) (lf 116559775957036) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 126456722931776) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 666609712007053320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792527724592) (lf 107764488110116) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1252047979033116695) (lf 128657893703776) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 126458065109076) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930377) (lf 96762392346632) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754267504860) (lf 101166881570864) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12819095703) (lf 8855446047466539712540) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1130496974353940492) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564909216) (lf 7969714092754625363980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391789) (lf 909835981749305414) (lf 3391789) (lf 3391789))) (node (node (lf 1053937981860438178) (lf 136350985551916) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51132727140365) (lf 138002265882660) (lf 51132727140365) (lf 51132727140365)) (node (lf 136354878750920) (lf 6125039693076896153626) (lf 136354878750920) (lf 136354878750920)) (lf 3473761))) (node (node (node (lf 1433759) (lf 1490998) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 693636807732150280) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 972888576092618788) (lf 2023635) (lf 2023635))) (node (node (lf 10604478619) (lf 1966192) (lf 10604478619) (lf 10604478619)) (node (lf 106115691323553) (lf 8486529217773582450784) (lf 106115691323553) (lf 106115691323553)) (node (lf 794717) (lf 891820483057057800) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 882809992917844030) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454621) (lf 7527091331768779194412) (lf 123708011454621) (lf 123708011454621)) (node (lf 118211393151171) (lf 1130525562193559572) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 1071957875780075532) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 96768634470540) (lf 9150503894947532996662) (lf 96768634470540) (lf 96768634470540)) (node (lf 8707854107422429315212) (lf 138001058709546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444022773874507946) (lf 7453367395972985421850) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 138003206307928) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 101165807829024) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8486511192379956658252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 999887084514967560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 8412580074508629049372) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 137999447662624) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 6124985642184786214924) (lf 6510338079) (lf 6510338079)) (node (lf 3326223) (lf 118759604551760) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 8412634126500250615852) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 1130496975293464602) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911075) (lf 909808493958610964) (lf 16040911075) (lf 16040911075)) (lf 3391821))) (node (node (node (lf 4899086345) (lf 117658213859356) (lf 4899086345) (lf 4899086345)) (node (lf 7583834161) (lf 116561118134336) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 1130514570432561222) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796814) (lf 792726996127137828) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10537312403) (lf 131955623329876) (lf 10537312403) (lf 10537312403)) (node (lf 532541) (lf 131955086458956) (lf 532541) (lf 532541)) (node (lf 66526963769417) (lf 91264834125832) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315055288) (lf 972878685991010346) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228112411) (lf 112160655638556) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 138001997414408) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 675616915288408076) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277089) (lf 999903577189777470) (lf 3277089) (lf 3277089))) (node (node (lf 3288637449) (lf 123156845821996) (lf 3288637449) (lf 3288637449)) (node (lf 113263389532354) (lf 1130512368859136032) (lf 113263389532354) (lf 113263389532354)) (node (lf 16711999717) (lf 101165136740374) (lf 16711999717) (lf 16711999717)) (lf 3227993))) (node (node (node (lf 918820095555379332) (lf 126455380754476) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 450611) (lf 136352327729216) (lf 450611) (lf 450611)) (node (lf 117112149942421) (lf 747674506507681800) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363505) (lf 130854232637476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100066162565266) (lf 126459138850916) (lf 100066162565266) (lf 100066162565266)) (node (lf 105565935550622) (lf 136353669906516) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454570696) (lf 108863999754248) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952545) (lf 7969849220534656024624) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 8634103132980131954716) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1130514566540247052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 972854491231846412) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 999907975236288582) (lf 3408183) (lf 3408183))) (node (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1130496976098770982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076604459) (lf 720660608143589402) (lf 61030076604459) (lf 61030076604459)) (lf 3391845))) (node (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 125357748158536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 82468740972552) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 130849266335780) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 7379472334386467536924) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 131956428636256) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321749) (lf 999906875724562440) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 972881985465417790) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079196) (lf 8633895976193365557292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177416278210) (lf 137998775910422) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 55531981545509) (lf 909804095912099852) (lf 55531981545509) (lf 55531981545509)) (lf 3522881)) (node (node (lf 129754184654988) (lf 116560447045686) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465223) (lf 1130514568553513002) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 747685501624156192) (lf 7315742797) (lf 7315742797)) (lf 3457393)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 1130512370872401982) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929895) (lf 855771895499833376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 123158993305676) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8486529206778466173004) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 12348325896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 882796791798988838) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 137998104625160) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340878) (lf 7010429357724455305228) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211543) (lf 1071975470918910040) (lf 3211543) (lf 3211543))) (node (node (lf 10847144912193109418018) (lf 9150503889449974857772) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564270277) (lf 1130511268944838682) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 693636808403271702) (lf 16040911047) (lf 16040911047)) (lf 3178833))) (node (node (node (lf 9887652997286160605188) (lf 128653330300956) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 132503030849709) (lf 8412724209487914467392) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 138002265931850) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317645164718) (lf 972870983906312228) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670533) (lf 125358687682646) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 9150548947436481200212) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 101166478606344) (lf 119311441764553) (lf 119311441764553)) (node (lf 761917) (lf 7969849217236121141290) (lf 761917) (lf 761917))) (node (node (lf 6375858207) (lf 8855392004271011168284) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 138003608223752) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 7010456379322219577356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 891820483728162884) (lf 3227943) (lf 3227943))) (node (node (lf 58827026571307) (lf 125355869110316) (lf 58827026571307) (lf 58827026571307)) (node (lf 128656686538946) (lf 1130534359092019232) (lf 128656686538946) (lf 128656686538946)) (node (lf 16711999689) (lf 7305793441184017317910) (lf 16711999689) (lf 16711999689)) (lf 3440987))) (node (node (node (lf 253969) (lf 1409068) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 8633995070778330677320) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 882782497342062600) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 891820483057057828) (lf 974947) (lf 974947))) (node (node (lf 963870386419851410) (lf 1867876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 6241738779) (lf 122058139484168) (lf 6241738779) (lf 6241738779)) (node (lf 3162371) (lf 7969876242132420296752) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884652048) (lf 126454307012636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 1130485979774369812) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 7969759128750899150860) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 1071967769371213898) (lf 3440955) (lf 3440955))) (node (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1130507971215212582) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407546245323) (lf 828753601236353050) (lf 131407546245323) (lf 131407546245323)) (lf 3539301))) (node (node (node (lf 5435957261) (lf 128655746220096) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 131954818023496) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 101165404733448) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126035161941164210) (lf 828755801064947750) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 33537051025429) (lf 8412490002516081475612) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231119008) (lf 9150639028225121796196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241820701) (lf 999907975236206600) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 909834889216999492) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 138001058545686) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382180388) (lf 6125012668180596998164) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227973)) (node (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 138001058758704) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 6494001599448057430048) (lf 7584194605) (lf 7584194605)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p38063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43767e78c3ea1b7433c86350d98d722fdc7e78bf4a1af06142c7819ea1ab201c39f50d381922dea868c08300fa2c7a867c1b1036a2ca2866c1df03b62f0a865c7350dfb201c37e50c98d722ce47e78b36a18f1b9486150c58bae2f92861cbc1036e2caa860cbe51f9e2f8a85fc3fb17cd42f6033906b01a142ee23584770a522fa285cc08b00cd42de414875aa16b01c416e50b38d7242c67e78c38810f021c0418b26a15f04bc09a8b90a15b1ae450850ab8cee19ac0a29037052e0b72854cbe50b1e30da853c8190e09429635c8b951746163c7e78ba0a147022c5f34f898cd21b047c487fca14330e483e8c46a13f15f4815c66920561f5239ec73d10321d1a84ec16f060541f6207907ca1371c3440b8702a13310042028c36a12f1e2c376c0670dda1c5a374c6e9212b1c44033509380ce0d8c3889091900e1e12847c11902e5423636186770cd60a5c18182d4a1170c2c844c47706cd421e2c78362a10b004c0ea5083843207525ffc26f17fe0b5283fd07f20c642060898bb0a0ff04b40978b99203e2df283ec4950a512ffe1758bfea0f7301c7e78c04a0f33f3c61d50778e42032283ac095013a40c45cb47538ea6019a839c6c50d86197460a8647139941c62718bfaa0df41ac0335069a0d2019a836c8070e4141ae39088070e2141a63898fbd01911d4e38a823b0dd71bac3a95067a0ce2e9c09e8b72a0cf04d409c8b8ca0cb175c5c35063973204d45be505f8232406a82ec8170e391b96372821d0cee417c0d3502980ce407680e86f8966311dc06846e5843a40a460d86b90026005c8188b3100e204ac0a98145077e4174009903102fe418c3728b991816138c60346e5836e076459c82070802175c0e287470dca1c3c03380871722138c5de506397262f4c2718bce9663087416e8281178e2ffc0db8b30a0c32e1c2718b8ca0bf0a0413350118d8601a4046901097972f2c5948385179941765cb8bfb09c62fda814c6b920b9306e36286b92052414c10e8c1b03e241760c381d49837414c82b8c1aa0b716241b3505985be057282bc2e920ab0a0416a505397aa2fac0d98b40a0a30b7c13782d4a09f04d4064504d843a0a5a089c11301dd412e36281f69f3f0f0435c8fcf07ba30f461a8c4907ee0c1c1c086e1189a102c29285290a5611ac7cf5049902e1e02370c3f70272019c38687110dc21ba43cf87850846144c1b0504790321c3a822c1450426410e17782d8a05340a460d50418e62057a81ec087207940fe16c807505be0fcc81ec15d00ce40ee80e8730a07301a41255037828a0bac16c5035813a019c38687110dc21ba4398872102be40ce28980caa063052c079502f813e035a816c7230fde1d02814d031205e0a74814902717fa0b64034824b205940c6814902717fa084c816502fa052409c5fe82d505d240b660681d917a940a6814902f18360a7481682dca05f40a416c902d843a084c5f58c0d03622f52815c8290ff940a635c86750cd6054c0a7814b189a2e3c5d484e3188a3f3c61e84a108ee26ba813c6b92041409637587428fd3207c3f450238506035a810c21903a1407e05380f2a03b205c386501b805e015280cc6b908060ffc80bcc3d1f9e311280ac069202701ac16e47f78c961bc637887f6a0230c0c16c500f861e0b5a806c40f0a510b5e33a866b06ee0de4207849a85ab0b5c03782d4a0171ae41108641201301c416c5007867a1d6628484608deb1bd43ac500589821ada801c189031619fa379c6f310251db63b682e4a0031a24351410b81ca042a7f3cfe70eb51bbe40686ef0ee20b8a7ffc25b04d11bde37b876c9ffb14dc342842f0f9a1eb42254ffb886e13047fb4ff9886e142c7fbc0c108c53fd63b6875590521d527f9c0730a4d3fc629a87ab103e1f2a7f7c15b05c9200640086688f5b203c3d64fed99a632fc1558c7e9fd71f0c3e987629fd31ea43ddc8290f753f9e41488089fcb024412547b390521eca7f1c249048201d27f0c6510d9d3f7e00980150ae13f76286804902da04927edc21903993f6610b81ce9faf203440787cc9fab1a14253842f08913f4e006801506a53f46365850502ee05d40a282fc893f0c5c24f4fcf88120c5c1df4fcd8b3219fa7e5c6d30dae174a7e4c40f02a23f1e24a85209f8b01b403881749f870ddc34c83749f83001400083f7070e11c41b080cb1f7f1e1c7dec7ef0e453eee2048fb986ee3ede2cc85a30cfd3ed636087d9101e20827d9c40906e93ec635c8b3f1f5f102c1df4fad882601d27d5c0a508813ea628283ec9f4f19b433c849a8f8b051c290451987f2109c28c879f102e1f127d2c09f018905f628283f082ef05f403481769f4718643674fa181220bcc1284f9f86c2108c7cec7811f37205c3cf4f99842a18fa24fc409076d126624f866f09313e5e36186c70aa1148e59c84e3167d147e29180710a3d3e5633e82669f271b04171881d103e1dba7c8c6190cea3e3e28686ce9f1b13cc1d385f71f17139c36087bb1f1320a440d4f87843607427c2c18703993e0e34086a50afa3e0640587d7903e1f5a7bfc6751efb18647bdc5050d9d3de627983a709d53dde27784e89eeb02bc0764f738d0212dc35446a78d021a343534f71887210ec00c4f6f8bfe08cc3274f6d84ae0b1415b82ae9ed7061c10b81ae9ed313bc2898f67886a139a351c6810d45) (ReplayFast.packedGroup 6 0x302c0788b6f049603d487781d7007e2d6a8cdc14d0d7246646218fcf18760fdc623519980e201bc35c83fd080230ec626916f8b5e1902165c2cb029a09bc8ba8be9225a2fec3b6807100de1ae40d38017230e0efc62685d718850b2e8ba8141029604ac03786b922de407c5ef8bad218246548c48bd721e207540eb801301e22f0407a82cb10321c1401f8b4d22b206dc5ec42cb8e1e1ccc03382cb02b946268ba90c122e6052c5ef901f0eda04ac038806f0d7208140338711100e1e148c48be50bae2fac32085892116167c5f15195803a007c5a690ef16c546268ba90c122e601c435c8fcf077e2f8c182831108ee0d841c28be0a1831ae4860516f80e201bc35c916f2033101c1fc8403203219042d78c38a2df44b40a591890f0a201c388919517e245bc1039187185546568c48785100e1c448968141025646545d78081230e019c8cbc20d17f946568c48785100e1c440a0812b040a45dc0335189a312465282dc07100de1ae46108fcf077e307c00b830508ee416c0d75195a25a09bc0a0814b025601c403786b9034e004c00b80f1077e03d45dc8c2117ee020410280670e1a205c3989193858a05728c4d12d04de45cc3b6806f2312175c0d685890b4e422c5fa518984de45cc03781ad0b12422c8c385a7187945ce8ba876d028205340a58b6902562de45ba8b81171a44b4040917316f608140338711100e1e148c4826f23262e1c2eb9187171d464e038806f0d723f3c1df8b85002e0c1418881af170616248c8c38506c5463e2c481a8a3132da40a68b8d22e6052c5c0917516f244b45bd820502822dd4040812b00ce1c4c3f7876923122df417082d0a31b14c4214518b85a2190c16f8250a3132da40a68b8d22e6052c5c0917516f244b45bd820502822dd4040812b00ce1c4c3f787690eda01c4034806f0d8a1ae48c38b8f0bae0b445c382df07760efc125801503ea014c078518780e201bc35c91858b4219028c1c081010e2ec28c0c1b522ff06cc5e2517d880e40628bcc655177d45d60a081b3029a45d45b4814b0cee19ac0cb829b22f145ee39b87230256032406780950a2603c407a815ea2f32eac36386c317a62f442a68531141145de0408085177545c609580c902ba02548b85175829645d413981b3179140ee033903b02c545d65b48b7783662dda8b9c6b907fe100c5c38fcf170945c607a80f0a2df052c0a08bb501020534614812b00ce43de1ff83f9080643da8b6cc0104e62df282cc12b00d201bc36281f51756416412551698406061435c87130e82019c0cf85890c4619048b4516b825e03bc07980a10d8e055c094808f012a03d4101818501921c7439188170fde1cc4389874102be019c0cf852b07e6188c03a8525042a45a680c8c4ca1e7084c87950478016019c82386e2a2cf195431c5163a2c62ea28b2c3bf179d458e1558bfca2c30efc603477f900e1dfa8afc09f20451e2e3b5878aa2bb07e4047915917ae08141038bdf17d60ba48adc65504a1456635c81e903a1455e35c83f3217e2fac8aac21522a7195431e5151a136019a8a7d0eb17b1407e0408079175a407c5a640998132025c5ca8b6916f145368968bc2a2971dc417351498cee099a8a3c079007e00e48a2c6fd0e0d450e04e80c8a28313bc21a851309d144fe2898af0a27b052c89dc21305b144e607980a1025144de15e822f05cd44d636286b9226707dc898c1f5225f083c0ea512d8d7244823aec81f0eb944ae040812f02ba0324894d06d0e69449e14e8294a24b2e543a5c1b317251c2e3a587c70e15448e8228b988ee320343b846ed8dda1e9a890c187042e075288fc211034d4476352911b8d82202c40f881c8e8b1fe43a2511987124076033901d007143fe363867521fd1bce37987b0a22f3f5c29b5115836e2e4a889c2e905a9444633b826aa14719dc851510fa18e2f623dec81f0f79443611b82e28edb1ae4475475b8eb620a43b6480d901e2032885c71500cd44265ce8b691701441e822904a96ff2dfc882cb6917351eae40f87aaa20707545f8510185be42b287fc4bd08c543f61748b9aa15b1ae485682c514a11bde17186f70eb543ee0b78300a1f31b0c362865ca1ef42cc61050f59842100461550f18d7243c2879c14b05b943c60e981d1002601bc079501f8282044a5b4c149203d2d4e00e801f16a62da4877c0a1022a03c282fc08d20bd428e8748268a11b2e5c2eb8ba2a0e7423460d90a3044a41ca846d0a3211a2f740d88bc68a47148c592508d8442423416e90a3204e1ae414685a10c7219040d4864307e6104c009903120ce0b6416f8bef182a07ec0458752a11b088485182250d861ae4038812b0296053c0a981450c820c0c84685af05aa09bc4c48c111832100c114823516fe2e6c23b90df813a42f2861c1fb03fa2f5a83ac4130a492cc65fd8bf520ea04f459850a3a19e428c14090c2a147433c11290c721be088481b90ed215e409c35c82d505ba0b7c03881530c8218f432185a117ae428c5f481fb0ea6430620183ff218143b60a7828305b9437e11290c70442052c86f50eb836e2f02874c0a12061439e034901aa047053c81150e58d7218e4320864307e61d4a871cbb9025e2e1a86fd0df05b942be8578b73025a2dd2870c12b175e04b40978b97203e2dea86dc22521b51d1e0e28067208e1d1a86fc29d05b1)) (q (ReplayFast.packedGroup 6 0x138c5fb81d122b2075c5a48b56a18f06cc5a5508780e201bc35c83a3077e005c182831103aa2fcc5eb8bd321b12f2e5bb8bca97a7163c8c84bcb80e21ae40cc814f0286101c095806717960efc1828fcf0e22201c3c28bd3175a2eec5db8389210d2f4e0cc86b900e2053c203812b00ce2f2c1dd83c11f9e1c3440b879f05562f4a80fc58f17cd2f4e6118c1f0a620e242114bcb85562f1e2718c2096ef06640a19176833306645bb4bab833205445bbcb7716f11d9e038806f0d72454a373c73f100e1d9c1684623828e054c5da41998dce188c0cc80c700de06cc5e490ab17551ffe06084668e97207c3ff86688dcf188c0cc80c70cee19ac161829b0dce1d2c5e2c1b317a51d2e0a3874983662eaa373c27304122d6c16180c7013214440aa812b0cd61ae433a809d09c6039448881671412144c28a89ff217a128404290dc8c4706645d6806f018e42ac5ef8099172a30940cc8bad028e2fa40378099172a01c435c81d5002e0efc165c4e317c9066616587490332188c373826f22262f72373c2cb0e9206640a98be901322e54040812b22861c7440b873102c614c45f346238e92054c165819900e201bc35c8bd9218e190431e8be902ae031c363866b0d8619d42cf85bd17ce15345f184a10a6211dc1c48a6c8333054c0408099025601c435c86230e962f1439a8737100e1fbc37387210e262f1c0da819b03322e64605809d00ce002c1ff830522c12f1e040812b0002032c0da819b1816019c23b83f907fe42cc6034bc58e960204095816302a606d4605853118111d2e311826f222606cc5e3462381321d2c0da809d225603d431181b3178a0ba45e347498e922f2c0d982cb01322e4c80cc09d01ca44aa5e5cbcb0e931d245ef4c2585562f5a3a4c749169a02645ca806f05562f5c8ac914e8e9302645ca82cb010204ac03786b901f2057439b82ab0fde2f5c38481d103ae007401f42cb85be0b2c13782d50e922f2e1398bcb184a40640108bc8a03302645ce809d02ae031c0aa8081025601c436386c30d7200e437c88170dbe1c7400580cb060a11ac1df851f18421544184830b183a307c616c39906e9309603786b902fe06148814bcb82ae031c04c815518460e241c98bcb183e12046124bcb86fe01c41c4838f183e30745e0c30f06e92dbe065815f16c711ac5b0c52b0a3d1d2616f82cb04de0b541628bde85970b7c0408099025601a403782cb0c462e548a1871d0e46205c3f787030e261d240338bc1004206dc5ec8bdd049645740eb8b6116992d2600e8b608e9343045f4815317be0b848ab8bd88c4702643a581b522fe04ac8a187230fde1c7440b870316921d24040806900de06cc125825103ae2d8c311820b0caa2f525b1c06f0d7205fc00181d5169e2d8607c803e8c471c4c09580670e8201c403786b9033e16243208bd50c4603944b147498256450c39187ef0e921d04389808100e201a403786b9030a080c033819f0b12092c32081d7038a45a431182ab02a630aa5a4c081025601a40378b5b22861c8c3f787130e821d240da81b3178a4564125825103ae2f0c0c282030caa0714033819f0c462f52165c2cb0d8e055c04c812516b606cc0da8b4909c62f14037915917a62f0c0a982ab17912d6e04c874a969303d4040809902561ae45a487ef0e461cdc8a180cf02be2e8c235852b1f9e147c5d08477174d2d260ab80810dfe2d2438986c702ae02640928081025601c403786b900462d6c7e783bb07ba014c6168c3103a20fdc5f9820300cd2d6e0108bce96931b1c04c8125007206cc5e780710d723f3c1dd83dd17950b2e36381570132049404080c7025601c435c8b9522861c7439188170fde1be438982cb17ca3f3c1dd83dd17c62f9c5f083890753008c01c42cb825619dc33584e317d2054c14d8bdf22020b1c1d48066813304ac03786b9029605340a0917522e60b2c5a4901f17be2fa45d6919523122f5c87881d503ae004c07880f501320b845ec917b22b21fbc5a68709007d02668ca901f02ba44ac39b80990fde2d8c38490ef007e2d325a4c07100de1ae45ad901916b644b41659173028205340a58b6902562d845f88baf01022dbc03387111692201c000907696df44b45d7807100de1b1c33586c30d7219d41068bfd0c8216bc2a68bf909422fd4298847715bd2d268b98141225a2ebc040814b17e22d6c165812b00d201bc3868711102e201c38187310e4203248b8809505be0b840788bed01ea092c5a481d7007d2d868cd82cb22e6052c0958b6100022d4c064820520dd2d868cd8b5b059645cc0a5812b00e201bc35c8b6101e2004c00a8095077e032439187ef0e261e1c0338205040e06a46108c2b0b1216bc8458c1e96c305045b0918302962d8482c80f516b61db40958067169207045b75059840a07ec6004b6196b61db4095905923362d240e1806696930b2c8b9814102561c4438988070fde1c84064809722f62d248778b60a33705048bb505981ea44b43b68141025600ec03c8b6f037e0774033870d102e1cc482c4b6f80f22d6c1659173029604ac038803f228e1c1c382837f100e2064390870f019e019c2358477040a081c60f8c2b0b5e0dea5add12d059645cc0a0814d029604ac034806f18522ef45fd8081040a466c033870d0e22205c40387030e621c848b880c905be0b8404a8001012e) (q (ReplayFast.packedGroup 6 0x2fe45bd840307123efa87bc0c709c6404407480e501324184610822105ba0b6413782df22562ee481b8c12a023404480b8c29044243b460c501785562d6e5fd912d16b5404606390f71706088404c82d921da138c36386c50d72405c20683bb077e01d431e8311049240441f850f789c6031c87b86b9202e10341dd83bf07820c148a681f904421b84611514d8d8a1ae42719017081a0eec36383bf06220fc418283c1013218f403a8641011e01242de9103184643b4808510381ca0e2437081c31249405e6108221202d43de04c86c70d8a1ae487b840d077642cc1df8bf10622088487683f100ea023c80850f797ee308410c9017a1da304a063c4e30556405c311912d018e42ce35c90718436075400b840d077d405e1559016a0a3086c5fc501789c6026436386c50d7230ec20683bb077e0f0400b830506220fc480b86e117f240d610d81d48dc302141c486e0a02f1ae40fc81ff00ea07540478bec98772fdc0aad12d018f2f940d98bce81330264063808502aa2e920cccc4d08ee2e3a0aac155028a031c0428199225a2fe41558c2282ab45dc063c199013201c403786b9018e05545d08fcf17964582612c3fb21652f0e0028038975b415c5f74b6f8e2e019a0aac0c7033244b40aa8145028e2e0c155862282ab031c0cc807100de1ae40aa8153178e2dbc5d68bc31f9e2f2c15590f49787054c0638199225a2f0a5d6d12d17ea2f2c5d64bc7978e08141038c1f179630aa5e3d12d17e22fd45e5915296df04ac033815501ca2f1c38888070e421c3440b873102a6144409580e905562dbc5da4bc78e22201c390870d102e1cc40a98199225a2fc48ab8bae97872fd41558c1e97670fd46244bada1b210045fe4621a2a62eb20aac0c701320664896812b0c462ecc5e181550c42306c10380670e1a1c4440b88070e621c840728bc7171a41445de4bc781ca066489680c70c4602645e181550c42306c1038bb302561ae42718bc71f9e2ee481a8b86978f031c0958bb7206a2e12310c621033202640aa9057018e01c40378bcb18212f0e0cc80c7225a188c0a782ab17052ece038806f0d722ecc8be8c3b233230925d9cbcb18760fe461c4bab8d72405a5c1c6b9183e30a47e78bc68c4741c486c40c781320664896812b1756440c0638ba9172e45c41038066818f031c5e18157028a45cc87b40c781ca031c5e1910317560664896812b01d2188c0338b8302a62eb65f8820718552e0e0cc912d013204ac03886b902aa306c1038b7b17f611dc27180cb17ee1c8c1df87ef060a0c443c38361070a2fca311cbc302561c343888817100e1cc43908b830a22054c3118b6f96de2eb25c1c711100e1c8438688170e62031c3108199013204ac0aa905717662e0c828c15d20a2450a5c1c0c722060664038806f0d722e342718b87077e45341888b82818f2f0c063814f175a45ce5e38199225a440c0958bc3175630ac5f8820700ce01c403786b9077e45341888c1c97870664896910302562eac8a98067178645c68818bab03320264038806f0d7245841df914d06222e7a8b7c45d09b12f0e1558199225a440c0958bab22a6019c38688170df22fe41c48bc322d3008401c5165871200e28b1c3c1084511d623a8f88a2c30664896809922bb1db48468ba8a2af02640cc912d172e04ac0a88b7b2326450a8a9c205232d453638888070f0a0c1400b8385231e0d8a88ac26f034d440e5d59101880a0fdc62450f78c4630a40a28bbca183415c60c50ad8dfa1e8a310c1990c4242b460091870dc93efe23b80cb1f7e0d92856c199225a18845f6809905562e625e5c6b922dd18860cc91870c4202640cc912d0dca0b2c5e58199215a06dc8a650ad81320aac88a505b8672161a612cfcf18852f2e3118bb5173a30a40a18b81013a138c09590f700ce1c4440387850d72308482d8fcf04de307c5e4c4772179188661282371796066403886b900de18f437286c302ae0c04612912d059602645e4862122c541de40390768c430664038806f0d7206dc31081a7229a42b400b85d722c91886095862100ce1c4c3f7876904de0b42310c6b90c42294284cc22f14a930960cc80710d7201bc5e5863d0dca1b0c0ab830114aa0b845e4c1b717912f2e36186c5175619725d8d099187a0ff46224bad985205445c04baba30e06623a9c70d00cd0b2e82c81ff17e1066604c812b00e201bc35c8bab0332053c0a182cb0c7a190c5e58bb1172a2eb45ef8be9218202048808bd905c21d4c0eb81d1184944063b382ca97632ec41658bab036a1d9c60550798b3e30125d8c0710d7201bc165863d0c3a06640a181b517621d9c040907907f2302283cc2cb0332050c30e80710d7201bc31e8bb1179604ac3769078a10f1d9c5cc4bb1a2f22ec283cc0710d7201bc165863d0c8619043b3859f180a3024298838908512f2e1658199029e2f2c10481fd0ece30025e5c2cb0332053c5ef81ff0ece2f62165c199029e0b2c5e2cbc5041608345ef4bc597d6082461542cb85962dde5f581b317a90b2e5d582cb16b72f145f44749a0f2310a165cb770256101c3a48b5b1796019c38888070f0a421c8c082ca979702645a44b5b8e9202645e58b49972a06d45cc474981321d245ad8b948e9306640a18b490e922eb25a4c40716ee04ac0338711100e1e145e590870e1a205c381806f0d72) (ReplayFast.packedGroup 6 0x2c5c5c18b3117a62d6c5eacbd7036a2fb25e9cbd3186e0fd461c4bd387fa0fdc61f4b8383fe08245ec4b3181322c5c09b80670e22201c3c28b311f7e104c294846b026e41f45ad8bd702aa2dea5adc6b90436167c3204b318132104c294846b0d7230ec185836706c216241c490510c812c5e209830d8d7245520aac09d009309cc85e40458092011458b82ab185205541864b17808a2d6a1d2c20f22b10c365f490c10dc905560aa80990426306416c4155836a302a071d061007e0e94063c0e3001501160248045061a0aac0638081010a308c58d86e4818f01140248155061a0aac168820722fa04e4033870d0e221c5440b88070f8e1e7c3c287f1018e1b946008b831846138632384db0c49031e024917d008a055418682ab018e0b4226dc6b90712136c30f8b1689b70e2435c8bd2818f04e410384db09c2039415682a7018e2c7661190571829031e10880670e1a205c39886b91f9e026459880670e1a205c3cf8711100e1e1410886b90712031c2c6858b0c8a2c5e21484250a260f041b083050779191633586c30d72187c3228a7d1f121a043428b1d161e2b4c82b84cd0d6d031e1c480670e1a205c3988711100e1e1438a87c70fe2031c5ea836505be2c742898161208a2c5a5e9d14306ca0c1428991630779031e0338711100e1e1438688170f3e1ae48a180c7060a190c1df847580da0942186c045061a0aac23a8083010a308c1098c0888eb01240aa8045061a0aac16886b900e60efc188830503f23f3c8be813900ce1c44403878508ea084c7df8c030b1e443a23ac04905a22e0c5ef8bd318390c3623a830d176f020404180851846302458dd04517750c36022804908ea0b4410386b902aa3f3c8be813900ce1c44403873f176e3efc609917d02720b4410380670e2a1f1c3f88711100e1e1438688170f3e136c2708f9f0b1e031c31481b50be60ab41538b1b06193e7e8878bde976f01248be8139008a11d4168820700ce1c44403873f0d7205547e78f9f0272081c03384db09c2039415682a7176e1b82608cc1f05b20ba46084f9f982630e25dbc70d102e1cc404c8f9f1663307c59890450a622eda370c09917be1b8416c4f9f8e2a1f1c3f88711100e1cfc3c28207013206142c78bd5033e2c74615c26f05b9304e103809917ce308c0c2858f05ba09bc0cf4b31983e0b6482282df02c22eda23ac2ab00890aa6188808f07e101160248099008a0aa48968bf1043a0b7416c86e504de0a3416f904516f640645d742a9808a0aa423a8219041e1ba65ef8623836a300223ac2a9009201141688155013211d43118bc50402082c16c8bd90dc30ba45ee46238d72075400b83bd078207440eb866b1f9e19cc2d9917d0272019c38688170e06418460983dd22b23e7a168cc1b18550aa602286b902aa3f3c024917d02722ff45eb8bf104160aa423a86e905a10aa60248bfd17ae082c31181550d7201cc1dd83bf07820c1415442d18e42026416e826f16622dec8768bee808b055435c804500e607e41dd83bf07820c14370912d05a11b860aa86b9008a01cc1df80170dc2083c0e980490cd61ae40aa8fcf0ce616cc1df831107762c647cfc6c70d861b141f8865d00a6039435c8f9e96332fac0da8c0c8dc3055435c804500e60efc18283bb078207e4168c62305531b845fc404582aa012423a8045225a188c896915309b6138427186b917f20aa40369160855344b45fc838922fa04e48a980670e2a1f1c3f887130fde1da438888070f0a1c3440b879f17fa2c6436186c50d720aa41528bd50b12162c2c6866910061fe43f682d10cba2fb43238b0d084a17dc2ee42d18d7206b40d4826f002e0b441de82df07820944321842497ab18a431385f3061911d60418079010a2fe4604915916b1011602482c3178a1ae40aa8fcf22fa04e4033870d102e1c0c5ea847503a2075400b83bd01ca0112830c01d008501161e081d700ce1c3440b87030cd619cc2d986c30d8a1ae40228c1322b2014c32e8f9f92ce258c30f895e9827431c5a64475809245f409c82c3178a019c38a87c70fe21c4440387850cd61ae40aa8fcf0ce616cc26d84e10c462c645eb858f160e189c15482a50be62fe4186c38922860d94186847497ab026435c8bfd03a207540eb8017077a2f541e08f9f0042010c5ae415589c605546098bf70556308410e8213206d304e896820f206d05562718c3f010a0124622917d027202640aa8bf7040e019c38888070e42304c1558c2105ba09bc8304c1381322f941558c2105b206d460982e9180d45ce1fa830b22870e241b14c1985d23062830c28d22864182601c4030dd2300a8b8c08300f22d42601c78506c60e145f081b5180545861dd83bf07820c1437051578f3e1092881cbe721ef06d46045037a022301a618c389070a30c280bcc070b4240460da8be49f7f2f8c5e8c1b51809031e1fc8085071210a4289836480970d8423580d88093039407490110092012c11090171851012e5c68099202e30a416e82d904de0b7c8958bbd206e3062024c0c70d7243dc20683bb077e0f04182804903f2088461186e11705012636286b921ee10341dd86c7077e0c441f88305078242cc7e780c709c6404407480e7013218f432080750b12012c04780490b7a3efc8ab910317a2308c8a68c08a2af2e0c5e68c05229b07648394fbfa1b2)))) (q (q (ReplayFast.packedGroup 6 0x14a429282ad076a300c16883fb225a11ac36386c304222ee416e904504de0a345d6855109022fd45c2820721bd2ee63b480c7055a0ed460182d107f62f1c58e43b5855a011404c80c70a4a14a423587690d8e1b0c1da82d107f62ed45c08b4d1f7e41f4240855117722fbc09a81b516f12fbe1fd80670e22201c39081b518252ee6070906316fa02745ff90bc976b2f1458e4b818a4a14a436386770cd61b0c109904505b20b742a882e9090a0a5a58ec2ad008a0264063852908d61da460f907d17022c6e04e81350e2f019c83580ca876b031c18682ad076a1ba635c822109bf19042cf858b20f10ed63b486e8855b031c3b482ad076a137c60186e51845163601c800506c1137e1da82ad22050ed615680450132031c292852b0a5211ac3b483f707120ed489684df05a21b945f88c01040e191c21487a70ed61c5c58d44df843e16321dac38907ee0ab40228099018e1494295852908d61da437082d1169a039c03384df07691b861c4858d04421ba2156c769055a1b8458e4bad81c204b48578bb5051a0b72370c2ad0422026402280c70a4a3074896852b0a5211ac3b483f70712163416886e118422fdc82282dd040e2ee4137828d025a437c5c346e18ed2031c02280990a5211ac292852b055a08441c4858d05a20fdc18583610f021e1440b88070f3e1c4421183c50dc22c6e07380668dc344b41038b4f0c8b023c7c4458d87ee1ae431e86410c86162432242ad818e1da4022830d05a2101415686e10b1a1e14403871100ce04b45b18b1b17692d8e8228c228b1b10141ad80990a5211ac2c6830506162d548548b7706c92d5635c83be8dc3082c5f3458d880a0264294846b203e0d9a156c0c7008a0264294846b0a4a14ac3b4830d05a20e242c683b5080a0ab2322c3651f3a10a21dac40506b61ae43868711102e201c3cf878508460d841b283c1060a0ed4854458d87121da4063830d05a2101402280990a5211ac18583610f0a201c38882ad81ce019c0fc820b0dc1031e3b48045081e104c0638c1f055a3014372858b836a2f8a156c09900e61da4022840f1822031e3b480450826031c61182ad18121b94272c1b517cd0ab604c80730ed2031c61182d905d23052063c769008a104c168840b0d861b1435c80c7055a197427286e5184230042eb8647161913960228413055a2d5226fc711100e1e1438688170f3e0e24185917306c2163c2358bd90a3e191c5b142ad975a011420580730ed2026407280e9055a308416e82d9208a09bc14682df177244ac5c342ad87e61da4022841305a2031c10380e700ce1c4440387850e1a205c3cf82a7055a2eb41c484e509be0c2c8b983610b161634235851f0a5619142144bad8ed2011420982d1018e081c20583f300e6026407380670e22201c3c2873f0dc206142c79173033e30ac61040c7808a104c3b480c7175a44b43728bf0975b011420980c716ab1da4168840b07e6039c5aa8b4d8402082c5ec40c78ed2031c8968bad17e1031e3b4804507e601cc04c80e701ca3e7c58c80c7074a2fc416c82e917dd031e3b4804508260b4420583f3169e031c5a64f9f8ed2011420982d108160fcc5fb8be5018f082c0634b19803a0c2c1e280410e0e1c1440388190f0a1e8458c47698ed2020c03c808518120aac61d4f89842201d261dcb59074a2fe25adc6b907f62d6c5d54c3387160e146194c25871e108a60ec6b9077e0c441dd86c5042201d4047817c8ed30aac3b44bcb843e2f2a60cd0cb02c5300e35c8b5a97e702740654be1a1422e225e7c1b520f1055609b8154979b103c2098c3c96ef0e2461f4b638a5610a2598c41318912c661c4836116c6108a3b4c137008a1da41d18b19166242cc8808c2517552cc61d190d907ee2fe258cc099081614a423586b9077e0c4418280171f9e0b0c598912d216607545e2820f00ce1c44403878516323efc1b08367070a163c5f04b318132102c292852b0d720efc188830507760f041d190d917e62f3c1c28781102e1e7c2118bf88ed32cc43b483fb080230fa3b4cb31041a04dc022809900ce1c343888713102e201c3f7879f0f0a1c843b48b77225a2fdc5e68bf520fa103c6018b7a979b44b41858bcf179a2fe45f68647071210a45b18360979f0264294846b06c20e245fc4bcd84220c2c896820d00da2fe41c4917306c21624235851f0a5606b4214826f23152dde598820d026e01145bb80c7179a011409b820d00ce1c444038721179e304e04c8be320fa103c5bc8c038a5202745e8c46b01952f3e10680670e22201c39082c301322f3c039852908d62f4483e81b522da033c5be4bcf81321b1c36186c50d7207440fb8bd1081e14a42928075090202342a84bcd841a04dc5aad037229e038e0338711100e1e142c7917321ed031e033804501321ae410783a503a207540eb817f018e2d2c0718c3696971b1c361840f0a52149403a848101221542071c70f10321b8c38688170e062f345aa802101c5031e033870f10321b8c38688170e062d2c01081b317ca2d3418580c696971c3c40c86e30e1a205c3818bcf16960c2c00e80c7818e00fa5bbc20d026e019c38888070f0a02645fb8bd716ee2fd483e840f18062dea5bbc58f22e62fe2598c04516622dda601c529013a09cc23590bc96ef2ff48968b7696631ae42098b3116b7087c8c24b318826) (ReplayFast.packedGroup 6 0x2c545cb818521ae002c0d9827504e210cc84f4b6b9696026415685290a4a0d6c186876d0cd619d41d58b6916c6127410784c30a7e2d645b5889907122ddc2eb8bf896d702645b4876d171e2ff45f58bbf04e645aa156c30d178a2d2c02280990d723efc15683a3077e0054182831101e62e7c5d490a5070a10141b18785100e1c445ac8066855b19ac186867306b616cc5e28b4b0eda026433b867517620ab45e68b6916c60a6c250820f16d62eec2eb90a918862edc5c34bbb813203cc04a8b69008a3efc5c7819917d609cc85e84db810201e45ae42ad861a0d6c5d880451f7e2f145a5876d013219dc335808517762da40798b63053602541078b6b09b6019c38888070f0a1c84156905308ee41925ddc08506b62ec40228ba9172a2e8c2c78f9c96c71b1c5b14bb9808a45725a5c30d008a1db435c8b4b16623efc5dd912d22a62f245dc8bf90bae30aa5e4cbcd16d202640798013012a2cc41f9911f04de2d646238bc9171140665bd912b175d2f360228ba4977701145a58b311f7e01cc18680990d722f145dd8ba516d203cc009809503aa42c45ac8bc2966301cc022876d01321ae4598840b174a30fc07985d7002607545fc4bbb8cd60c34339835b0b662d2c022867518922e945f38c470b1e2da45c484a1176f11dc5734b6b8cd619cc1ad85b320322eea5a5c3f300e60c3402280990d7202145b58b4b1f7e2f348969153176e2da40798013012a06a48308fcf170a019c88f871104de41da830c5a708292f360228b6b16963efc1868bc520c52d2e039876d01322f345a5840b20c2175c61b5063810a0fcc03980990d722edc5b480f3002602540ea8bc31f9e2f8c5c2827320d12f0e1f9876d1786019c38888070e42414c2eb8be517d22e1a829cb8f17d22faa5e1c3f317ae2dec139806720d6434a5dbc08507e601cc022876d0d722e845d48fcf211a2e8c1d281d117262d1c0eb806700420f1484d804296d701cc186876d01321ae45b58b6901e6004c05081d522a601240d48589176e102c8288389010a0fcc7ce8b6d003e40725dbc30d16d6012404c80f3002601cc0d485890d7207548a98389010a0fcc0228fbf00ce1c343888817100e1be43c28bc306c5012603986b9013203cc00981d5012a2da43b686770cd60a6c024840b176e414609d8b8f170e304e2eb8b7a976f454c04283f30eda2edc80c80670e22201c3908c130b1e2e3c5f4c27301912ede1ad866b0ce616cc04283f31f3a2f945db8b8680932da433b866b05360d6c03986b9013203cc00981d5012a00541f980451f7e10541de83c10092136a5aecbbf02262d7226dc35b0cd619cc2d98c4d17d22e342c78bb68093454c1c480850eda019c3868711102e201c3cf87850846136c2898b8f00922faa80ccbfd0b1e2f5a5ddcbd716f62ede1398a0e96d702141f980450eda2ea410683ab225a42342058fbf174e019c3868711102e201c3cf878509b50eae0229124861b2d6410a804501321b1c1868b9d184603bc07980a1075601148848b9d16a61db41f9840d082610446108c2920fa307a5b1c0ef01e602841d5d08500e90c365ac83ab06192d660228099010201e40428bbb16b2044c5d243ab808a104c7df8411081a0fcc5b18205042a02640338711100e1c841d5905120322e945db8b6901e62dac5c45051808a02645d08b6901e62e140098095019209bc88f5019808a026480c8ba318862da40798b8716d702545d643ab96c6081402284131f7e0fcc033870f10321b8c208840d042a0eac61d9063187d0eae022876d01322e845f18c3701e606141d580950142002c00f8b6a987701142098fbf081a0fcc04c90191746310c5f28b6901e62e1c04a827317912d8e10a804501321b1c61d9053225a2fe45cb8b6301de03cc05090511f1242160478091025141460228b9716d22dec04c80f301422d9400f876d081a104c208905117f6418483ec3ab071211dc83dc03906c241e682486f8a03f011404c86b9173a407c5f85053861a30ec10a8045081a104c208905320c241447df820920c530ee03c80851875418e1f98215008a019c38888070f0a40645d28bb7018e2da48458b88a0c3011404c86b91742407c5fa5053808a026435c8b95203e2f5a828c04501321ae45d18bf7203f421407950198eda0e9c7cf4fbf827604fc5c68b69174d3e7e1c486b91f3a019c2c4870d0c72205c32191569f3b425c8b94c45836a42fa605cc0707fe302a3a4c6b90e9130ae86e8c38983b3f3c2d94c1588d614a2609d0c517d5304635c907a97ff30142088bcb0dd12fbe605847716f92d365a69052978f430c1018bd896c70fcc1fb83fb07ea2d8c5d585251796307461b4bb99892104461c4bb78826311a5dad12902c52eb623b80ca970304dc09c8c28818f1ae4063479390321e4a156c38905592d8e35c83f907ea1d223b4c6b903a2091e1238074876b02440ba42ad86b60d841b2830506162d548548c44818f16248b340458ed22edc35c80c7170201145d6821d230a1b92022c3b5055a011404c80c70a4a14a43b48b630d8e1b0c58e8c3897030ed48818bb5008a02640638b80976b2ee430e82ad0ed21ae460f8bb51f9e43d25dcc2ad018e1da4168830d0dd22eb63b483b518452c762408550876b031c3b483b518060b441fd8bad0dca30041008b1c975b1da406380450132)) (q (ReplayFast.packedGroup 6 0x20c20280670e1a1c4438a8817100e1f1c3cf87850fe209c45aa830506222e7c1c2836108d611dc2948ba68097011404c8b6917322ea4041840500ce1c343888715102e201c3e3879f0f0a1fc41388b55002a0c141888b9f070a012a138c045175210145cc808308162e942708ba6833310346014049816a1ae40718fcf074601242c58c10809302d407181990d723f3c04c86770cd619d413a8b6901e60a6c00a83bf0092102c5c48be7188e1284139847713fd06660228099081a2d5400a80f31691038e3b68271033244b45dc8b6920a209c40cc912d1772026407980a1012a005400980b50e322da48a980e3085230dc5c38b6d003e111c03383f316b630fa223c70d0e22205c40386f90e4200e406580c906fe11ac13784da885309c40cc912d1772026407980a1012a005400980b50e322da48a980e308520aa403344298eda44b4223870d0e22205c40386f90e4210a42eb8bf516ca434c00f826f0072032c1bf846b09b7069c039837488531c4440387210e1a205c37c8b71187a007c01c80cb06fe11ac2d38378833309c405a80990d8e1b0c362827516d2066409d813116fa2e3c5c38b75022619745c483ed168a191c1e288a6833302d40718199202230420ccc271178a02d413a8199055310045d94199813203cc04a871916d2019c38888070e4206640da90ea83332df45f48bd881c709c405a876d01c644b45dc8b690e320c348288bb9013203cc050915306b62ec40cc82a916da007c033870d102e1be45bb803885530264079809516d2454c3b6844700ce1c44403872105522f4429442a9a2a6019c38688170e621be43b6809901e6028407780f516620aa458c85d716ba0b840ae419997720264079809516d20d6c5d8876d0852019c38888070e42111c26d85d70332032a26dcbad17f5111e6098b8e88532e1c62184770e2d0c366038bed0bae3032071c35b04e202d4022827516d2038c7df874100922cc2071c0b504e22f1413a809901e60254009866b16d21c641ad8bb10cea0c3421485290a4a1274261889907122ddc62480e317cd10a61388bc5016a09d45b48719013203cc0098095061a0d6c5d880670e22201c39084db04e202d45e2827516d2026407980950e320d6c5d881b522da2df45f790bc861b1ae403981d5178509c61388c03061a09c405a8045013209d45b480ef01e603d405084290436111c09d813f02623efc3a08b7d16be2dec5ba85290902007c0898b8b168a2f840ed8393228d111e05a827104ea2da404c871901e602545c184470a5211ac3a18b7917ca032c39187ef0e26137c033474384e20264223852908d602d413a8b690e3203cc04a8b83036a301c8b68b7d217a0fd460444df816a0fd48814447816a09c4186827516d202640798015088e2f8c2cf84de888f02d4138830d04ea2da404c871901e6025400a8b83036a111a26fc66b0cea0ddc1be839d0935111e05a8c0522da2df460590bd179e11ac1be44298d72137a186c271180609c41ad830d16d21d0405a87190852086c22390368e83011404c866b0cea04ec0988fbf16ea14a4292871d8a7e127238cc0990102020c8409170888f0c2c1fe8b83013203cc04a8b6900ce1c3c3888819100e1b8c3908bd5088e136e5bc90bb0195111e04c80f3014202540c2800b003e06d45b34429813203cc0508015001a1ae4320863d00ea16242de85b500ee10a4294852521fe0d5c618889888532e0c0228fbf206e0ff47ce9102861b09c460180b504eb01145a44271816a011404c86b900e60fcc209841116b23efc1388b6901e6004c04a81d5055a09d46028b8500ce1c444038721036a032488a8be284eb02d4039809904e203cc0098275059716840d442ada0b20b2c5f642a996b22d945fc801f22c909d605a9103016a2e0c5ac8073187509c602284131f7e2d6420883f300da01cc04c86b917322e8c5d28ba7174207fc7cf8f9d0712019c1e083c3078a16243868b9f168e18e440b803100b2190c3cf81d708524634872852b17220b7c0bd40b5808a1db404c86b9061a02d45ce910905a203cc5a9801504e2081c2eb8c211f9e0efc60f83f308162d646118c29071204f480e4271816a407c1078bf0816b0c3404c86c70d8a1ae45a580b5225a08445b18bb907760efc1548f88816b2d2c02280990d7209c405a8fcf077e2e8400a80f2816b09c41868bc516961db404c86770cd60eac5b480ef01e62d8c14d80f5002a0254050820f04ea14a423584db055a175c5f28c37170e2db40c2848104e6007c62080cd0e3a1c8c40b87ef0e321d0405a819f088e16242198c2e855b2da45fb8b7b02760ab226dc0990a522e3c5b88bfd17d630f409d8273003e0614240905318961c7439188170fde1c643a080b5033e111c2c48c3508670e6c1bb4275841e0264079809516d201143b68fbf04ea0ab486c8be5170e061413980c903821c8c4bc87ef047e1d0450a861f033d0ab604c80f3012a2da43b684010bae2f5c5bd827301921c8c3f7871300ce020403c8baf02262d3a13ac0451f7e0264079809516d23134829917d0e461fbc38984db00cd09c61868bc51696011404c86b9055a14a42358b6b07460eec1df83c1002e0054182831101e62e7c5d48b95214a008c1c2840506ce1e043c18789102e20643e3877b0dc61d0c197832d225e01143b685f50aae) (q (ReplayFast.packedGroup 6 0x3bc08880f502262da400f8b2f1646434458f8b2103fe04ec01282ad007e1c1440c870f03862cea156c01f03ae076c8788b2c80cf007c599801f1672031c1d2912d055a1b0c180805f16d2007c597808716462c9c09d82e10c422c8404b8623029a2cfc1ff80670e1a1c4440b88070e621c8481981628c47007c5b48b2301de03d40ae87350e6e201c3f787210e26032c033846b07e60ffc2948b3e8c43007c5968b2f0d8a43bc58f81f303b626221d2c429018f1db4063912d003e2ce4596858b0bae2d02063c05f018e2da433b866b0536007c599814102261db45b4801f0d8e1b145958b39164609cc1d383ed13e1031e071805f0eda2da400f8b2b16722c9c5918209026209cc0638b410802175c59690f1074a075c5948b1f00f6009c1d38198818f007c35c82151676012c1fa80670e22201c39f80c7033e05fc0c281d51659031e10a80c680bf089c07182ab00bd162e10886b90b42459a02fc05f09cb44b402444e18436190226fc40f0b65136e00f8b2680bf017c214c3ab084f007c8678b2a8757007c597430d8e26019a0e1c3f52171017e35c805f00de04ac0e18b9d17462e54104830d22ba2ea41d281d108022e4c5a381d7004e0eac0cc807f17490eae1e28ba4861b089484341c38386038a146c0f91261070e00f8b3900be01bc35c828d03a2075c1d2830d0256070a186c76700bd0a3600f82ab165909c600f8b4080bf017c113c01f1649017e02f80e3803e2cca02fc0e300be1ae410781d103ae0e9409b801f1672070e00f8b410802070a071c05f044e104400f80e31665089e35c820f0ed218f2071c0e30d72017c10781d103ae0e945e9801f1672070e00f8b2b16762ca458f8209004e0f140dfc07f0333454402140e381c62e7458b8fbe81c72c5c5c040b5963a14a202fc01f00be2c9204cc01f1671017e024801f05562cca025c01f164e022459d4049803e2cb2022c21522b5007e04c8049003e012c10e82d905ba0b7c137828d00be02d482290af008a102c5b140b580be012c071804880bf01240258099043a0b7414090a30092012c04c821d05ba0a34896801f20ce109c5dc404b8092026435c804b07562da40798015077e01cc20582d905ba42ac16f826f0089012e02480990d720eac079801321060eac04c8b69009601243b6805f18360c3405a8113209641cc0cc85d703b62d5a0ccc04b17a902d600f876d21c2175c871405f809243a404c80ef16d2012c00f805f05861b1c11082d905ba42ac16f826f025241fc02284130a4a14a4374852b08d61b842724045813203cc04a80ef01ea2da400f8045225604f45de404596ea04cc5c6401f8092007c5ac8045016a038e0cc86e4816b012400f8b59008a026410e82dd051a09bc16c82df225a411405a80ef01e6038c5b180f5012a103480c8207183502d604c804916b210a4022c01f01321ae402583ab01e600541df807307e610345a680b4803f2d6402482710132087416e828d05020b6489686c309b6011407790e901ea070c37283030226412c00f822720e5007e024876d16ce2fb45a88bff1812007c0df8389228d070e022809901e6025407780f500920b7413782d905be1db482281c320310116022876d03862e5a26dc04904e2026410e82dd05020b6436184db01de03cc04a80e3060605ac03a83f300ce012404c821d05ba09bc38888070e4203240248099043a0b74140804516fd038e04c80f3012a004c07780f50092087416e828d208a2d8c03683f3207e019c0718b7489b7012413880990853087416e8281008a2e6a138c0490cee19ac138842916d21c64223d13d21e60ba414b442981060204024804522462e42138c049013219dc33586b904e207e416c82dd05be09bc2148b6901de03cc855829701ea004c04a82e903aa2f1c80c4429809202640fc82d9008a2e540fe90fd173109c602480990d720eac0798013210609c402580490eda10a460d8c45061910a613883f30092012c35c82210c821ba41fe901684e31db40258049075602d410c8221061a306c5ea85d7202102d604c80f3012a03bc07a8b6900920b6416e90ab05be09bc033870d0e22205c40387310e4205740648b748097012402280990cee19ac10982d905ba0ba488282968093011404c86b9016a01245ce8c0122122da407987190026005404a804b18423f3c1df83bd183e01cc1f9840d08160f040ea862105a230a409e84da809701140249109173a02640798095002602d438c876d00962f7c8968bf1055a175c168821f04e209d409e8c29084f104c601427581c6019a138c3f307fa2f2c60f40e38e22201c39091150191012e05a8623009302d402280990d72038c7e78049225a0ab40cc804b00be01947df840b0a522d541dd874108d60c1418883c116d212145cc8ba1175230cc1b08ba50f023e6c223404b8d723f3c1d18045013219ac36186c50cea012c5d58c111742020c5b480f3002a0efc1de83f308160f040338c390cba1d24250870d0c8e205c575879f0a26109a025c6b91f9e02643358675009609c407780f30e32005404a80a1077e0ef41f9840b0782128413a842909b7019c3868711102e201c3cf8721088e2e245d68c46888f0e24323842488532dc4624801f223109d607a876d17de2d9c5f68c09003e0e240e09147135e014c5a84271808a02645cc8b731752) (ReplayFast.packedGroup 6 0x2ec43b34f9d97be11227cdc6811741360e6c181031a7d3dd607b80f91a3d3d3e07e8d4e9e07085c0c381a89d8b00c402c4deb881e3ee26e2c6c31b7b06340c7867e9b4b3da425685130f7a1f2c29b4433861e10ca6bdc0911af3051403a4d63812231360a3807498973c0c1c78f16989310441bd4c47841e073c12786070bcd3116762820f1dbd310e7c086a49883141c25e84371fed30fe15e82331f2530f63258c3b8de2204261cc5ef0c160eda5b1cb631af610046bb4c37803a0f140204c3587260e3c6e24b6387ea2d8a619c213049530c63e88788985f086403a4c2d9f9e127c615c60b0bd130a610e81a6984b025c04e8d10984702b40794c218ad2307e34d867e983708140c286e784e61b9c0cf4c1380da01ac31e4c118b0e185430b805c81bf052405380de981b1204605c40f06f52f9e2048be6981304bc83780ce980f12f4261835284a707b40478058849b094c035824c980b0bfc08d86ce9807143402981289803084c16e4bff8d7e12947fe4bfd8aaa15f25fdc42f094a112a5fcc6d50d9d2fde28186ce97eb140c5cc4bf18a0611825f7c0a101d52fb619e846897d719ac3674be98c0e1b3a5f3c31706ed0d6636886ce86a30d44008835897cb1da4378864e97c700c41ee831106a52f8633d858697bf1ec43c44bd98da61b3a5ebc4ef0a6d2f563d587d70af619942244bd38d3a12825e8c69d05292f3e1a18bcd886e11925e5c6db0a8d2f2636b8550978f10dc2314bc38692161a5dfc6d70d9d2ef62b085e697771b6c0b782fe97731cb43c44bb78f9614d25d9c7b110261a8a3dfc7bf17631eb42254baf84320b625d5c6d90d9d2ea605f8466974f15942b18018848f08fc1234b9789e22e5a3b8c77105c905b60b6816700e92e96060826a974708cc0f24ba1a2361a8a5cfc80d0fd52e7615f815b02192e6e2ab85dc97331b6c3674b97886213aa5cac4010ea52e4e04680748e930c3c61647338fca1d2201fc15d0e6600fa5c8c03100ad2e3e1dd83bf062205f25c6cb8f026a2e325c7cb8f1b4604f46f54b8f827604dc09f8da4971b04e409b8dbc9717429c3c14083810a01e40418d628a43103c0a0848d1eea05b42904b898ace179a5c3c07d078e00a40cc454f8a0e04a21f7c61907dd15262a786cb0a912e1605680ea9707052406b4b818142050408880ea96ff01fc01483cd00852cbe3048b2e96fb02445b8908e96f7054c29345238ade148a2d6c5ad07f2100c7a745ad9eba0fdc7a845a9802a028c052837d0b5216b433f4b7185e6024482f8119005e07b402b8b3f0a122dc25bcc50b0d9d2dde18d83190cfd2dd628283e696e7203c1a94b7185f21b3a5b6c2f50d9d2dae12d826696cf093c36c82fe96cb103c1be4b6387f635e25afc14f00e92d7600e838f079a00e45add14500812d6632d86ce96af054406b4b538c1617b25a8cff505c52d3e82e90409697085432a824e969301bc0b94b478c221b3a5a2c5090d9d2d0612582510c2607d2598c15316612cfe06280a304cd2cf625f8437200d2cee299842296730c1c1b04b378c1a07d2399d0a70e652cd640783569667104c58e4b3184423eb2597c5610bd92cb630385ec8e1707743854b2b879a0102594c50908c52c9e299815e964b167c1be4b2380d601a416c4b21802e0d5258fc75322ad2c76110863e9633442c312c7b90c492c5e187837c962b01541708056962711ac2c4837c905301a416e4827861e0dda40cc81901ad209618383629047053c81748218bf61e1240fc22105b12076187839b06ad206e30586ce903302a41344817861e0d5a385c027030600fc38581c4901f0c54189867e900f04e43a9480585320362401c6b50ba10a6634e829285230a44338829890030ff47ce47fd862e3eea3fcc08518491fce1fc918c82ab08240aa47f187fe422a3f7c50d1fa11fb609780ca8fb30fdc8a1444d8d0a1132228c68508a1113e342844e88971a1422546a58d021a92354c6810d51112634284488aff1a0c2bf457b8d0615ea2bec6830af91f4e40788008f6f203c3ec4785903e1e123cbc81f0f2d1d3e40f874e8e53207c3944791900e1eda38dc8070e351d4e40b87528dbf205c36f4779902e1e423bbc7790eed1d963bc87648ea31de43a8472f8ef21cba3e8c7d30fa11f0e3e987c28f631f4c3d8479d8fa61e72396c7d30e591f9e3fc87ec8fcb1fe43f2479b8ff21e6a3c7c7f90f1d1f6e3fc87da8dc720a437147e190521f9a3e3c8290fc11dae3b587f28f4f1dac3d347b98f8e1fc23cfc7ef0f711cde3f7873680172064005477d90321df2360c8270d811e2641286c08f0b2074360478190361b023b4c8230d811d9e41086c08cd320143344749900619a2371c7fd0cd1002e371800a8dbf1b7c0054743813a413a3a0c50b1ff51cfe34a90048bd31ae42f445ed8d7217b22f5c6b90bd517be35c85ee8bcf1ae42f347238746031a390c01f21911c6618b8fb28e2b007c59f4713803e2cf2388c01f16751c3e00f8b368e1b007c59a4705803e2caa374c01f16511b9600f8b228dc3007c58f4623803e2c4a310c143205d148e2b68018888f1b6c7bd43a58286035a170c61903e10ab630c83e68387150c2a286ce8227051c29f8174818f017c33b866b018e2da422340c7a292017c10982e905b2054c033c01f0a45017e063805f003e019c59c8b330282))))) (q (q (q (ReplayFast.packedGroup 6 0x1922704cecf1c1214c47694a63895a12dc53151eb9f5619fa8f4c43f0cfd3d665848a8115da0d7c2898f58a3cf10fc0698bd2a3cb2f544054c4b989633723e4c7bb0f91478e36b854ca3c32ecc22851df896611428eec24303ed476e037817aa3b33f5c35451d78c3e2b3a8eac5b30b7e0dd28e9c4cf0a8d47465d98448a39f0cfc2c351cd82b6472e3b886a6a3930d342c351c7848a461a8e2c34d07e1470e1078250a383202c3514a6f896212cc2528a6ea37f12c4252888aa37b12b445651bb828205e2851c507214541ae280906aa30b02048c2458d810a16323b0c2b90ec146e6040815e983704ec60d45a9882216a2400c0851001042e15d810aa25b009c89650878bea421a595c07f165535ee1098d7a96bb01fc5ae47f381121fca8a3c01d228d3fee2818ffaa33f06248cf5183829a460a8dbc14d01d94546012915098a7143462950f18db243c2830c14301b12fee2f99060970713dc5fd40a7814e2e0a7d8c01f1f6146d607880150d7203bc03883bf0296017a5dec609177946ce0a680aea2f3166c8bc44c58da613127c2c2171f0946c636686c92355391e2098ccd843601d2652cccd194a06d47234ccd836206cc66651af881e12043a451ad883a14d28d5c4c90a8d46a60b79080a34f419431051a5897e11828d1c1950c062ff28d0c2110359467e13e81aa973f2e7c3514c39987217a28cec64f18761aa28cdc6f9007145f6179917ca333104c8cbc1530a4942a60c290a892270adc15d89129e9f0aec4a44afd9e9e2bf42fe85fb15412bf67a78afd0c022aba7a7c5f30bee17d45514ad1934e17fc5684dd9906a20c425a88429a87350c7a78dd8a32b140c23151938d3a1a6c1bc4a7994f2187c53e500d891a40328c8c14d17dd463e03f83fb0331042e27a810aa31b19fc407918b8ad600628c4c4f709663e6a8c3c6d90cb93f662cf90c69c8b061c7ec40af815e03ca719ce33036a39128c2c135169e1d0a847c143011a423a8c1c40b0a494606305856d0766179a8bfc24b0c2609428bec09102e605ec125825122f7141c36b910ea167096c859427f813e09fc06b4639829e0b6a31bc63700e618e28bcc66d0ce619e48018211035145de0188054a2eb18042bd509f8d12155484f86a4a2e70a8c8b8c25b04d545b628484669a130e04684516b836232828b3c4f1086211228b0c80b09e210c48b0516583623222618cc310a7100fe03d803ea2c70ba416d51618f5611228aec4410cfd350e08180f71a85456e0d882e6a2b318547c751578cde19f414d4eb99e423c542eb8eb8975b04f45d6515584660af417351538a160d4a722c1b31c894546081807b0081453e34e829aa29b19e423351458bf22e82648cc8f19260e0464851438cb23e8263bc38118ed44f66598cb1070232da896c1df008544ae0e08f6ca2531bcc35451258cfa19c425051238d161a8a88ec15b0a71446e0d98e72a2330e2478b511587263c22887c6130d9d442e8a68048a213184c2e94d019a020f1c6324e8389e23a0a882c1b11995440e70b83891c25389671283891c4d44062ab85f50af943fe33c866d093943f62e985d10abe161a5cacb950df143de2aa857a98f739cc0d98ea698d714245e34c69870a3c02629c61900a60fc23ffc50b0ffd31466288c6b189e03e46344c5198a2314c07e8c7a98a3040c07b8c50a1eb43ac66b50338c0640ca878c245060543ae1c4838f1df943965c58040a1c7185c36750e1885e1122743c23705cd38ce71981b71d0d437e0d881b319a143763be832c9e1b3c342c78f20a1b303041364e41836a06cc72050d78c2e434e5f082669d9706d4765458d8dfe1e1c1c4858ca1a319e433e8190a19302b40518122a18f10441bb50c580e201b40bd50c380da01ac32050c187ba42fe18883b6a177400c0d350b9826a027406850b3887a42c618f867ea1570c440198018a153080c0cf50a58ee21aa2851c1250a9e028407947e782da42023e0c7e70f814286423803d1059427e40587d70af5426e21b908d8d3a19fa83ec60120f9422e2669006a10f0ca4842c5570af54206283854ca0ff2f9c250507d864e15ea835c2c120d541de3668125024600bc02c506f8f3a1f72835c605007a419e3b4879b07b1419634e8496a0c7097c05d826aa0c3187c2ac85d8a0b30cd41a38018a0a7180c15e8195045e079a828c03100b9413e112864aa08339fc74885d71d3140fe28286db1035393e0ca8e4ea06f0f147805033832a15fa7bac5f71ee934de20d8648898f131c7cf4d33a06634dc1e18d32a0670f141e38dc2a03f093c181501d8cfa09a2262c4c51f3d406640586a48cd319a480bc7b1089140463d88668a00b183c3674ffd8a1a0fb26c0cd8d1b0203e468e4ffb899211820f9c6cd03e53fde34686a49feb140c25e8bc69ac3189c3dc910a9a7f362407c8d149a5f34bc69d82731a7d354e6a981dd03b235827e8c6d917d1354e6a981db1c853efe3468fbb8d0244727d9c5570af93af616e83009d0710c42254db183820e9c75e8db104e63a0a7bac55703820e9c2ee4d9f8d9a0492637c27318de06cc6cf45978b2e19fa3b0c5f903820acc2ed87e70ec11fde3fb87689b1f1da43ed857a9b0719ec1354d4b9b063dd46c780fd1a951d5e3ae87569b07360c6e946f58dea20527d6c6f308953e7e34a86b69a83040c07b8d409763) (ReplayFast.packedGroup 6 0x129c43b525789e2495a99ac4b511750ebe1d78fa8a6670fb41d7cb8f075e3eba998c84f096a212a997c8b5096a224a996c8bb265712d444c48ada6564cb425a88aca65b222c995c4a9095e29aa994c84f09522142993c43109e24af26e1cdc311714c9645d8899094e23226e1c897094e231a6dfcdc318e60e246df5323893a2d5c24b53218a0e0cf4803846908724c8436483f107ce04647d78548a643141c2a8854702323ebc1f445dd837a0e8c2ee4e5380d601a416d4e399c72395c2eb8e52a63f0c3c1bc531da53e1a8a903c683240d130e2618550a637130c5e453198a0e154295ed2bd0f014b8e97181e6a62f0a8c133531585420bfa989c06d0a514c4628584628f831f047bc530f895a22fa986c4b311614836965920ca6171b647f18302953313cc54c527f89e649fa984c6990cfe462e2b4918aa60f184419e83e6a60b49b400c5303866e119a39dc7a70e7549162ab85f524893ece2fa8fb2a60312fc5e352ff8cc2113a97ec61107e14bee21e856924b51bbe11986eea5f31eec95747eb8fd6176a7c0c1951f021aa27d9c6a31f033e047d952f7895222f23d9c7b310114bd61518268a5e70cac1948a5aa5e30a7c13352ef89e22b2a976c4c1178d4bae28692e4a5d30ca454752e7a2822baa972c61106b1176e2ab85da9f6b3ed484252e38ea21f7a970c5590d1e187c2c9c19d0b254b7e0608128a5bb103485883bea5b71f042ec52d9802e1102919c44f23f242124dcd23313714b5e5bb837ca5ab0cac8b391f90afd4b4e24d849d081e1492968c41b07a54ae695c8888a5774aec44652cf846e4672966c43d06d20c825dbc4ef176e139a965c40b0775078e0de81e2a59308c432552c7887a19fa962c6a714114b0e20e823123394b061d183e6a57f0a7c7ff52bd8f7613a295dc4a711794ae625588aca56f02f41354ff1864a10642588ff122cd1fee3e887faa55b4ab40188126a56b08cc32552b388160ee27eac3251fa949de0709276a3e71a2c8f952a789e24a9a958c431074e12c4192841908920f4c3cd87aea55f10c47bb52ad8246049c0468058a55710c47bc52a9801e005c1a952a789de13cc5424c1f8abe307a952ca5909f22992951c4b3096a2232568cad10be617e44d451d18cce198c8e851df9f9e125a8e2c50d0c2a013c8e25129959612dc5354add8462078255dd129089929a65348a2c94df17e49244a6d845e0b8a534c4b71431298e5368a6f14c629a2539c4f723bd29b655d8a6d14e52aee55d8ac9095e2992536c4a9096a29b2539ca73094e2b72950ce9519ba06d47684a69957e12ac534529f8d1a1a24507529d8ab2187c2ed529b89ae118294cc0c10a164a5e23392958cfa09aa949c14502454a46107808f049d4a3e25684b711154a3644684af1179387e70f8f370a66388a70fc52f0a5a387a945ce211e6a14c479d52898aca0642943c17b02494a16039806d049d48367e783bb241a1282941c123024e02340bd5281874e49ea0e7c20f039d27e6345868d13f149fe3c087bb1ef149f693e85f70bf2268293ec9c90c0a2aca939d2730bf217cc4e6527b8a262edc7b449c5938a17dc2fc85f31339271e4e385f70bf2267a4e3c9c70c0a2ac293cc4370982118293bc157024549ce58685ff139127169398aaf0c0a271293ac311077949ce2fe85ff133549c606b84a092af255c3018902a4df144c4ff526d8d3615ac33f526b805e023c02a52658cf219bc9325269883214d2933c4f3152924562778914a4cb06942d9526388c20c8c92952619f021a8a92fc31124bb00cc1aa525b8d3219fa54dc5f50bf223fa4a5c94b126a13e44a8494b8a0213ec54d492f929613e427d892e92972a54280894aa4b3496454e850112a5496627c84fb126d495e2798a8ea4ab492c0e751c78c26471a49dc4ef09ea24ea377c6ef0d49494e2fa8c43210949463018784a49f0ca48439017a02e1f7290dd21b0d45493655083baa49715942c3524988623e72923c32b17a949160ca8f82a48714142a347b18f621f72920c35f095e490435147c78f8e2022920c8110fca164291fc5550d123e0a91ec69b052d48ee3bb91369f3b1a147ce52398d320db424b52378d121a92858c31d216148ce2fa9236954301cc0369232937326e43018601133526e64dc8605154148de2fc85f7132d48d6216844aa467092c9125231881a16ca917c5870b860d4a496c92d245e24a427c893aa45f13ec2808a84925b13f427b84ff125948b611281f0a457004402b52298bee17d455247b18f621142913c2c305c54896206865ca44700ec0fb52218c02427a5efcbdf08a1487e18b8409077140662189018a43b3ed42be51a7a34e126290dc80b0f7a3da290cc6930b652fee035806d17f5485e0ad88caa42b1a642d95213896e223a908c07105b5483e0ad883e9faf3f5c3514ba98a120d2c5d447eb8fd61edc8424feb9fd60aca906c07101ad482e009801503aa01cc1df520980de01c45fd4bb78f7a2eda903c5fb23d9481600980f2a4070cfc6295201887a00628a5d14b0d452e6e2fa8b9aa3ff197c35151fd863e0efa80cc5590d121d2c80c51fb889e47e63d887dca3ef00940cc51f581ca2e5a5fdc1d5002e0efa5cfc689173e2fea7f4cf691fd22e0a8f9c4a9174147c63e88538a3df103431e51ed8f0a202c3544ed382b6043a767c7e90fea)) (q (ReplayFast.packedGroup 6 0x138450e8a3714ae293c5238a510d0a13dc34482b9228928760189355254613845f18a6f165e3b443898de90b060c8c50e8339239609ac05880b700320a8c0c88289200610b44788af5957622ea50ed2a31bd2075c018832300763b141a9806900da0c3c50e8af9157247449ab4a1d857a4a8c1519173016214949778af514393b46018935509b139e60e08a509c830af415882c503822842537c03126aa4a8c5f1858309c2075c191860f1e06331400b825d06a6099c135850d22de02c49b582a3177a0744037807306ee149473c92ef0d560af457a8ad714de2c3a57ad2ef1da210b4330906515e9331630781d326d22ef264fccc5193e3904718528da51e4a32768c6810d523b4440552ef89de4bba768c7ab08921e142fc8ad29d6f0a5c72ac0ab0cfd37a67688e5503b23ada270c4e1006237a4047805907ba092c10880c70c1e196c7c753718d3a47a280cc9cf139226ac4e1897904ae1a0480c53698bda18b40e6515384d63d5e05b80189bd300c46f4935517c537a69b491530b061384018860f26aa37a4286833926d6197436186d71eae4dbe98b91cb84ba097c00c4f5780620c8c12d8b6b22e61ac405880b7003206441449003085a472a6f4c0311d8a0d4c035806900da430c18782d90cba1b5c2928f571bd14d5619d93549bd33f4c07982a309b21ac46f44f579d8a01ac03482d900be45cc06093530d3a26be4d78f56a6db26dc4e7898924fa0adc8e88681253e2e829b3c26126cd4dae329900b0d9d122e038837688ff122c23f867e9bd337a475b82ab1ded4da68a9858309c200c430781d100d6086c02c8bc30cba1b5c0e88073086601bc0e9818d1c8a0c8c133826b016245bc29282a30d6239e48e5842d20ca26ba8e5c9cf157626aa8a9c58309c2183c35c8bbd0bda194c3168f8f22a51ac699886b0a2a7073400b803122a526be4db8513135d3d5e4db8991135e26844e184191ead33168e58cc4a6874d0c2f4536784c600629b2c21f0351402e805805ea6af2c3c540935715ad138601884e117c60c449aa536389f24ae29a7d34f25051386270935f86764d7a9b0cef50a66383a9afc03126ab030475452b9883214e2270d3550062014c270860f06a6005c95c936103e24d7c0ea8bbf0432017a9b0c23f0cb606a406386cea6bf00c40298353002e07c432e8f0303aa1b0c037807309b200c4029835306260c3c7e9832326be298c2938e7925420a8c953917326a602c43438a631eb22bd634086a315ea202c3d584510a262b029afc4d90a4a4194774c0d7093128769518a1c9d53418c135825d003139e673c8ee903623aa29adc2b71f354d5e2fb8685056e106483351d189ee13e45474af595ea2b2c5798af923a24062958c5f725614d56018805309c2183c2b08bbd0bd22f8c18881cb2697418c00c51cb836e06c46574545858a0adc8e544e18c1e1514270865503e1454e8a986ce89c3183c10d84e103aa01c42068017175e017c1a9865316f14cfe34e843f04c619fa2a2c5450b824cfa5dfc507177d4cfe2a2860d0d72194c32a86cf257207da951c6b122534a8c894514fa332149428f8151229d4ae608f9173a2e609b27accf5915f140de540832515ad3fc650f8a29064a28da534d0371dfd287650e86a915022b5c55c8ff115f1287640588130f561f448b38a6b151e49a45654a1b9436287451a84b11489286e53484b50966286a358ca8115ae12c457c46ab94ae293c51b9161200115169a185e3039607242b0860d0d72161c3fa85450b6e171431f81a900da01c4209841104a22ebc0fb804d0d563f4c285843b01721b3c35884628d5717145ec801906260cec95c811f0d9e1acc35586b1092e4cfc45792bb25414cfe8df92a0a5730cec18980710b8a4ae486280d704d609b433886b509424a9c99288d526964a2c162886ea5731a5c9ad51bfa37e4ae2864c513119133167428e411989193674a8cdd036639522a2d33f0c1a4d0c0e485e30ac21fd42c386b90c9a15142dc839b073e18fc20990c9013e4d4424c869ea1934cfc9aa45458ba23f4c2ce850b087602e4367867f08c61b742a290c8a6a700cc9ad8352a67f193405b90a384c609aa789c11d0d9d1fd60298ffc8c9b18342b0858726ae00cc9a181c903964d4c2ce85b90b42167c31985890bc61ae400c83130676203c32681f704a201a45d790a301e6149412d826501ae13645c684a114c63bdc7898f171e163a5466e8209100119369a181c9039618342b0858726a618cc2dc85a10b3a4d5c019801906721ae4407833b01620c8c0de861d008e07a408f811900ea1b3c12d82650dba495c99f854909464d7c3fa880b0d52295c5408ab9162208dc20d864ca6bf1d743d5845126bb27dc7b68a36a67f14f428e933ea6af4d0c0e5860d0ac2161c9a9935726aa1ae42ce804d00324d6e12d880e97a703545e95359856e0aca9abc1c90c1a07dc128806901224d329aac2a304d94d4e82c85d097b3141c5ec53518146029433f4c7198e209cc669534f828e048a1f7c50d07dd4d360798120a69728f450f8a29146e144c7f853438c1a07c432a9342a69302a424e4f5786be3d5a851c16d00ea011c85153478bfa3e6a9a2c68b0d122b9a9a1c1f503e2011c10a8250a68317f47dd533fa64a4a8299ec05303e94cee1888586a673183435c93378a0e2e62253c87510e2) (q (ReplayFast.packedGroup 6 0x1b8438882270272009c0df4af580ce1aac8e28af5201e489257ac0670d56471430781f70476142c32a85831abe30845de8af522e54b1e315863103a9476e03591daa57305040795287a6be295a926ce8b247706cc6695225a38a183c0fb85830cb6357c89a86cea40b10f419051c58c1e07d40fb8587047e15942b081d4a0331a749634de9a1861972610c1f503ee08fc0ea46ab8b6a1aaa539c25b18411aae80c8a7309461aac033860f1bd2471436b8bbf0d724ccc2a34de98d5608ec30791c50dae2efc35c8de8a38b4a8c539462d8c5a40dc32e41e183820782550c4f109e62882539c5b50c1e29cc36b823b00ce47140be8fa906722a845aa8f8ea38b47143078a730dae1aac11d8de9a49a37a2839c3ab20e61b826f4c60f0dae4dac6f4865ca3d30d241f851c594e6183c35c8bbe94e729cc80cc60f0d56030480784670cf2161a807c34f26a93ac619d843908cd390631585e89bd3196c56b805f0d9d29ce53988f09acb1a648f44d5f8c1e40625acd20503992bd630785870066357a539caf50d56019c30783ed04761aa42da8eb116b21aac0338a7304ba096c0e9936d1aca055c094826509b237a26b2c8130fa248948074a739d6249f411d8af50d52202c3d58b590c1e4adc1358267016e0a8c8858a73174e161a539c0b1254e0c8c9a98a730d0e4d6a6adcd531d5e356c0ef8e3a95eb08ec2da86a910261f44405875d1d621aac033860f15ea095433d825d04be096c2c386eb069a00cc9b68d65024e04a407081571c82403a57ac23b0d52202c3d5875d1d621aac033860f256e13641358267016202dc1518713238a0fc419185830dd629cc15b8af5085a199c33f8289032206f40e882b300d601bc070928694e7291c5398a36a38b357c2b183bc9d6308ec355860f0d721b3c2b080670ca61aa42f48bbd1016204c0de87d10f561d742b0858706460c446b291c523964bbc13580b11c7f114445d4d6586220d4c01992b7024e04a412a80e102ae4d648074d5f8c1e4cec9174d579aae3ac46b281dd1c95355e6ab81d903be357a6abcd5703b638fa885c3ab00be442c3745225a47620528e8c4f70a71403e5238a1f1452474495c4b598d5608ec033860f201e2b5c662913900be2d620bdc09102f544e6307865b0d9e2d541dd833907e1433610781d0a0cb44e40924cc580e6331281bc20f042a17a2807c6ab15731ae43078b58935f083c0e646ab8a16141c95186ab0476143428584ed0b6a2ae2355c5b5047613b4285850d135e1a0435549af8a1a142c365823b219a15843079037135e161a355c6ab24fa0adc8f64ab98d56403c55c503985463bda619c06f20712b5e5918c329573273c55c906515ad43362b0860f0b0e19545de85e90622083c1db8cc580da092a11dc0670c1e1b6411d850702de331211dc0670c1e08ec27086d90c1e142c3679225198941ce81390cd20e52cae0148b2aa44b19cc35c86e917864ac402f82ef2223442c1d54cc58d9e19cc5a685868d630f34530423b8db2019c30784e104761b3c35c84d90e261b8437486b103be07741d58049048207425a6c12502524dec05090e90066017c375c311003108ee307806709c216d436c84ed0a1a08ec0b2811b09b209ac136867d0ce219ec12e825f04b6467c17582f30b0e0e949698a63135e40dc6628b4d0d021baa4d7c311244a0eda11dc50d09da183c03384e10b6a1b64888823b21a6099c5b5826d05fe0c0c2c1867d0ce202f4120922f05ba0c3c0a9814f09424d5c93e8b4d135e4a7c15c8f9a8477183c2709111053a183c28684ed09c216d49518b4d0d0208ea958c3bd0ac64cea888c50d0c1e158481b858706223f4c91783b7017a444281bd03717792d3656b8b4d15f14446038934ca06f183c2b093692033003c00b922e9eb3025c06544e1848a07da033c60f09c21b647ac806702de2efc8d48f9709aa147428d8fe326160c048c3829d04420b727acc60f0a16030488886ce80cf138430785b500ce13b4286811f04d64a8c33e86710cf6097c12d858709b20c8c0188353061e4c8c7ac86a910161eac45d90e11191403e81b8ab89da33a8467a8ba1836a3b7a5a6cb0f15024ac455c47398db209140f8908306011bae11d8ed1139d08ee93e929f20320ae45d040678c1e16d436c82df0c8603d4367867322921ba42c38be300be0ba417583ab09b6021c9bf8123044e457c096900f0a56058439c86eb00ce442c0eb804703e208ec5988f031699442e35c90212215403e335867522de1c4c531900f09394dfe5f1805f0d7240c49bd8fd300a6074c885537d8bae07129bdc017002603cc818807126f32d5402f5377863a0eda149c2970526053c06c53438ac24d0a536c2bd14d94c4e0349312a6eb2f9c95984968c8308843205373881e0dda9afc2c5142d4d5e251849914c54a3e079812289c3183c27085870aca19ec9479153a56e454a846c68123d93fc62b08586900b096c8464291900a0a42355cff10d553b866678edd070a3b82881d10319194a3e270860f2493158c2c34f598a3e3d628a2d2250775419615e8605249113862da84e09da3285c5878db11571287634d93670cfd138627081d70062183c50e808f0cb6016412583dd0422031c7c74a1d8c1e4d7c5f18a1d0a0e1b5c9b5865c94df0c3c00c4a51861e472a50ec03126aa2f8c5378b2f2546) (ReplayFast.packedGroup 6 0x21326c0c437218d146629885189a7b34f46c04a0f949e0b145075463941a0b145265461890e11f433f545f93120b144bc4493891a124c801545d90de0b14442545b8d4e2832a2cc5550b290576040815ca8af4eb442e4bd1a6ce2f42721c69d093538de28683e69b2f38dc6cb83c71a4d38de1e683c31a4907ee0fd8e3703fe38ea0fdc1fb040a390a8e9c41123a616bc00b837ca8ab16cc2e747a187864ed42eb87a10f260eb29dac3c32769514e78181f4a8a300241b040ef829a03baa27c67b04ca097412f8321006a00623dfc4310f7e139aa26c1a90535512e4fb82c5146d51264ff82c51479511e15b8a1ea88b0f6c9ef5443801e005c1ab54418bee49faa1fc15b02154bc621b925aa5b7107429c4dcd885e12a42254d878d4e3f9c7b64bf78dae2fda6a1cd431b0d2f262648bc89b130d0c8d24d7d899246526a3c3a70bee4b6c2734d458c323e3a61fc5ff187d34fe12d92f0997734fc6be4c9d9a8a373407e8d8898b703f46a341df83be327462a81d918b532760ed81dd193932b665685d719754fb621b84bd093932f607c815e993711741ab4c598f164fb20efcc591936077c65e4bed899a2fb2a1ec67104cd50ee3098358a29b14241a4914d178550e62fb85010f094986930907aa86f250427b8950922b13d448a4a9989de2a62a1ac1f52867023c02b543189de13d44a6542f858213ec3c2542d865641eaa15c5fb0c9541be30083d920de15fa83cd079272540ae815857a8ef741243bd50e580fe4e4c1e290e4a85302141d44fb58bea3ed23b8c68d0ee1509e25988cca84b12cc46850c9a1922352a11c69b0535431e250849b097e431aa10c1c10565507e90a836d0ba55076306941b8ace17a22c9c68f0b2550660a083b4a45b0adc1628f6d05c606f49165349a6924c8aa0bc21d282b069c0c48266a82706548805411843a42eaa07c31d077d078615c81e097ab2f548e0428b8cfe16cc801828aa81b329c1c58e669643003c590428b843a0a2c0d3540b805e0172a04c2bd05c5501e10e82812175501688f940384ba099a76fc38f1dbd5006058917295eb0adc57a53ff8a120d242304bc5978a00629a6c41326994e160ce9384a7fb1b140f8910a9cef08dc4d44e6d9cee39b41fd8e669cef0fdc2028e76a7f707ac12653f9a6f20c4402f53f7a10e12d493053f59fea140c25e93ef806611829f4c41327cd39062b38e409a7b4fbc9f48d3ca7e7142c23351a5886e46929f8c62b17114fbe0818d3c9a77040c07b8d3aa7db04c40448b6ea7d71a3c0ce936a8def3db416286f69b2714242344d8b8d0a13fc3c24d7f9afe345a6c3cd291b0e03e46c94d7f9afe03e46c54d3d9a9203dc69e53e981fa374261dcc3b0c9d4f9e110863c924b36c449253e58a0615429f1c1ad03520a2480153e19b7a07329efc40b217d4f760979382a7b70c541aa53d99b7a3f6a9ebc6a10ba5368e0988da2a7ab46d411353d3803a00e24eec68d0d1627729e7c00d279d0ac612b82b0a7a3054406e53cf802a0d525dac12f176a03229e6c0f9004e01029e5c60d17b14a2e3698550964f02245934e1f9c3e4a2a10bc187042e069a9e4d2830286048a9e3c409062e0df29e2c88511aa056c4224b3b870e2cea401c39f10054ace18892b2a787101c1fd8534a72318249c853c18d9207c29dfc61303e14ef604f80daa777087c0d653b9829e03729dbc2250c9d2f5e2898bd68de71bcc89153b587ea10929d9c5030dae46aa13cc27704f204ec06553b188160eda9d7c67d0ce2126a9d6c8530966213a994d32910b94eae35c860b17f14ea628483f08e671ccc2c853a7887e12729d2c29d1ffd4e8e27a93a185761e129cfc29d16d54e76122939b8db20c028f6c6810a020afc8f64ecf9d9e17628efcfaf23bd3d7e1ff83f9080e3d7a9cccaff0c022ac2821c14520854e5e80181aaa72b169c21952d7a33e0df496b8017051206aa9c9c3fd06160d820c7c1d1039a063c2f351b98a5e04cc8dc53918ac217a29c7cdb308ee3bc29c6c4f90f094e2e77d858f1de14e261d185e6a35b13e48d6538781ca45029c2c25704ed4e0e040815d219600e261dcc3b0d494e0633d866d052d4dfe27f8f9aa6e332bc2c78cd6a6db10bc7d6cfad0d454dae12b82c504ed4d7e3f485db037a07c29adc67f08a609aa32bc6130cae07da983cdbd03a9474e2d79364a35314148e9458d87ee16326d2c4ef1b4939063038e4087df014c1f745db8bea176a896c509260d421636d91a8927713c449d50718c3247222f1c5e320e141ee2fa9084978718545e1407d80fa44b2830c09f20c10fae7e7805e87d30fac36683e88fdb04bc7ac43a9871e0ea2000c58d07123ef43f68009000241ea928c68324a108f6121823d00e94d6627987668ed700cc7e980c48c531dac3145357846e3e4a7eac4fd1fa94d560198352a6a7097c13447718ee21a929a6c2151ac54cee0ad84fb0a6d47760fb81f5047a0752023c04723b94cce018803302414a9603780710c7948962f48f850b6547160699139893a4dcc24d4d5f81a60a5a5e2d36726e12bd616282e29573411402f4a5b8cf619b414a46ab82de153a11dc15305b106fe95284f709fa296a033c60f00ce08ec35585b503ea3c0c57a860f03ee143455c83c103ea075c6108ffd002644e432d865500e20fcc2058f8f01e62ebc38a86e9178a)))) (q (q (ReplayFast.packedGroup 6 0xfcc2d58d171a2a347417982e91a26347c13a8131042e34648b486fd291516ae627838907e6082c68e82f305d2344c68f8131100234942058d2b0fe6189c3d2452180e62d0c2d5824f198a196429045ab80e6000c0a485ab0cb245fc0f58d191a3a3e8417481291a3e0aaca4645ab80e62d0c367865b04a214865b68d1c8927022c2c482cb189d0ea680181a886fb0fdc1c08824819f0b2c2078b431a360ea41be846b092a124c6878b130df241740d581a904de0874067813b1a3d0ea61d48d290726309400b8305061e0c5c6908d2507ea3c0c9b28d191a5a191c3d043a9873a3032165d1a11a4e0a3e68e827584de0a1c140828904fa343c3ec8d1e833f167c2198fd90c76172418d86090b0d0346187946c819b18340fb406184fa3472001c0031a4651e4030808b9812345a030c0cd00c216ac687821d1a3e04ec045406181a234ac06680610422346ca3b85ab1a1e087468f813b00e602540098149182a16c2066c5ab1a1e0b2c0308095002609d409d8d1f00260332068c2cb0b56343c09e80031a4611dc06840cda8fa069a001c5ab1a1e000c0668d171a3a09cc68f8c4f04de05240cf947b22c6346a0cfc213036a346a066c5a71a4e0054066837706fe16ac6878c25051e34ac627819f00ca04bc09d8d131a3e35ec68d839b1a420ea438087a70a4210941e0849f1b2d14863218647166634b20cfc015019a0df42d58c4f184a11ac68780950196067c7de83fb0dfe34b41d4946d1a410a3e61285ab1a1e04f41fc819f802a03341be846b0b56343c068c061012a1c5a066c5ab1a1e018404a83f3081e34ac693813d184a1c5c6938c250b56343c1f9840f1a5604f403087530df20054235846f06f234a41cc8d210752313a001c5ab1a1e018404a801500060fcc2078d2b1a4e04f461290bd08d611bc69480cd073a0de2066cc4f0b4e2d02001cd27002a0a3c1bb858906ea018461285211a5612046948c4f166e03341c98d1b0e4a3ef406890250dfe345c01c8003033d2cde00a828f06ea03347de86ff16262eba290cc25002a0a3c1ba846b0b56343c0308095027a0fe485e428f851e3ef437f8c4f0a42345c0688d1b1a4e2c4ea3b83a9272a3482068c01301a208445894521989e0a3c7de86ff036a148468d806301a114861cd94891a4d0a3e2908d1f166e01940688d1b189e0a3c5d7c1b51a2d03362d58d0f012a11ac066428f843a0a3a59bc5ab1a1e025406445218b56343c04a813b019103462d58d0f00c2025400a85210422084c1078d171a3e346409d80d105964252290c5ab1a1e018404a814900ea01dc0488d13025e41a2147c14900ea16ac6878013168604f409781351a56344c6888521015a0a3c0d44b13a92234b42d781a881a341b486a80d1162642a22d8d0bd04de06aa2d5c0a904d50b2e6128d26851f16ac2d8867e80c301840fc8013034e01841478d2d041a2cda147c06103f2004c16540619a2e07f468d814903f201841048d1f00ea080c68c80131fb6090c5d740619a2e349c1018d1903fa346c1048d1f041634b403081f9012a004c0a48b43082634ac16e904305b2075413782631a260b7c17485e10a623adc1478bb51a1d474e130926524d91f6609d8c25292e525437c86fd2092417406780c908d60024a498d2d23a6348c1fb87d929161624a3a5495984a2d0c1d48d21101e00e41bf83890726348c69491790b4e51841bc549387f6083484a548f810200e29bec20726f905260a48c4ea9130ea4690547f9a2a06c468d52d78f4e108a0a4c14916832d0468b4c25810a313a604cc4f168306cc68a4b3987022ce237bc2b70ded2cdea3e8d1e86cb169c0d44149825601bc627814903523c0c0d68d15166e346413794891a5a081c6878d1d050230246938d13292602140a08c248293313c1b28d0f029e052468f8d11292a085c1558d1886cb168469685a71a4610146278b4106ca34ac0a9814725ad2d06627806900de085c68a81b71a362d046278d1d036e346c17982e925af302468943659a4611dc6968589025609bc06787270f160d941b38037001241a4106820728fe347a59bcd15036e2cdc68d436588ee0d92604cc4f0102347c095806f181209bc10b81ad1a2a34642d385a11a4634b4202948b0dfa523c8b44c09989e020468f807100de2d0c68a81b71a36347459b8d2d041a526c69185a703524b5c23584931a56101c6044b3780e201a403786550b422d2c31d8f03166d526e095820d080a302423b8d2b029a30966129068a81f343c23b8d2b034a08740a982dc987330e4a07549988220df2a3fd47f1a31525e0108d14a92b522468a43ad87ea0c241d6421f8442104403a408b8b12349c1088d1b043e34b40fc808b07f6191c6b04007827609cc84a90bd21aa001c0cf502d833e40b485c4e5581523952a49cb4307ea0fdc1fc8d251a4634ac24993c6a9230fec693548f8712349aa46c0eb1a21522e1029094a91306cc68e82871a2d521e209863ca90b054406c5483850e3472a40c40b281d51fe10b947d85023472a3dc1b11a2951e61fb8d26a8ef022c69354759e0634623dcc1b71a29189e3dc8626a8e7163c183840506cd1c7638e84a08b2f16742cb54718b7251be30b90fca8db0e6c7ec546b8c2241daa34d46919ea0e247a3546987020e146835467896e22baa32c8550c0a2282863c6030c02) (q (ReplayFast.packedGroup 6 0xf741aa42f185e21b3a09fc13f1ac12d0e5a1946907160e1c1c18cf296872d0c6778391071a33ea677cf3f072633ba5a1cb431e8143d687a8f08a62b140c26586d30a8d4bfe336867b0ce61762921c0bf0172462a907c80d0f5a4bfc35251ff8dae490a8b2c6d522c9409610e81ac9eab15542548f5490ff483c43f4bd589f20cac2598bd48f9b1a043b38f9b0f6e197c83e47cb896e40943e587cd0fae20348ff907c89cf139c1d18e36a3cb479435453058e8e0aca96dc4f925b54bde3098b78a5c71a441af8555033a1652891c68f2709445e88b9122a58b142c8d24f559eaa438295ec4fb23f106ee0ce81baa5771ad470b4c09828e3022324c5fd0c914a763428bb0a5371b6c98c528189ea039495e4c3d987a1a92923c4fd248d49fe35e93b7060549ee2aa8592a4d30afc9ab51f9857e1d9a7aad1f90af53aee36b85050a992d0e5a18f54975f1b645d74add8bfe2b724b3c0e512cd35be75d8d6f03b63b52932cb091622187c58752338d321272533c6830d0a299a90dc5c300cd48062f685e7043618fa8dfd1bf257622ba64dc033193547c69b08ef6a3db157c92d51bd893a027c99151818426093c0348c00835f08740d7517f8b0a17328b2c2a11fe3099c33886b6978f19d422a86ce892f182433e8ff108ae09aa082c7c30f7a1e243e581050a6d09fe21b8bc708c200cc1aa8015062a0c441878497093a054481180d704fe017c84d47fb8c961fec29b51638c123fc28a2c2570e95435636a82a1098d432e5408a75095a29c2844cfe3273541a62918b2ca09f38c472682731b55410e12d867ea04b13e49344fd78db22fa27c6c1a5032100061fb80009f1304bc0af4e2d890a4f426ffc6d5262937e62d093ba9bef0ae415b88f4976f102c5db4bdf8d0a2f7a6faccf3078a33c26e0cd331b81378600e8027005232826edcb7706e93696007801301892d260358b489b3302f405b918a9b2f00cc59a479d879a1e726c9c08d00b535e61df83e89aef100c8444d2d858a287a695c3912372432ca4747a583821e92694c32b2465349e05292009a4b18345fc4c3184b62ee653993048fbb2e9c38b47c985762ee4085479d9c5a0f1c6a647999c5a37d407c8d768f2b02341ebc02f00ad0f561ea88f107ae130446443d78a1222ac1ea83d711e2133444c45d996ee0de21ebc8eb0a0613b425188d508324a021eac8eb108a116c28484ed07aa0e9c2ec87d9154e17d41eb45d989461a8c28483a708b61a0440587d9154e17d49d143d58a06142442283d5115617dc27684a30bb229d425f8adf0d1634622ecc84507aa226442285030a1222ac340845b09da1b2c36684a3097e147c86488c9086a369493d8f8d020a4f1420e82c11b3223bc42f824522890f5622d850907aa17642fa87d9154d1766284845b09da128c68c83d789461a344f8908d057e4e9451443d588b6128c1ea85f70a0613b436586cd0f2a106c57b87d915e2155c193907d0faa1f743f0879d0bb20f5c30e803d0cba26dc12291ed148d1e562fb850309da1e541e983270fb22bc23cac6810f321e6c4068769057e291c9d292c487ab13b425184190bee1a043ca83d50f9219843518f9b1026041c8f847c98bee1f2461880f924fd1f2608381010a721f247bc47958bee1a043cc87950f3620343dd87cf0ed21a8c29c80fb0cc23de23ecc6cd0fb22f865f0826a9a471b5c5f44d21a78a05dc70c4d1f802e07340e9821b2301322e256868b2435321e6438d1f191606cc6ff4d1f836e4592643cdf9190e06d46fb4d1d8c2651aa68dd2e30af9346615d8f9a8c9310743244d17863e0ef268ac50925c9344e30886d71ef52fa635c8be89a231a44254936c9a1f472c1354c4f865645d21a5c34b22d9313636583f0976f0c441df42338466502229ac4ef176e14d43308fd69167509c4594c258816313260ac6c905f92bae2898aea894b303446988b9094a231a606cc0d25ee22ba606c4b32379226e44d889f096622a2604cfc50a4d2ed69b285e8975f091417e4b43a8d20e3c67e4b418ace15842e44b37828205d2599c56316ee0c3c589c6c50b0d20963038bbd27b6179a3fac481081e2dea3f9c43727fd1f6619d834f08be3aa23dcc25f016e09aa3d2c5f325391e8619e8d928e2f185c2c346478c1a50740f8861d209d189e285929a8b630af492845af818609aa2d5d43709fe13ec56445218d0a4c9a249c6190fe90b2e6408de10366376a051c26704da028c017811f00ae1424062428f844235e213ac24f1756092a0c4c3dd24e9033e3658128811718dc31f840d0bd901861d8860b1711000e045800328f2348c030806d292234b42cf86551f31022e001808b28fe345a045cd2728f2348c62783f907f634ac69685af019d000e0458c091a2e51f40018d0f00c201dc0358c4f034e06b468a81b71a3602442d38d271a26348ca07800082930334890408b989e2d0413a8d1b0116347c6278d150042018416580031a1e349c09d8077223e085c0c48d190b4a522c37e94948117302468b8c4f1a4e022c3dc8d1a81170a3c62740038116000c0a4948301ad018603082758f72313a030cc4f1a3601846048d170b4e0b2a030c06102923e2404540619a462d0c29086cd04ea302468b917928a6124c2d2929500c219fa249c21703e909d624980731696093c6968c4f1a4e0e246128643198a) (ReplayFast.packedGroup 6 0x14142a852f5857249428cac0c125ea4652a7cc0530a1a0492a7bd2f508c553d636e8f8ea1f71b6c87d54f38576249a94dc16f253534b6319863500e92746a788d2d13a153c616289e2a44b48945c44feb83823faaa77cdbd03a553b65bb8fb88f83039421a87c09fd70e9c21a80e51fd613aaa75c40f1bb553a627d8fbaa22f12b488b47c18f823dd27bcc437261137d60728f789b5f13cc48f4dab80da01c40b94d69825200c41294d319a6236ac0ee8dae9acf53a4680cd01078a0f0c6b34d019dfe0f346b44c639bea34041e183cd18c553a66b58f11078e3c02a69d4d3024d539e25194bd8a1652f2a72c48b205d538e0a784a0a8f3023c12853c9814e4f2297ac0c125e9395672a829aa67b19e433e94788fcf01bc3f3529382964a4a97ac67d25e94be66d2826aa48f023c02d42bd807a0af25ebc15b17ad445e2899116a44b1c642d951c189fe13f448f492389fe13dc49147e780e21f9a8bac3f90845411e30c8bf8a02f13f41958bd50cbe198480b917497ff491c8e047df87464d1a082c567244903fe28980ff1d062ffc3d480fb25f103fe07f8105255d07860f0910081cf45142ba9166805700ac07347d38c324cf20f0c1e10fbd03a612b868d0fa5039e07380e9208d4b6600992d8a9c30ae43b354df8d123eeaa6ec2b91f75536e8289162a9b3148c33f54d782b62232a6ac32b1431534e95c8128a9a30cdc3ac4f57817a3d5a8e1c0912385533e04f80d89cab395406c54cd8ace18342f78f85243137d66fa8c5ea9970e1474f54c9860e0cb294ec42f2539531e2fd8d8aa98b185422354c39e163a542c78f1ea98318049ac509d8db64272a36c0b128d952fe2fe919ca97b03045d2867d08c54a0615d9280a9770bb436754b98c222eaaa5bc25703360b3c13b54afa95e09aaa5ac0c504d552ce63c827319d152c61c28e2a8f6f1edc39554af8cfa4652a56c6cb0cb952ae1fb836096f3185c5bc4d37818234daa54c60d0d9d529e34485f30c3e30f2a52c0530c3207daa51c61717b12f563008bd48de712a4379949d89fe5272158c2b705614076099815e9caf030480e93f29ca339442c78e56a9431b5c32e51ab8a0646aaa4fc5030a8d527625490e0a70b06dc65c4bc98a062f2291bc4fb1f35241e15c82bb120d41fe15c82bb11ed3b362f385ed04364f826c8c2190f65353603982dc9a6f142c2344cbb8bfa34da64ec0d720fd1bd616293850dea48da0a4c14903dd03f664e8cba8007000c07e80f91b21000e00180f71a9934e62eb8ecc993b327408180f71a711d462f391dc83c31d440f0549b88124dda7aec3fb080e10047ae437d879a00a41c0830706fa1dec197549788164ddaa4ad3130a91524e34e849d21fe19d433e8bc4a92308bc11b89caa76f1a2c9db4d4f80fe02246a750938992140c2344dc9860e37225e2d0191789372620290929b8311b46da452185761482539c31d14e534d629284989a6734cc6e08d35079a37228f9c61902f924ae4948935125613c48f94dd38aa2051c2a34da988ae3eaa6a3c4f30ab2187c6a34da387c62e420e2c185040607126cec60d0ade072c2f4413b84e63cd209bc137026a04bc09d8dd2826f367409681371b5136766d18d9ca91b12a445b4b8b96722e2c5bf4e3d88de2fca6aac14b1709076e71e8d5503b63922a45c51314e150dea1b8fa6a913140427e892096cf01bc034814f02862d9c619412196d2048268dd03102410af615e8603045e065468d548389fa0cac3d88c4ea8ff053420580f3002a2d528bbc3ed22ee0f9aa3ec655272151ee0e58190a8f3376c2d95477839615bc0c84fb58d0617ec9d04b51858a2d449f5475785621d5c9f54bb18d063ed23f9c4c10fe5148621880e50a422ec429787c8a3f317ec8fc475b858a1d6c1585475861e4dcaa36c4b31d0551ae9b380190ade426a3e6c6010f9951a62af8716a8b310341db54538bfa17ec553518581f24612a1bd37321fd4fd631a8b8897a34d9c5e8504da7ea24725e8c69d209a2f42a07c3c5281d509e21b8bf0a81f0fd40cc53ff89f64e82158c2c505614fd61628910a7e3232c2fa88cea7b717d455953d38736161a9e6d3cd27a3236c2fa88e6a79b17ec2f988d8a79722849dfc5fb114d081610482051cfd21fe43f88cea777334c72681b703663b248d08e8a84f709ec16a47b38ce219dc33e9306815b02b407844798d1610d428986a30f6611e29dbc68d13fd4e6e2848b46997b04b465e52b58bfe4ad2923c601248d0f5628583d49a57008c69547bf89e21efa0f0c5f903c14e56344945882bb04bc0ae536d80f64f32990c4c926412e7627d8b9c875b0f0c1d64d258d72349259cc3f716714a460f49290a60714249815073a09641ca5f6c50917d92dd63088b74a6d31ae49e5536180f24f4a9abc245277d2f3e25f8bce89c3184c27051a98da646a23cac1190f294d1e30393f0a64f10dc9fa50b38d3a42ca98cc689268d1ce63098738a3e71a148f946698d0a19a275bc2631d6d4b5630393689843184c610514f8826453a961c605258548be307922ea4831a2c92051d58d264752936c60125a918b6303862c9b8722b46e144c38a0a130a3f5c5f50fd53d06130926c9e7f0c3c18c84669ac314b477a4ccd8bce17b42088ccc99f702345c84cf388121c6423e8fb8997b01ec65e4bf3826a2fca677c0310622))) (q (ReplayFast.packedGroup 6 0x395c34686a7101217d426e8445056e3efa26ec5570bea571426e8fbeaba72f54ae6c6a7102a1ddc405875d0c2648b25eac68d0d420a8c3518bd510161f5c3f4910121b257340ca897d17fe25eaae6d07b064657325eac6a105461a3486c86130aae17d4351880b0fae1fa483d8323262e0fbc33b8bbf10f221cc5ea887481ef03dc15855d1a2922fda7efcfdf0189265620f89948f4b25f451987a5145d573e3389348ab9b184471b83a31cf22e6a26ec6a710161d743468681056213748a25237a46e21e2ae5c67126920da48e54a7b8d3210dc25e8a7aa85f17e4a1755c9978654f48a64545a256215207bc0f70a8954eeae4810ea8e3418c3ee87170cf616ba1a5c67d0695513e2af953a8eaf0adc3ab50178966405a37ac6890de911e62568478863b102c18e4b3b81122cea000c0810001403e8079298a07f1ae481f4da9862636a25a6c6c716994c0e21c930289cf13bc2734cf3862e33ca9ecc6830ecd4d0e33e944e9a531804694419f8822067a767c5b528e130e62f98ece863b0c7461c40078412001a813d02727b12cee1fb8b3a8bbb18349a143ef8fa617741f755c990fe17d490bc83b242e21eaae3c033167d4fde9fb889891f70aec15c88faa6a74ef49a980da92070ae448148f3857623ca481c2bb12054fde35f93f70cc2493aae2c2b7057225f2ae1c2b72b7d570641782c1109156fe15d882e92330adc15d8918ab7b184c5fb55ad8d3219ecad691caab4719f413295a2a4cf483402f4a99953241ec2779266918712bc45f9253118556ee34c836d086e12fc99155b98cfe203c22b9354a8bf518c301945eab6f35f47fd55b58652279243bc4af10ed56ce4f88501122156c6a2e82e2ab5f24742808a28888b1a042ab9253088a1b8aac3d2992b0e2e92ad6c3710b6556ae5289308ab5313bc27a8952ab4f3f3c5db84a09fcf3f9c15955a589ea3eeaad1d30306952b162788ac4aaf700541b8957a86970974a13834b23955686251855109492b162778ac49b172b4c6c58962ab3f3e6cacec68d10dd566e45d8d8b1089566627d889e9afb0d1419994271ee235f2acbd3b71f755656230948d08d1563e1b68699086e46f45e6548d8872509a8f0d1e115a9521e15c89cc8cd310c433451e18d7e478247fc2b9057623fa938d2a5290e49c291ad2350cfd241615d82b912094c3e15b82bb122d232e98788caa773142cac75195919613ec41d4ac786864a62502c4c9253646524facd9904d5253e06e93b902860bfa462d48d118924f650284b313e924ae27a892a9263253c49e84fd1261253e27f8501151524ae35f84f3125524fe4a7893f09f62b1a4a7c4f709fe253aac9c83b0a0222826e7c4bf179935fe35082a29a77517477b47618ab21d821ccc49b0732128262dcd7f1a76316c6e7559185fa0bfc0b28fe293fb1a244fe558f81824c02480c2b905762402ac6c95f1b162b3a4f9ca03096627caa5ac015002252d2ac5cd5502962fbc13455858a165612ac4c0c11cae09a4ac3c3450666472aac2c69906da12fc21b91bd2601560e4f884fd13ed56064f882c5145139e673c8988aaff2d9c17f8153094155f61958668aaf710f499153498cfa4d22abcca09096627daabbc26704da02f48e5557585720adc4c4414f82a6053c24c508980d601a4036816b05ba42224b5c2b7057225aaab9d573128613f449b557389fe1404547486590ca13fc41655718d7a4edc351880b1e9e1eac8708d19128555be0e08ab2a14342844314a9b8bea272209fc407027d255e54d8956a5f3097497c556d80220152ab5c32b145155a60ad913693fb1a2c34689fcaacf0d3c19d8018aacb29d4493942f1321558e30c8b44926713d42798932aac30cec12e9426a64f1474a804a7b9fea4c9c1b891bc931f4a9416e498d931a29ec2fc898e931b17cc2ff898caabf13fc27b89529fd7095c7f55485813e5212aaecdab0a91556e0fa81f1011e0f5aaa7cf032a9d55669a880c4a03300645d39018aaaf10fc8e2554d86765532a12d425116d55560459390aaa710fc069849caaa3185c0fb553d8ac654f2aa7c1a9042207c2aa6c55f069e548aaa5cdab0a99552627a895eaa4b549402f55478d72158499f5545896612a45484bb59e062ed2aa1c15325a555066a18844a38b1a748e2481f8296207aa9fc69d086e54b2a9ec565284d54ee2b19436aa7308449f1553780da01c40bc4fdf9fbe4d42460c4ad118154d67ef933ea61b4c34465538d8c024e326fbc2bb1bed2a7e6b38a9eaa670ae44e15531886e1282893c25b224d54be4ad89bf007a2a9aa96c67f0d8e118aa95c5092a530cf494b55278d4245caa92c0c720e551060729440aa473dc450e55219f5645caa8ec00f2a39547e10682011dad5476135951b805e3082a87c6790ad2118ca13c0c32a1d4c9e9939426a7df4fbc23155199fca1542a13c355284d545e46484a91175545646484ad11a9544e05080f0a22f13bc88b546b8d7251aaa88c33107cd543e05d8018aa1b17f49ac4eb79d6e0a4aa85c15b222d522615f8d8aa4b7349c92d4a65887a4c22491c0a1018924864918a65124136be27a8daea3834704a448a58aa130c8c94c5507809a0d52809c145202605d2a80c5032a0154161919503897a509aa80c4bd0a8d299649184fb14c9039e21880e68aeb15d48a254ff8a024e82a7ec6d729f7) (q (ReplayFast.packedGroup 6 0xe2474e4c61a9963a8a62fcc5f18ca0e046304cf9998634342eb8d02996b33241c08cca995b32b465a41638102058a678ccc119f2175c6784dc7871e0e146e355f9806609b2af7d01305f957a60db8e5ea24f2fc433c86750cde449c5a153e78a061b6c2e983490b0a2e6493a805f05d61542952c733182e23c2893c503252e09949ad8ddb222b103c5e550f58e221c341c0870e99ab140c2c2833b069e2e64754845d0e2531a687a8cd518d2336a43dc45d066e21ea255c8d30956231a75acf1b1e22175c75a4cd7a22a336c1c38cd6a22b0e2c88a50878c2a2d12815c26b0cfa119260bd5ef182d35360398eb8982f305c6a64a7994f229fa80fd39f18013ae60368fc5203d305e15084cb182e57a26a6d1650542421c34991490daa35346ff82fd1f8a3024048817500de4a940a1902b224e501499e9219260e1c6475c4d4da10e4e7c15091490d263534afb93e7205643ac38c8ddb1b223ae68648eb8a10f1b5415095f91bfe0bf4048817500de421c12755f985424e7c36a9013210e4602575caeb15ed421eaf585cca0d719ec190502b8cf615a42b58b11a84e09a2399d325162223c444c939f11de22ec39985b7119210bc815886910ca493a815c42f0d2240ac46f473391de22ec150939f0b9a571c8a494c520d61ccc464506b8d0a20b4431906b108d1cce21786850d22095c47285590c3e1cca815c6850be6155c194825720551ec619487b1210d2c4658882a111e103fe20f868517ca1a1407f4b11abf22a0458895f909a246fc78b841f15f12c4658895f989a21b547f850eb9f2a0a2a66ad0eb07023352afbc073216935360a98d4d16f51cce1af8732957b4e1c55e53e9a7d20a2aafacde701f235aaaf9c38f1c2118ee10a863aa0d7106c192906aabe30e146f955ef8946459252fcd6714bd57b62e995eba1ae117490955c7a1ae3e76ae3826c8af71a143b487db065215ec3328f9cabd30a8436a86b70d2619bc2818bf12bcf45fc36751818606460417f55e58eda2e62a41c503099e10dc980869524f20e6c8de53d98aaa520a9e1c4f309ea24da9d9cb7525b70efc7d78dab1d7524a627984ef152d17de35f85f709ea24a28d6c4f5128540f62818bf10dae4ecc6c1c3a11ba6403247cc4f309ea23e2694c3af23fd245e0728916945b28941958a2c889f1a2c2274bb3885e34a2254c6a5101a4f62073c7ab01cd113e2548bb31b0508063eb87ab0af619942274133883a17f432492db235a193c9e18201026640f2af1c4a917fd416e30c826b2bc619ec82d55e384d6343c33d9070a6b33a0c8b380b106462f822fbc5f726b1535619394d4abc3019c36e492b8d7624aa6c1cd8321c15666162910caadb3ac494b834f1d512a0e54284ad150553de03581d4a913336467085d7197d4fc60428038a6df435c1338335068e472a6c1cdcd064602c46c18716a65755b41f45263a78e0e82930c5572055484e3ec947104d63ac41a791ca9f03185413590fd0672472a57ac61521f923d63dc826b0cf6097482c871690f70d2c13444dd91d621bc26e868d110a1a9440a877710be517453648798d0221e42579359113921e69ac888689bb1a3426e8617110a21de93086a489bb13749958885108a21dc2fa88de90ef1a34352880b291222ea43ac875096621e226ec4dd09461a8447a95e111ea1a34352880b0fae21dca81832320f6237a43bc87726561a3426e887b29ee0afc57a88bf095e223a57ac5f52b4921ee57a88de90ef23d4346887b1f02137443b887115eb2bd447ac6a111ea51c419d834f26dd23d6995868d09ba128c44295e3086e23d4a1c82bf24c63efc2fa921327e1498e2769263232950e641c84b7106123d634686a510161a0459e88f5108a0afc7dd94392b31578e46585f52bc60afcad255e3907212b441b55e1a95e51c4ab0931695eb1a343508af504aa4c5aa82c34328e153de41b84af106123d62fa88f4a657137425186a129ee578445d932b22e6541498b55e1aa2e1372a82c0bd2b9553de28580c129ed3e06a82925295eb1a9440586810aae494c3a5832315e9137647584dd10dd17e62fc8f80a407480c03355dfa396099aaeec55f25e144aeab0826689bb13748958884abb70ce4abb44dd89ba23baaecc3712ba3136499155cd8ce213649a455c1a94a470c3e9537f9cae0cecabb5237a8c60b8a895c68d0d4620543bb854495eb10b47fd4545846e2bd226ec68d0d4620543bb86a105461374ae68545246e44ac15f885f045e56c2895c68d0d46202c3ae912b0d42151448452378d420a8c26e95cd0a8a1a3448e92371bee212443a85f926fd48de35082a309ba57342a292370c1e574291bc68d123a570442485f9246d15168b990d704ce55842a255d78676472aae6c4dd0d42486aa8dc0bf01722e9a47ac5f7114115168b992f92a362cfa26ec4dd11ea573434686a310161d742a255cdab9a23d2aeac1b51d91574e62986eb09252f5635082a321b123d652684dd91ea13745ea868d1f6637dc35388150eee20243aa868d058a4dac0d882e291eb2f5426e868d0d46202c3eb91010bea37dc47a84f5211923d60ca88f497ab184c5ea86a724c3202c40a875d0eee48b25eac61309ba17d434686a1054645cc133867704ba30840178b3f17ee2454ae18fba8f671ecc0f844dd8d421a345ea93172ba6498412a82a30646) (ReplayFast.packedGroup 6 0x174c2e88cff22c618246e184d501fe2f8c87581f7252209ac33892ff820a168471a529180ae1ab42e9916301fe43ac5a085d11b86135435c8ed12233169471a50eb80ae1ab42e9916306223e742e88cff0c122d0497c939f0d72447c5b683db0ed609ac33885b321bf18cc1db40ff80ae1ab42e985d11b8613545de85a11c6a1ab426a80570d72174c8b18b410ba22ef42ce8ed11b862cbc97c860927ea073482d8225252203fc2a480ef1e17350c74ecd2d106103fe02b86ad0ba6458c7ce86b90c122db42768b2f25222ef411284d5168217442ce8ed11b864e7c97c93f5039a416c2d08cff01fe4edc74e8a7f110e17f48754e9d9d4a3a9c69681b318db31b464a810318cd03fe47688a90bfa03fa696c841108620cc20d94be8d5b4be49cf80570d720a8436a916504ce09b47ce86ad09a219f433d8b3f22c600442e68f0b0a8605c40b48d251a5a0a2c74e871905fa26bc2f7428b8daa4864145911f05f93c2e02b82a11f3a458c2e6826d167e00bc008916509a240fc133867b0cfa1ab49cf86b91bfe3a742cf8633076e31a46b38a609d5b3c2c88c8cdc9d133a3c1c48e928117022c2f44d0980da480267fc71919ef167c5de4c2999ee342467f49ebab6a27aa5d9c5230bd118be15086d50605015e31792f9273e015c5d991651b861c4c61482f31c6a392e0d581a70b4e16d46b988991a2655c2614cbb322ca370c7ce8c15989622625d9c62f273e015c26a82a10b76170476f826d0c2219640588c151d5a30a48e08bb298533e746344c1ba23e30a4180462fabf60a8426a8dc325f24e7c02b862f0b6a06ac60d8e359c6a437c65481b51c9538d674493851c693b460199558983757ec15084d51b86015c317939f25f216d40d5860f05d2306c98f8ed104d6097c06d889910de3a9475381b329653b46afd82a109aa370c38980570c5e4e7c30785b51836160c01994889d4f32a473983891cd1306e26a858725fe2d0c44c462fabf60a8426a8dc30e2657cc97c939f00ae1b642e7889918360c046148ed106a257fc30886cf230e0f8c31780931d4d3b4602b86d906020a8426a8dc30e264e7c5a1859f0b46461c30895f706ea376c00a801101e2099402e8ed0983757ec15084d51b861c4c02b82490cb22db460d8da32bfe09ac0569540abff099401994b506ad306eafd82a105d213546e192f9273e447c44c95f303a60b7c63e8c1b04d6097c06d886f1cc652ca60dc5cf09aa370c63e8589277a306c731cc7b03660e3c73155fd80660d5aafdd39f00ae1b6418182ff04ce09b47ce86590caa501433b86710cf602c459f90d30d9e0044afd91650b9e16ccafb8374abf713b426a84d10b763ab42828c69176557ce97c805726ae40d48e3559ba6ae2ebc6c88266a22b0dd488a8fc4aae30d445a14bb39126223c44588891766221aa44c69f2ab13b7e26a84d10a86099c33b83589d4f088403a814b2a81322676f8ee698fb32e4750838f1d4d315e6708c5d1eba40ea146c3e9291232b46448c5718fa318c14654899d1a0e3c749513dabe6385a81dc07b207539fe7188d5903ba39fa756d5f706f534e669c81b5291134e67568d391da93a8e7518cb7070e32ca751c38b07263a8a52ec19d14b93a9665c8ea507123a9a6dccef91b7209cc74b42038406082c1048ec098c3318489e556593fa3e6a9ebd3d7161d522e481908ca7af240cacf526d8b462d0a02bc05711d52af645a88d924da22924eec3f1077520de00a801101891cce38b8617157a2e6202bc7330d42370c4ee829d276e1a8c40693d709aa1c4c02b94c50db617442af92f90d0220dc4e281d329160c8c2c286cf09da55c43b3548b938a1a849db84d521fa1b3475c82f31b2655cc3508dc309aa355c7eacd1910553ae636d8550906f1c5c30b8b9923ba33eca4a8da280af1ccc3508dc313ba1aa440587ab101a0a749db8eb906464f5c2e880570d02522c4e2892d1faa438468c8836a9174f5c35086a910161eac191834d1f0202c4a458ad18d761144568548b8d52202c191868129161afcacd548b90161eac40684511fa948d6058826524693f5647d87669d731ccc35093d715ea43f42f885d113ba015c14e86a11b861aa440587ab125a567c75c88fb1e9e3f5445540578abe015c38b4abda3ba00c41f18da328662dcc03587b280af0c8c30b829d0e661a8426a8dc30e26522c5b6955103e200c43508dc30d52202c3de87ab276e4be40ea806b00ae416c058893b08a222bc4a18abd0be63462a45c61725f247741f1850e9da3350c7688831106a0c944194eb98d42370c354880b0d023ae2875c9211ae1306e6618cb918f2306c6744eb9931a55924eec73327ae1a842e8855f09aa370c38995c716d6099c1368b3f0cfa19c4008803321fa1b2436689dd1ba615440b88bcb29163054afb837527d1277636485f104ce19c433e871313ba3054a0892a093bb32ac11282ff04263ae41ba90eb168618744ee8c3d112953ce1c78f629ae701ac03781749ae353cc7cd4d5d9aba35c42eb8d72a997167c5a1548b849e01cc2944cab812205d4037824e81ff370c44b88ed1086231c45c80ff11a5329e2d18ca196ee006264ccca31956315464c8ca71942163c1be51d59946329c1c08ca0931f08844c74e9da82257dc8ea4e71a91629d26eece711bba138c73e4c6585de4602630cc61071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c38980a3002e3aa412e82a10b9e0df422a8bab0cb22d0c4cfc5a71c690df62e7856b0e2649b433f405d81460a8402b86e700ba128c5f884aa80bb028c1508057010604dc2e786e720c61b6402e84e106fa135c281859717d24a5c3ca873880bb028c1508057010604dc2e786e720c6017426b837d88ca1c4c0618265194e2d0a02ec0a30542015c04181370b9e1b9c83186d9053a140c5f49297018609948c5859700ba0df460b8bf70dd21c3437081d3009207744cf83271379305e2e786c50cb2329c33f85a5131b318462d85808b2f344c5ba871921e90df69db86d90a062fa44dc805d06fa2fdc8da82270dd21b840e9804903ba23e41538f9a86fb01744dc85cf276e1a8c40587d72316162436286590ca2329c33f85a518c20df42c08cb7036615fa2c0d1d50362305a09bc60f0b0e19ec2b1813681071604041825d002e003c05182a100ae174c2e885850b063aa422b845f08ba332c25587130b2e19fa2c0c58101460a8402b85d32b9236bc2e88ecf22c6263414e89e315021a3483f8fba99af064472385b28b03015c0518083002e003c754858108ba117c22b82a10ba617442c28ccb09563262665c2a10ba616145cc86b927cd326612e8013001e1c4c8c6859796da44622c0c0a3054217442c085971903169c5a1459781460a8402b85810106005c2e985d11d9e2d0c1ba912700e601b412784ab1c69160605182a10ba6458c02b95c90106003c2e88ecf00ba43f436285890b0215cc00b8ea904ba114c9ad85970b4a168c0c890cd06fb31841be8c5b9c6632dc0da83891db90df66308c5f193206c47708cc906fa332a617c895110e1074446408380ae028c617808281fb03f40d98c5a985f0a842e9834f06764d2a373c67d040710e409bd42704d5024e05182a100ae135c22d8b988107015c05182a10ba643f4ae485810be21b14366956d018609947b884610cfe128c3438083150236bc6b8408381460a842e880570ba643f4366956d04ca1b142c080c31ee219fc2d2846109ae418c65394270642165cae48ecf00ba1b242c491630ae60a7406d8c6118ea04dc04982eb0a7e020c65b8c5f1bc209cc850408382d2036c18280ed05d631d45c681d30776080c1f98083185e338a041c083212a42443738c2f84e621ba373cf291aee3c8a049c0db18ea318429582df060215340498153081601d461781f910be077c0e7ccb719ae04bc712413798ea318429582df05e60ba40e7854d040646dc09b8c811aea32640c086e71bc333941c08ce69aeb0e141c78f2d1aea37cc715827323093206630820319ae338c64082ab1981335e712808102c61cc43a981b31cd932de1c28e3298ef1b342a64bc38a3e177c8648f629623335c75645df9dbe234420d889e8147028c35c8057273e099c136867d0ce219ec2ef86d917d2371c22d845f22ca458c2e786070c5648922efc0a304da015c2ef85d32256458a2efc05704da030c133825d0cf619c433e939f0d721b548b28dc70996117422d91631a4a2fe42e68b110bbe1c642cf85ef039a409c6b98dfe8bbf19ec33e83210bbe48625b1c2171bf24e424efc41d13bd125e24b8c1e81474e7c13680570146099c65b956108ba45945e185030cee2e64061825d16220cdc30d830f0cf619c433e86db1b8e0766328945480cb0fa463b406380ca018c5b18f5d1ebe378473e8f651d8e3d8477681d9281d32de65b8e89193d32de02b8bc304ce140c33b8b990cb2028c5e1939f0db646040b8824f042a01cc02b82670cfa2fc4136867716e2132c12e81d30ba657241dd8cb714be29846808eb4996f028c5e1939f0db646040b8824f00e6015c133867d17e209b426585d32b920eec33b8b71196e359c55b4cb79786015c133867d17e2132c2e995c90cee08942518503173217c465b919d083622aa744cbc304ce19f433b8671273e1b6c6e3d40528220bf26d0ce89195d24d66998935133e07040728da09b7f1b6c80286510b9e16cc88a855098eb36fc6e38c74982b359c5584bc380ae4e7c133826d0cee2f0c60a845f17561b6432c90cbabde0c0a60acbc3182a015c13682670cee1b649cf84d708b62fe432c8d91abde18ba5e1c05704ce09b45e1845d2ac236425e1cbc3182b45942558c1498ef359c4f74c7598ee31d2255c4ab2195305e6658ee107023322051c05704ce19dcacd80a30db6140c8718d91099657b2051c0572b36028c30b8c171b2345942e94c17ab362f0e26b8057182e23aa051c26704ba19c433b867d23ba028c0f88d91260e35cc17d40a384ce09b4061867b0cee566c121943301462f0c82385d29623472c5884edf8832107c45344aba51a12aa65bd2a511d51ab68b186eb165d03fe07f8cb707223a7a07fc393071a32c202bc05701fe4e7c3568edf25220a8426a8dc321d637e471a5291a73e1b6413382fd0cf64a4276fc6ad25f2015c07f8607048a0bcc32a8edf22ca4e12356d2f9273e03fc36c805718361ab415084d51b8638d402b80ff25f21ab415082450caa4e164d78b408d5b1b6430390f10606099c32a89af0d594a460a2862d05b943ae3039186968339049c885ce8d5b19ec2f4459d8c0e18ac8c340ff8d5a370c26a80570d72174c2e88b410c12458c67f8f9d01fe0bdc17986cf0b3a09ac33892ff20b633ecaa8459d8d723b443b5859d07b6179a07fc0570d5a) (ReplayFast.packedGroup 6 0x30c15085d306020a749cd86e9202a0eac839805505c2085c0d8870480af0a8414e803d00ae09ac33e86770ce219ec12f825d035e128c26c844f11320e5c0ab82f7074a024c2e9887b064633ec22c84e10d9e2fa44dc81d906b60df446a841911523dcc40587d715324234a45907b11fd0df625183950f1a1e3c1be87d70f9e2a6429c487b88ce1b3432e85cf0b3e54c40a39074872f0a8402b81af09b2113c1cb84ab8db2174a227c7d92ad90e5e02b826b0602355414e825d01260a840d784d9094619ec3388677007a2264227832308b21b3c2e785d303b212ac887835b006221ec1ca839701fa2d1e4198419107121ee3c7881106fa3dcc478437d8f1a1f5c1be89b6889f015c135825f0602408c15081af09b219c433e803d08ce1b342e785d30cba167c22744ab84d6097c8118ea90ce256b41b8844fa33254c20d7c05704d60974150829d035e4a8c22782f70b2d113e01e829d0542015c13581af2546113c338934906021b644cf85d0889f19c433b867d280e38d20d7c29d007a015c135867104be19f423186cb035e0c041d293af028e4b4a0d7c6710cfa408caa193ae80af0a8414e803d04ca12ac0d782eb089e13648b7845b20c6030c43d80570ba243f43628f7890f7418c43d4a63834e06b400b93791ef121ee21b85cf0ba61a647bc8be924cd113e255829d05421f9c01e843720c6030c43d8ba71186161425581af1f8a0bac01e843710f6418c0618ba711864fe422f826505422eac22748c388c21b342c3487b8186418c01e82650542173c13fc6991ef21b1c13f44ab84ca0a8401e86c90d861b64227c44f0ed643f2227c43720c6030c98485d0835f0a7418084ab0542113c26c80c320c600f421b830104ca06ba227c2a1053a113c3f3d2a325f2165e0498e34889f0c0414e844f095740541eb444f8186418c01e84370602099415081afa0e64c24067c5d10b9e401422f805681474e7c16e4097819e346c180403d807a06bc1508097089e12ac26880a30b2d1c6e0a987e68b2f0a845dd909d042614349d5939f2aee005c84187d321e63f7412744ab90f6395a227c1af054209b49cf803d017a06bc22782a1177642740b782670cee2f6412990f31b3d113e01e81af0542025c86c84d0835f00f404b84d50182142cab681ae812f459404b415d9b9630d463c40b3a97a0d4204bc4ab007a02cc04b95db035d02ce01e84ab0146174c2c294bd1b86025c2868339069a3e047ab85d11b52326204bc4ab0146174c2c2803d297a370c38993370b2e06fc6e187cb112e2224227888a80430b7c2ef8d071b9639cc6cd8021012e02cc38d873502ba06dc71782f31dcd165e01e80a30ba652f46e187130956161499b8bc28957028c25586c921f912ae01e8d372536298c38981af22b206bc051803d1a6e4a6c53187130b2e12ac87187ca8957028c25547cb910e225444b888d2586212a2cbc0a30ba200f469b929b14c62d0c2d38c7d0bbe446c68344ab8d9a43f20d7c5d30147028c25585970b82028c01e84ab0b2e0a84afc85bb0f9613441a88357213a2eec97580170622031c9cf81ae8f970a8486c4597807a135426b80c10d56019c018833706aa0c3c2cb433781820cdc754459780ce0304355803106aa0c549d2816f0db22c8460d8ba50cee19c40ec8bf68957028c01e859709551696285850d06a1165e36c82a10d6e1704335867125d609a40608350895700f425594bd007a019c05186d91b860d443898b468957028c01e850b0a1a019c1a840a38956028c01e85970542395c268816f17764e7c8f181532bee4c2a2cbc03d25321352255c6d9014600f494c91651b86019c38986cf0cb2109e44c8b43133e173a051c03d0a16141c26880a2826f170403340a3807a142c28391bf1132432428f8f4b29e6342a049cc1b1ae6069a041c9031f6623fa02ecc43206500f601e889880af305c09b403d80ae418c04186d901460a8414e805d0126128c2558503295e030c1328457007a09149ab910f0756085c213403d8db212ac2818be90946165c802803d0b9d165e2cb831124ea3ebc8ff4597a2160ba402f403d86464e6c8c690510d0e230c42e88dd108622a40ca8501007a31541c9906e81270174191805701460a7404186d90542024c26b845d08b233541358677221e23c49db86a310161f5c42f837da066237a049c05d01061b64051829d00ae1c4c9cd837d012609142708cfb17224054180437d8db24e6c007801716423aa422f90048127017402b90632ace015c05186e701061c4c02e90630542173c04993ef1756118c00c865904ca4464407409381460a842e7808300ae1b64389939b00ba414414e86cd0a06117c13586710cf602b42cb837d01260dd47e28d43219220e4419883b0f96210a082c62b0209165e187809306fb447c6fc9186812716cc32a8e3480bb020c05182a100ae017400b8c170b9e15ac04984a30956140c5f8866f0cea2fdc6408dbe8127015c051805d001e005c75480830db20a8414e837d09ae116c2cb8be90126138488783bd07ae405402f409381061b6402b80a300ba003c00b8ea906fa116c5f482a109ae165c60b85cf012643d41de85a7018e442a049c08300ba005c02b80a3001e3aa41be82a104ba305c2e7856b01264d6c32c85a50b4626321bec08300ba0df460bc60f24950df602e800f0106)) (q (ReplayFast.packedGroup 6 0x42c419457b9a662c6c69782cb20761e7222cc53f18c109fe8b185871a2e128c631827f253e1a8c408886f11461d140dd427f955627bc558819f833a32b209dc07b007a0a8402b82f504ca033c3b5829d05e64be460d82e9027e174487e8ecf0abe21ec3668551254604ec10a819f02bb2d0c3e5413b8d3216cc24887cb18fa05742ef813b10dd04fe2da86590956161a067d5dd019d01ee02b82e905ea0bcc150829d007a173c2e98699048a090432c865517560924276807b04d619f433d825d135e226485d85b31c8256b41b98fe3027e344c9cd84d9254602b43f887390062350c4ab8835107e210c41d93f70af504fe02d803506a24c9c22c80ad027e09fc07e858084ff350c5a38c7a827f31442c087f080f7015c15085d30caa190c2e7803d0d320bd4179829d08d6099409f807b0782344c9cd84d925464be46cb887b0cf2349c2d9802f06e612347f1812b04fe226439cce6318f9146679a838f1e4d09fe6838c951a16353c28c413fa23e45e49788da480f7015c15085d30492091402d82650cb22eac32a864305d2173c01e869905e60a74235827f08b6136429d8351111216cc33c84a1205e04ac44c85b30ace0994a8994b5077a1624630873900f608240d980371cda37745b7813f0f163994a398e6a91131664a30407b8b1216cc6148c9118c21ce462f8567041201ec1de813f2a2632142718d0484ff099434c827f10f619e42d9850f091a152243dc6991f9a46f213fc26520c6030c13f484b861e3f0a3f8cc8319860aac67447e7a1da12823e7c5610c12333239cc7391bc20e141c78f2c8e733c9467183891e451cce52e89da8b3b1ae42b381de8b2f157c0ef4581a872210a29fc86f033a23921cbc19d1079077e6b28a650031076e85f9200835f0e3c1c48eda80c71ae42b392f080af00f402b8063035e40fca6286152b9219d433586730cee4be42c3826b069a031404f95a700be073e84193fc835f018c02b82a1053a00f40d784bd25f2073c2e886990abe076c135867d0cee097c1cb873303a6077c175817102d20e9438e859f0b4e10561b9859683bf076c01e805700c606bc15081cf0ba209ac33e867704be0e5c25e92f90d32157c39981d309461b6c14e83011836408c6aa8415090214fc828889910be077c07e8841046234b229fcc770b0d105634c93e909410e5e34c86db053a18248b18b990a76150c18095f7204642fc67b84a083b7018c1508057035e073c2e8855f007a1a6425e92f909460a7405882650ed6458c2c38ecf0be21b1433f955928c210b401781d303b647041cb41db83b623e4423885d0d1a3f520edc1df03b60e3c1c495e91db5076e0ef8ee1036e076a1cbc8611112225c3468fac839f1b6c01e860f039e09ac33e86770ce219ec12f90050b0e461c29d854301a20c0481184a0839f183c25e86db0ed6161c33c86730cda158c80291870a76150c7ec830122be12820d7c06300ae1b6c150829d007a06bc2e88699039e0e5c13593490b4e0a8471a8899266a23c21cbc057007a0a7436d8063035e073c97c82a10ba2157c34c82650ed6458c2c38ecf0be21b14366867f2ab2074c216802f179614442468b4306fa3764444868525010df66ab884a839f00f42818ccb2a0506be2da860f0956161c0d7876b04d619c41cb9348835f183c2da93272a02113c5fb833b205e4dcc33593ec80c70a842e98057054206bc0318d130cee43e42e7889904d6167caff90f480c706bc97c805706fa018c135867d0cee19c433d825f0db60a8414e803d0b9e16740e782eb02e205a41d285430e3a443c2cf85a706e61f3a0e7c2a10b9e1b6c14e803d0602306c81181cf0d9a0764240854c839f2e648c3853b0b3e1282031c26506fa128c0d7835125f2015c150829d007a11ac2e785890d3222642ce81cf05d614fc0b881690c421e542a18b81171a1384a5a81d3077a017c5cc8651082a01d40fc822300c6169c38e842d18ea160401b8b1b212e1ce46f68df10fe237ba39cc38f2be1160663181df132e264c47c924f133510561b98414839f015c1be82a1053a00f40d792f911320d4436d852b05be0c0460d915f0e721974366854d090214746308c7505ba07e40e785808e7322642e783510b3e26321bec29d007a0df413586712692097c0d7835125f2015c15085cf0b3e169c1b895ad006a1ce48e38d928e731b6c1809023275e14749d882dd268e01ac39c805a86fb0a8414e803d0b9e1a641be86750dd20eac8de81b10b4e1c121bec1af25f2015c36d829d007a0df436686130c0e19445e58dd30aa2146c17581711c961f3e0e98597844601d21bec057035e0d4415085cf0db60df20d7c0570db600f4a8084bd0a06540c5f48bb7035e344ca7e82eb00bd06be02b803d053a0a8453d85ce80af0a8401e8057035e572426c92a325f21c4c3c786d90b2d1e3e57a8339069a472c00c826b013e513c6b285d08b2f185415095c909b20a7401e85b50956161c19c878d069a472c00c865d04d6027c24c919920ea051c18044ab8cf219ec3368563289e09aca7291bc835f0a84255829d035e09ac15080572b461364951825d0b2d1e36308839781a219720d7c2a1095606ba1cac01506ad06be150829d035e13643f3437d9132532c32e41af84ca015c150829d007a418c06181af05d635cc7e28a630ba610a49cd41af80ae) (q (ReplayFast.packedGroup 6 0x1ec174805f01c60e8c39090850e22012c716851d0a360ebca3f83f70dca191411381550e0901ee35c90fb00f60eaa08bc12d025e089c5b486e4819f05bca7e90891d762264240851d0a3643d47f193f9166243e204bc0350042007c150803d012e1364060867527e62ea419b40979ff24a8c3894035804219ac35c8675003e0a8414e803d0276017c17483ab006a310403d80350cea1ae4335813b00be0ba41d582eb202a019c44c8351012e421424090f4812f1b1c361854b1662436a01ac6750d7219ac09d805f05d20eac01a807b931e436a01ac2e90cd61b1433a8067230e173c11091990b3e1f9a010c01f0542008428694b9006a53142e9405784ca365a01ac035004200f414e82a1003e1434a5c915905ee2bd41a492a309b20bd4176861508d6174402b83dd133e17442c4807b1c6a085c6fc8097036e39bc7398e6903f637ec72c81311001025e76b8e0b1dca3b9c7758ee30262547c400407b99a233a464a8cfd1a06341c0ff83f7061631641b340578a1a3ff40929183014e267c24c40358042007c28694b90542174a010c01f007a015c17982f5006a00848078fd3012e141c2a8908508f6120c28e807b251d025e00f8035201e0a8426c803d0542007c01a805700ce008404b82f3053a3fe47e9826b0ce24d24528803126660484079814d275d025e05b80c1017a09949aa8a650ba1008601e82a1003e015c01a806705e651bc010929b210a141c23d84830a3a057403dc0b7017a09945d3867e804300f414e82a1003e015c179803500ce01ec94c92a309b203d45f086cd0246029c01087ca80f74a6426c80b7017a09943ee8ba722c6174487e90cd00f6165c3668253032204942d380a72366126201ac05705e6007c01a85a506a22db40608d68806b0a8401e801f00ae00d42e980cf210900d602b829d054200f400f805b09b24a8c2e98241048a0ba404b826b113219f433890bb27c231f42e786590caa2db4ad68035022e398c3f8409784ca00f400f805b0542136402b8245048202f405b85cf0cb219546cc930903be22645a1949b0b4e063c8684057803e04fc02b816f0a0e1b6c87d871b012e05760ec8122812f00f4620850702de02f41328b731d72120c8424057827e015c00f82a1053a00f48078fd309b24a8c0ae826b0ce24d241878a510062025c1d293af26e600f4150801f00ae403c26c829d027e4a8c0ae826b1fa619c49a48a510062025c1d293af02ca0dcc292415da01e4aa47e980bd04ca2e9c92d81ab1c6904fe00f815d027e05bc28390fb02464a4c0eccc2304d504fe02b801f25320a8495184d902ba04fc14e803d04d61744338899f2691057600f8057027e4a64150829d007a02dc05e8265174e1f748b185870ba2165c984815d253611ec842415d8ba21364951815d02ca05ac1d28119133e174434c8b430932335c10b837c82bb4a8c26c86c90ba20c0481081910b4e057209fc2a100cd015e15085d3003e015c2d28351279e030414e86d9221e4ab409f92b9060106ee40587d7206504fe175812921123b1202bc2a10ba60a7400f8057054200f402d84d921f61b6c0b785070a9a11ec241941102a6120499b917b211241dc2e781d9184627d202dc4370ffd015e150803d003e3fe494d92a3084d007e150829d007a015c17982f505d2016c33a86b90cd61b1c02f813b033e007c09f8bb70692153426c413f8ce62c4a00fc05f0d723f3c26d91b5003e1b1c44c90f5176e0c4467787150a9a326c3888c51027d067e7e79323002a477a09dd20d002a0ef207ed16f09b2568c13540ef842242ea067c51d0a363f8a03dc6990cfe1664991405b80ae0a8414e803d00f6016c135844f04ba03bca6284d9019e1e3a077c07b00b6113c135805705ea0bcc150803d01de136409d858516da03f40478da281fb0a8401e829d00ae0bcc03d805b089e09ac12a825d05ea306c07784d9027616145b684ed015a067c2518225037603f474e41bb98a23a720cfc323094608942da82450caa41444d78b4124ea067c07e886f107a20d441f868f0ab219a20cfcc51033e4a7c35188110e8a21bc0dd883c833f25744b0819f121d04ee33d91630b0e04ec36682530a9a1204965934281df015c17a829d05e6016c135825d183619ec338807b089e0ba4150803d2692033c2e8859f06e20dccad6813b0b0a00c407783b70ea104fe298895281df19c49a4825d0cf608944d785e9243e04fc2a480ef04123c2a13fc91f124a23da104cdd902c703f4628413fa54604fc3e585df18f504fe6368ce91a0e319c6618ca9197233e41048d4f0e1504ee38b92470069033e338934904be16d409f830f08664dcc03880d7275d016e03d805705ea0a8414e803d0162099406792f900b61854a628b6d09b24a8c3c785b5048a1954124813f09560c8c1ed8ed1188e17ac343893b11e21a04351880b0f56114445a8835109e50bc457405b807a0a8402b82f500f6099406782f30ed604ec26c805b0ba243f434c855f0d9a19fc23d854c80b7015c174803d05420bd403d8265019e04ec26c876b22c60a7417992f9183602c411282df0b6a091412086590caa401412492550b0e14ec02d95130cf2158c68b827f1132136429584a308d611647dc848907e62e3401b886f02c622a44748db110b9058e94f86a3101620243948755296e1d4c398857b02c6) (ReplayFast.packedGroup 6 0x1940b48fe30a36007c04b84c504ce19f433893af0e3a150c1b990050b9d019601e801f000e00fc12280650db60bfc68982410a560b7c13682670146562cafb867d0ce219ec0958b670a3a55fc0779027275e04ec0a784a3165a2cfc00881550b6a22649238655011a38e455e408d90de0a340cd81b318ae3232032c6db011900fe01f801f04da001c36d806521c6571c22f947080cb001c00f803d098a174a01fc01f04ce0974338867d04da001c36d803d098a019417e83031b8e3f6c310905f0e3a053ca8185d3298a458c24f85d10b3e00fc067815c807f001c01e9503003e033c01f4065803e001c36d8c65003e09b4935826704ba26bc338867d01de4a1433d80070db600f426282ff0c422e04048871d049e053c10a9503185a55642f7801106ee507ca62810102ba0194998933510c2410471c81211a6105769978c148203007c133867b000e00f413686db05fe2e04338867d0c421c7461685ef029e540c262803f020201960328935209e4104090c273247504064e281211b5e278c8208e390366567c13f8c7f02023172090d0411d6a38e4680884d02423acc1c78cbe824307740d98c5c811b12f49f2403f87d2271400f803d000e131449893d6800f007c8a48006806b1b1c36286b900be4fe44ee4007803e2dac01a8007003e00fc04690f120262eba046c03d29721b5439f82091f3a00f434a86d504ce097c33e85bb02ba18bc17e87ef011a05140908c9c82bb00f434a82670cfa16ec124815d012605547e7932a841300f434a86d504ce19ec33e85bb0c223b345f383b1012636420c7c2090c5d00fe00f803d006a1b5439f8f9d003e00fc003861521a500fe2e6801f04ce001c01a803d003e00fc82384ed0daa186434a85b71f3e128c39f867d04aa02b46e3818f2bf2014413681f5016206f41f483a304a60b0c809821f054a22ec74184310f7e1ebc3d485310de21eec85b84eb055e49fc4b342a5915e20e415d82af0ebe1eb4741421fa576237c46a821f05960a9449342cb883e0ca44b38dd484a7007c13680b1007a1b547cf84a30e7e37fc0ab825311be378c4b3889911aa087c20f83291e490a9615d82af0ec61cb408542539132237c10f83290596259c15285fb17bd087e3418ad5128617ec3e4418f807a1a5436a867b0e7e5564136403f8daa094caf79180806b4e7c003801f007e063c36c8611006a1e3418182fd028a0ba45f3808d043e1972046c08d07d10ba6003818f0db2007c01a82fd0c220c0c0a282dd0c621972067cd39208100d600f826d031e09149358035007e2f9c003801f04ce053c1f44035831e091412086d9007e00d400f803d0d320dcc7f18b6705d209a4067867d05fe13646b1849a85d3063c00f8245007e001c935803d06e20dcc34c82450482099c33e814f27c239046bc418f807e001c00f8267029e2bd42e941218c221b648cc865c8127090412286d902423f8a01fc01f006a00f4ae68266806f020c7cd4035800e1424a5c95c90ba5001e9cf8035031e024c01e86d5003e3e7c24084890e7e09b459f80111fb205741bb85890b6e169c6c8803d003e09b436a873f167e00bc7ce892d08d6089401f82ef000e299c174904f006e0bac0d98c7085d735643588e8c806f36dc77a82731d25001e2ef8f1b1e3236dc66d8ef51d26101c01b8006807f00f400f815d0daa1cfc1368b3f04a608f409581d7005e006c7cf82df1bfe052c01f8c2f257636dc66d95f527b90ba64f089db12160ba42fe82bb17c90ba64f089df13b500fe2ef92bb1ad657d401f425399564602104cc011bfd024e00f818f007a1b5439f803525f2024c1048c9f003e00f436a873f1f3a173486b8d4d04da458c97c81d3012607ec36a873f167e00442e69163077200bc6348a5f1d6a410468087328413099c33d867d0daa1cfc97c86950516364436a873f04ce097c33e8695042a07ec938850f1a4907ee36a8b4b012246020c7c18f006a17420c7c03d0d32063c00f82670cfa03bc0fd84d9254619320fdc0350ba2007c136818f006a007c2e9826704ba00f40fd8371284d07ee133867b017600f434c9405086e4c8c2d9845d2bd608548b192850c79063e00f826d006a174401e8699031e00d400f84d92546174c2af93511f2a4c8c2d392a083b30e14733418f803e063c03980711f8a028c17d418f803e09b40c7825d017600d401e94270ba219ec338843706e24c8c22e85d3240a458c1dd418f803e099a0aed5f71f8a37fa0aac241048a1b647f18377024100d69cf8034827f1a648c585b2819f054c26c93ae806b033c01a850f027d04ee9bb831702763f0c8134035819e090436c801f006a01c47e280a305fd00d600f803504d9053eafc8a508277487c7208be682432d9cabf8d63094100d6067801f048a0904124807516ce00f436c803505fe358c0a793af04cd00d605d80c3019e007c1228241049201d45b39405007a10dc92386d902a6048409d8035029f116c09fc659175500d69d7849b261222647e1830f01fe312c09f803518c504fe431819d114504ee177801f048a00f421b86d9287a55fa090c3bb093e2fa422d814e81ff03fc63e40cfa73e1b6400f90ca812f188440c403587220e4c7804021804200d41c883931db900d6667838d199100866448cd0803f00f4235829d003e008435c86c5006a025c0b780cf1f2e)))) (q (q (ReplayFast.packedGroup 6 0x30f23d2cd7306010e0e3d288dc81df210c471886d01de217209dc92b13fa04ec99487cb070504ee4fe89c50d46202c3de87e10f9204ec1d388a68fc327f435188110de21f94a458f9b12024b8430f92c9108d1f2e2ff94dc8f9322dc8fa88408f871eb442d85fd10991eb630285ff114d1e264dc88cb0f1248fc4604789919e44043ea87e110a63dd444f40839372120c0a789b913fa020cab244839296120c497457ba9a615ec9564763a0c656ea0d7cee1035e32d2358c26b0a1a097c09b804f29a516ae41b8da50d61148629082b70ec514862d587670d8214843c447638b561d8c48d47618e3a161a290c7ad0f861d943e587c90a421d823e5c941128e2e0c4a845218f92148407282b1140d1f2655f9387159103be12b80e501dd1f0627a87c88f7f0efc7d7954a8f63185433d91c923951ebe11292228cd3140c334949e8f532a9457f8959141626f47f58ae28f4b21b412b886d1152238c46388b90d1e1554217957c8f3b072c129478f96162ad45098ae9139625944998fea8f1b1e542a84763946a1d862908a448ebf0994adc47518032349c04f849a8e730ecc19892cc8bbf177c617473387e200bc02a83e700da47f22fbc93109e220342fb47318cd2151a396c33b284d1c76407915c8e371584304957704ce0c4418986711d991c2e01780c48a87015404785428de73e6c377c68911c91ac62b891ea8d5b431ca324669a6260bea32cc65f031d19369608b9e8c8b13c48d6463b8f4a28c2318c28d256a26aa317d26307cd17be344868d13e5165e1628a008b0349648464097812e56ba2bdc03105e5025e47c89332b660b14377403f807e025a2a5c54b0bfe180c525454b930a17ec4c04543a1865282124ce83049114eea5683e68a3b3244712838f2961146e3088519867a4ea2275c25713b1131619591fb189d12ae45588bb202e2352241d23f125111ee352880b1f7649442fd89cc88b3014c19891f2884f1b3494a846287b704dc2ce43af80d22d647ee4385a09a512ca2486f3250d0e0e46288ec86fb117419b436f89ea41321b3c50903e50d3e7148e2f071e325219bc8372bf90bee6e981730aa1087e061821e82bb0cdc17d815c866f3c8c671838b1e4d00fe01f85fb10a90c0e1a795d685f70e441c18ce485eb0b540aa428ba1920a2a179d4d300b201a407942ef856e220a176c07324210bae9738af685d319f483542cb93a229e479e411d8ada347c08e42a5948e0b14504428f83ea047c367428d95aa475c56940cf819e2bca124c2490c02180c4c9428b99d63cc41c48f3684ff33b4795838f1e71094ea1a81f08493268c3028a8684873efc506424189da07cc496423d8d9a151a10fcf712b6d08267998ebf0bae3cf20fdd3cb0bfa180446d41f38d72206a0f0cf3519d20e2479741dd8cf619f4ab088c2837f535c438419b8a3233a209bd1cb1a3e04da0c7c683243905ae89e8c8c82cb181c96a85e682ab51740aa415d99d20e1479741558a3e432479d414f91d2210c46388dd11521f0442e413b9206239c4709319114904de33d811d239504860e6808a823b0ecc5a9411b823617fc2fe85fb132d046e08d89bb0c0a2a8a08dc6010c062672080c8110ed24c7448340cf8a262b9a04bc03f10b5023657c851315d9019648489cd1f6a26fa01fc5ff0c06236a01ec49b073a128200fc60f0b0d001e9cf8007007a007c5dd86db0e36427480f8bba807b007c8a48007003e00f401f8097011a4dfc3dc861721ae3e5413682672aee0c3c33895d117f2046c03240978db2443c12290f1175e04740f9816504320b72046c007007a174c3a0803f0daa35141a8801f0d2a55dc00b8015002210f42e6918b06e20a2c902840d011a05940b5828f047a0bf2046c6950c5e37fc0c782431662538a01fc007007e04dc00f826d000e007c01f95770022040436a9159011a0c0c0b58059002e0bf47ed803d0b6e3e5434a9397002a046c3568bf90b0a57dc58e809718d2487c067409794f235bc4c8408d803e09b401f8101250a001c00f9577002e26bc36a9159007a3e7c25185b71f2a1a549cb8011002a4dfc356863b0276055c0b2809716fa0bbc0888c050b0a023490f8121208238e40d98fec811b271411284a10a2231a40df8a79011a29d209dc01f0daa4602080c007003e00fcabb803d1f2a4dfc2e880150d32576201fc03f0202007c36c82fd0606001c0b282dd043a327a067c0cf0243359c5594101803e099c01f8007003e00f42e985cd0daa18bc17e816b282e57dc14795ad002255da077c61f0ec1024e5618325152900fe1128007003e00f486c826d04ce55dc05880bd0cfa19c433d825d135e00fc36c8241049203bc049814f06de0dc418b80752b222d7c596816502a619040a593af1a3a128c7c780590202264452f8e39032a29da080d2a7020204844df813b1aba1ec45348992827727044d393d9133504867278b011aba29a45534101820204846b3899682430c9c19489928203040454f8121033a39fa090cd6713d504061938329032a078454540938db2024cafb8659180900fe00f800704ce19c433e826d017a02dcabb90d9007a00fc07785cd03f656b2051c32706522a12046c7fb14fd01966ff88230942054c0c7403f8ce219f4ae883710b91001e00f9149273e001c36d801f007e0bf4a0b8c9e807f001c36d803d007e) (q (ReplayFast.packedGroup 6 0x3ac00381012ae616e494f80f71f75040615c82bb121103de2e187c281d713745b1860922c61584a6d82d5054603dc7e9876b029e327c8268c33206e3f940758d3c81ef170c0c840db806e10dc06d800720c62f3c1a184bf01862e9c46140db89ba2d8c16a82a328ba053a04bc6070209020e4d7947c806f00dc478406588a2527451e80f713fd00de06d8083006e025c00381012a2e55cc9db85bd00c9040600385bd0235025e356809711bd03a65ff88aa812f55cc9db86812a2e3eec08088fb12021f6c5ff91a3134100de04b803701b6020c003867d04ba56dc9db85bd0555025e01b80db0106001c33e825d2b6e1ab404b93b724b23eea04bc8ff120248fc0ca885e8107036c01b825d0cf619c426e80970b56181c0b29173010604142de8718812f13746fb80db276e00dc3388677012e181c5fb821d0b2e431c2418fba812f37dc06d93b7012e0aba06dc03704be097406d80070b7241642e19163027619ec12f825d000e41642c386cd0d92458c2e1867d08ce230c10f8265284e0e746a683bb0641036e12f825d05aa1374151916301d2416426a8dc31a7500de478803704d64c5c06d80b112564edc35687610af903be56782491599036e00385b901b6001c2e180ee81b71ae48b188010ed616e434f4037a0c623c406d8037262e001c2dc85bd0e551d8647d87ff1a223d3a395c11b276e55cca8b80648b5737dc08d93b72ae615f6a8b8f9a80cb01947dd42af9bee046cacb42ab82364964a8a959700cb01943514191849a327a06dc8f1006e09ac06d80f10afa4c5c00380c3231616f49db8007055616ac08d93b72b2e56cc12b86a5101620243ae8755055e09dc0de81970322087c92c42aba76e0aac2d5c6a500cb202c35f82b900c90aae08d93b72b2e56cc47c959312661a9440588110e9e1d140ca823115ba06e41558c6e8afb00dc98b85358b72001a290cb05032a273a1c1c073217d0876082849f268d020e16a8da5054606ac0419287029d020e0d582a305aa020c0a7d24d1c9903be4e293b72ae620647dd4083a8c6512c041832b2b01020ea31945f141e5124a2595731ea901767578e3b03623a0201bc69f04d6017407780370a1e020c26984a50e26172c7e885aa810700dc02e82d528ba134c2529038806f03bc02e826b0d3e030c98b821d0db20e0c01b8789029d00de4dc848301064edc01b872a87072fa422a810a843b03bc2e5410b8d725362077c05d04d602c434f810b0ec208740778006843b147c16a84dd138e4a1c0468c270a41042e0619317174e001c1a191630b0e1b14364867f043a3dc486881d1219a40843d2405d84d6502c058869f0f1e4c5c02e92f9018a20dc0d580330b96042c2d583bd2a49042e00392f912561b6c34f86b90c0e215c42c85350742128c08583828493468c4d5410ba76e1a8c40587ab04921f5c2a9810b1d0615f40ca89aa90b3181c2f089af0cb9017698b80070f1e09ac05885030992172c5e48d23207a055c191814f13724edc02e478f8d3e4c5c00388590ec203be2e1813b120e23ac077878e90b34c5c003885d04d6030c1a1821f174e4a242c388590359217634f885d0ec24be40e9485da62e001c13580c306862e9c2c3916303a2216603780730a5246c240cc9050ffe206448147618d721d8242bc67f08824b6485881649087210c84647618c1215843b04855a5f206a2241c92f0906065447c48518ade509a419c6171b4a20cc897955a90673694aa88833109f53dc1eb48479f761a2442b4843a9be22ca41fce0322b637ea39ec73d0cfd20ee30a855f1da2161a419c1f103de185c0178fde9003158476891628ff73ea45c994fa8ab718542ad473d83223dc20e2c73d03891b8e46788cd11a21f1c43345ef9c66441465945eb8ace48922aed49114a652443fd455ba39e174229ad3c70a6915662ff87c88a6b52642f543a784ba4c5a11cca05000d08ae4e292a71f7e24f47cd402ba54e1a0432189c50ab217bc4e089a5133225d44d883a70d1a095c7fb8431083a12cc29a880b10123eb43718c3b0a2a1e5c3de855b0aba08ac11c83d300564aaa2acc643138a4a9c4008833107625cc4bb855912dd20ee7fb87c71022204c4d9899b0de21f4425981329067269c3e3897090031a24a6e45598ab220022f7c2b90bdd208e4118a8d0c0a26a2411c5ff0bfa264a2f7c5ef2119206e91493988bdf17bc7dd48198f8e2402400c61f074e107461c47ff857223ca3fdc231130d1fdea8285d08fe31a043fb47ef832a063a01bc037032a3f523e3cff70f8e4b823f3c2a32b8d1f56a0181aa8f9743dc3e587d48f5306f46c342c5858a49a23adc15b0eb5165e4fe85970f6e095c3d447b7a32a275c3db8a008f534c3c3d487e7095a28ec37a8ae08fcf1a8c404875504ee067452491cd12a91ea651f86f515dd165e8ca89fd0b2e1ea44eb87b7921a542c4fd47a98f5212b43db47a98d461ea43dbc2c514751ea640587bd22820b1448b45978b2e28fa074c30322c5020e42e80e9032a020a3c4c7891196065442984ad10a11cae47f892f211908768d081ad043a1e92085ce83116103a648395930f510176340805d10aa03a442c8847086a095c93040e991fa26b408587b720f5017602e868111fe564c45f952f11ae21a446c883b021e156421a80e90e551f864018e348f971d5489147c98462) (ReplayFast.packedGroup 6 0xae03286a124361a84015916300ca403c03d939f023a036c2ad407b8056458c032900f0d42036c2ad807b0946059426e40db8cf6158c2b2915280f700ac8b18065201e161c36486cd00f6063c98e880b0e9e1d7495386bf04aa271426e816f2302099406d86ab024613f401d80e113420644a108aae832308c4ab781e4831f2714846818f290d01ee0159163138a019494f900f04d61a8c40587ab00f6036a0c7c2b92a6627243e3897880f702c4741402b80ca1a8490d806500564e7c80786a10b06156c03d811da4e655d4045c8e524ae537a03dc6a10056096c032826b256e02dc9cf85830ab6403c03d95170d3a128c05883230d02182408581db00e601c404582d91e060a6c247818f023a2a8444088731092483c15c950c823b0adc0c8811d034215240ab91371d0e216a0c8c6810d761eb4907884d2a1a216a0c7c4a31046571408e818f0322055c2a481a1a54e210a0c8d1371cee0b9a0c7c87d1542537a08ec6810ede495c3c2407b80564e7c03d818f067e047493a813a823b0c8c032802b04b609ac058939f16d61aa440587ab201e01ec08e844d085a09342c1867f05121f8208ec6a910221bc440587e90c7618c456a407b80564e7c350811d0ba100ae032900f0106001c1a3833f066a472c13580b7174e48bc0418065201e00ac251807b02cb4a6c04dd579284a22cc3e388ea80f700ac2518083000e0d1c0328335239609ac05b8ba7067e1a8494f900f0d7218241cd9337094a4eb4a1285590c3a2ef40ed93df00e23ba2015c0650106001c1a38335239609ac0589577067e4a7c191900f0d46202c3d5809b138a036c22892a7210a4acc03d802a81b74a7c1468ad50f9226aa015c065201e020c0038347066a472c135809b01620cfc16f832301ea00ac2c2933680574a7c01591e1045501ee03d911300bd026e0328007066a55dc1a391cb04d602dc5d3833f0c122d8c4018e35250a076a041c0650d424c5c26e82a30cee1c6a032c0830b7201949cf86a1010616d404d8df7265a036c8b18af50321036e032809b010616d406d8323273e37dc354880b0f5605940588ad10c8a423206dc32300ca4e7c04185b5049a1a842af869b0136096c35c8c1f085a1aa440588150f561ddc10e8645034211241a683db034a38d423f94230586036a10ec60909aa33fc97f41a18d52202c3d58df70c8a423422488228107020c032939f1bee026c0d091630b8649cc47286890c8a3eea0d0c08300ca4e7c6fb809b067e0684472957324fa537a0d0c06501360684041834704b61ae42b0951725f22f120d0c083067e01949cf809b023a08720c8d573138a423208ec5610c12170c1cf824d1c6a3c0c5da81a12aa9020e04d932d010503f6662865c81071a8404180fd15ea458c08e86730cda19e4a77856300ca4e7c6fb809b03224ecc0bb84d9278a3484354944f1c0e20541438e790eee20fa07ec08322c601949cf809b0439020e041809b00ca4e7c12d86a1031e2dac13592f90ed620dc01981d3018a02940c891c501fa1b5c282824283234cb46fb86a109aa4d143898d1302ee4f140c88e791c0d090e1a6860f0a861efc1f6421d9bee55cc93e908c832305dc9e28dfb192a06dc8a5418f8d421742041c065273e026c350932d22e6174430485610d7220046d2869d176a020c26a8e3482cb019408dd39f2a4d04169e28c86813701949cf8df72b92096c082927d0236026c34d855f0b0e16e436286c90d9a426c9ad8731251a160204dc065273e046cae4810524fa37dc340809b2a064f1492c8fbb0f0a211c344876f226e293a04dc06504b64e7c08d826b018602ecae486a1020a49f46fb9345174e161c08e86c90d9a3eec92c84c901363fea08ec5870c1e174208dc06506860cecae486a1020a4e7c12d811b0d36157c2da824d077a442cadc9172823701941a1833b020a57249cf825b02361a7421b811d094605949ba813a82cb160c84d413b80be2b5c885411d80ca1a741a195c9020a49f49cf8df704b6047425e8ff50e26160cadc411da4b21bca08dd34524fa37dc08d86a5101a21e208dd3c324fa37dc846410580ca1ae412d84970d420194ae486b90ac2458c30483430ba203de9cf825b16d609ac5fb845f2b7205dc9e286cf0512196c64340eb93ee2b543e38ad2813749646c191aa80cb1a8401b95c900ca001c2dc85c3067e4a7c2ad91630ce65314352880b0d02040493987852b1a362c43287c7127d019635080372b9213748b18323067e01944fb89e3096a458435440658d4200dcae484dd22c60cfc1918065023a1ec42b086b90baa1a34352880b1022202440a87ab0fca1d543bb80f701d6026c25a8991143e53c453640eba09a03aa04dd5c901ee11ac27f844908a210b43328667013619fc34c855b0c86041413b819d149e29b44e14105941e27440ce85930b2a09e4106835d0c4a1c9207bd44b01b501969db86a5101620543ae87ab0eee1a841c288ad01b603ac27f806481d72424536891c81b726ac5368a36806f00dc06d80eb02021ab407b8105000e13b4ab991a506461d8c84f9548820b3eec32f868d031e06544bc40f78d5a23fcac9824281d71ab407592592b2656bcad995730d1a1a9440a877710121d5440587d71bee540c191857f2b6206c49b540eb9bee1ab47dd865f0d1a27c44ec8911141a0af44bc40db81b6))) (q (ReplayFast.packedGroup 6 0xc84075860111550c862709357273e471c10d903506420ad600780171a1d03ae0518123273e001c0e184e126ae091436c8613008e496407581c903961b9c32e862b06420b7415a8fba86431e541eb882927390ad616e86a510161a04135846504aa12fc7a788e50aaa10d43a54123838612ac023d39f2b3a22ac0518007273e1a840238a0503861a9440587d7267222eca1688ea808f001c9cf80a30056070c023812306422bf416e86810d4a0ad440593a3126d0b7694f8763276d0ad634086a5101605a6a7f88448247028c0e1804701d34e7c437868d0245011e36d800709c2011c28184c90f1a52ba023d357000e471c10d939f0b7a4a7c0de84e1048a011c0b482dd05860514034815307ae152413584a304aa1a8c074880b128603943ae82b4838700ac46f4171802a02dc6874169a6721ae430686db000e03340f883010bc617840b48171038633ec66683a0808f4d5c02391c725f240d2190c6b90c1a2fd2023c50702de184c9ce91e3008e2cc48e342af8cb23eea051d39f0d420abc05184ab254e00ac3568681137e4c34354880d29c1028e35080a30056237c42f832110161f5c81988bb065622aa19acff713ed0c867fb886e85d70cac1938a6a855f001cac38036814708e401b40938146024a155c6810f0902be19d86b9015e5532144c06d18264cf213cccbb25a218749c441a1805e0682130c8c9095e2262124c6810d4a17dc7dd424380e64022115ce330bde328a10ec6792a364fca109c96705d50796285800d017e534a0e0c2611f19063634d90211c8a074c0e88f8729de063403991d32846124499e418fa562017a0b2c39f0a8d03ae36c824509c24d5c0e48b9119f601a475e40af8396367486f8b2e813751244e8835f141d022e7788ef50712334a03dc20b231d019636b90372a3100ae350802b00f6403c3dc80db24361c5c0458007273e16e49b788f520b20e7c132929b015e026c03240e189662352032c02b00f6036c045939f0f721c5c003905926de23d413280af0d4216e494f921b073e4a6c80786a510161eac058833f064601949538450815f2d8ca3d408b805601ec06d8717201e1a84070825b16d64adc05780eb0946022c2dc869b16e60d4c6e1867516660c4407b408b8d4200ac03d80e1015e486c807808a81ef1a7433f849d0506017a045c88511de22ac15b85fd011503ae01580e104b609ac058807b01b61c5c350921b0f72403c07580af84b64adc06d871724361ee42868053294a156c3e995c1169a04941078251186201a405740eb8d522044378832301d62b5451b8a8f0bfa4b3c11b841b0c9629ac30e85b920b236740b240eb8d52202c3d5925708a10386015807b01b61c5c35087b9201e0e9c82c932d00f600ac26e85dd037a403c30b86a910161d743d5935926b901ee35080e104b600ac33d8717060601ec2e180070fcd0386015807b04d603dc2da86a1031e57242e181c12a3a137441b80c5014a03ac03d80f701c1070603d818f0b86572407b86b91a2644a4070418f805601ec13580f70b6a185c0c7951d09ba094c78182131b4a159460b85c308be115c22e927503ca0874946869d213637140e0421d84d6117422f8713221e196c71a4213834230820f2cbf70dae031c3c681f6831f00ac03d826b22c6170c0c7876a832328dc56786f513ed03de2e1800681c300ac135807b0b6a185c35080e12a3a03dc97c954f184206842e181e50e2e19cc6898177278a13640c841e587ba07948b78177278a06420f2c6d71a26070680580c70cb90686427825281ef137403d802b0c2e5724a82947108ba160c38980f681c300ac135807b0b6a185c35091630b8603848b7818f25f205dc9e2954f032337ec70181b31929063e8b180330c2e57243ce872c81c301ec2e191630d7200ac135861717ee344c3b5407b805601ec38b86730d4251c48b1867b0cda157c2b2826b01c220cca62939f00ca063c25986e2831f00ac03d947122c61c5c2af86a10ce619ec336856501c24e7c032929f0c2e1a9440587ab26b1038630b954f04d61f9c41980e10536027c062802f226255420b2ca3715a62b3c56a8237294d01ee015807b000e541419f939f0b724a7c091d5731156211447782bb268103ae25191c51b8501ee350802b22e600cc30b807b0ce619ec336855f174e15842b287f7013e1374aa7883305360386591908305c2020e109825080f71a8401591730066185c03d85b901065724396830308ae094c0e5818709ba49d460f805f018e2c8c1eb9072810745ccae387e725f21dac34d883b0d7244d45f1805f0502420c06382e080f700ac3509173006617443fb839f07361f9c97c80c5013e524ca8b86a100561fdc3f39173006603142e8855b07364be41cf809f29264d14352880b0f5602c419195731c7d01960758ace80570194807802b0abe16d403d825b273e2dac34d826b01c2458c2c385b90be21b1430a932d0d52202c3d58083246a047627e88aa81c3019480780e1023a0cfc996411d80ca01ec12d826b016e4adc015869b273e157c80785b92b724aa4375813a81c30c8c032807b04b609ac05b80b1005616d49cf824d256e403c45d8abb085a307c09d83ab0dd6433c0d2870481072b54ae2908d0d52202c3a78ad3146e26ac54781c117460f3c967407b805601ec8b1853509b901ee01585350105) (q (ReplayFast.packedGroup 6 0xcc42b692cc84731ae400380b7017a064c29187392aed084e28680c12a51038607088ba83ff35147c890e900be51fc25041e3800e0dfc269871300a6075c07a819319ba451c6b6410d85ee300a077c0650a1a001c35080ef0db640fc0b78239098656849db86a31016217c3eb941311d503be03280072b0e07fc42f810d101603bc56a821315ed03be086880b01de159c301860b10221bc43a787d700ca14341189033032a50ac19183f10c3a00ec0f185e881df180c3eb8573253e03bc8d1953323122bca0ffc10d1012202c03280070482128c0ff833d1a6d07fe35094572af21a3412b92f503fe1114562424180ca001cac3810d101607fc12092f510bd090627b8ac50bf226da109c4f725e907fe3eb89ab28262b4a086c6a90d4a1a3408641938c3214345b694a483230e7c62941599f9e207471b413f8d42226a086ca092af212dc25689e3167a27fa073c6030fdd019607395c300ca1a0c08681590d1a1a9440588150eba1ddc0c885fb027e1e120c8c9670561056607395c3021a019426e85d50d06285448885fb046e039427a86c1021e1fc417382e317ca3eec1578765041a056409883fb0cc606540c99304821b019407389d90d1a043209fc36f2219043652a891d0bf65692032c03701ce137435c83c100ca075c689813f1c8206f42de88992b8606440ff84b70d52361c08641ffab860a9450493c50ee10646ae1891d148e13ac1c28f72827f039cae1929f0d4a202c07384dd0d7200dc0328d13042606440ff88150eee20243aa80e7027e09045078fef12bd0906404875527d504fe09f8af283ff20543bb880b0f7a1eac39481d7141224440ad82e505ce445c0ff89ff167a512cabc80e505924abc5cb9167173a14545c34191806e039c3418a4f123a291c2aa89d90f7a4a7c9c39145147a10c459e8190827f0a94891410dab5220543bb88130fa2202c3948a09122212dc0ad943f01ca4cec85282e7021a145428b82c7046a47da032c0650b7a039c6fb813f253e1a9440a877710221f9440587d70c86039c26e85d52b5209041249251136e270c484819d24f6056c9ca877105ce1014166820d046a2c62124ca4f2346262209fc0e7006e0f3c26e406581ce137401b82131c82085c032813f1bee06f412495a90d4a202c3ae8f6d048349444bc413f81ce37dc0738915131209241e340659c824d1c2b3862b0c161ae428286d70c5a19740e68fe504960194007801304ba478c679813f2625084e2b986a10b9d04062aa924081cf567415386830d4a202c07385f52b520902073c6a510160a9c07388eb006e14240038b3d0f7a3f5cad482131f6a2112073c6a510221f9440582a70202001c073896314222b1416e8fb516190b768e3861d0b7a49ec58340e781ce1af435f82dc86d70dac17442dd8d061a944058241a7422112073c2a701ce125c2fd88ee81cf1a941538101000e1b648e385bd048218747dd88110fca0b74073957924f6239216ec9f724f62b3a073c80b0d06039c43742a7806e040430c85052bca17d436d8f7d236a186428280070d4a202c3f4925306460b741f3864507463eec11382a71735040622682490202491442f42498cbe1a344bc8a0912221ffc30184fb0fdd04062268249020211ec352880b2b520aaa124c483089a001c01b8b3d2a2a142436c939b1fae56a4124948a8907040424144979f76557c4a194e9159511ee35d847a8907113449d848281d3180c07444838d4a202c35086831f7649444d5945701ce25e2226c007006e1b6c81f844d091e5674241448f8a0a0cf48d584c91ff6424c2a8948120be0fa2241c1010aae17d43528f831f76202c24184ff0fae504c4d5444d806e40fc47543cf8a0a348a1e3c6031f750b7636d8f7f1ff509262fa876c83871ea47204037838600dc15b82dd006d06860d09132821f1a043c2876e806f22ac2269259006e09242268601079e123c1918047278a05dc12d8681108a1b04846872f0946545413584370162544c230810f0d8e00ec1e683c72136345c3cc448f8c0200dc226824904b63eec84686892a2a018c472444d889a1404422444d849218041e783230899120e0ca8908889b540c15ecfbb05671a2c46442498566180434082490cc255cc1e7878106561eec4a18df515a50ace27980470c021a0415783cf1f761b043b4857706560bac33186890eca1bc44a18a37159e039415e85bd056626ac56a81bd0c8d11262b38a1c87b7180419583ce806f00dc15b803705bb011cadf403785ba0f6c4f8868d0d4a202c40a875d0eee27c402384dd0d4200da1edc2dd008e28a216ec2dd0a020f6c02384dd0d42244434686a5101620543ae8777006f00dc306922c85bb18041e7832b064e3efc4fb89e305ba3eea1edc04707b6140448e43db8c023efc02389d8879f1a04254865f1b1d0e9e25b87cc870b03947f3435f886a351a192c8a111620c94447435d816208021a9c25b2b9d0d3600a9556838315ac0e0431d8cf20c721a3c43929a102d635c8fcf1572017c20791970d861b1c0a980b486431ae476641698ad6543a091d4cd171103aea9c829a81d3065415740a38c024efa023c007008e561c0914047808e001c9cf802b0d02496405180e905ba1a9440580eb156e24dca2993a081d700ac074939f000e0b7435288df10161a04300816881d303a4051c0a30386) (ReplayFast.packedGroup 6 0x2f600380bd01fb11540038730815b001c15186b3013609942db86931b2e20dc2dd8007015a46fc07e8b430b4e0dd471a812180e611d207ed1bf02ee2744a238a6712420b547108e5910e23c9c6749217036e0c0a056c5b70d2602b46cb88371f563edc5a140ada5f216ec00389d105aa02b428281f31f4609344c881d329f612b45a48d53034e0172056c5bb000e511c4388a6713a220dc97c91c1015a1b3c2f88f93046e2252056d1c114ce1a4c3668fab0cfe159c57e81a11f2608bc4c8409b800e02b416a805f0746038c04d8720817b511c23d40ad800e0a8c09086d1015a02f4975929901824bdc28590630af502f600382a30d6a001c07e80ad11320a8c09080bd02ba40ac98f851f05aa5174145415d84ca030c1af8d1506aa1abc40740fd800e0a8c09086d1015a140c2658730815b02b48df84d1000e0bd2056c0bd024202b400382a325d60d4444c86b522f6141c97586d1000e0d7c12f826505e62d0a056c47f089e226400382a3024202f40ae84d1237e001c0bb86d125f209ac0d584970c224b9407e80ad16860f8c6a18ea5072e20b20aec00705461ad444c8121017a001c689835102b911fe44c800708fe46fc26882f4892f13448df835105aa51740cd447f800e0a8c05e81e106a21ad40aec15d181655741bd444f800e0a8c35a80070546226405e833704ca0d7a1cace7107290fc6298888c872b396c67581b31d350c0e2bc8f92859704a41f8812683c31b4c7be41db801a0e520b1c09104a104862e680bd800e0a8c2e0800705461ad409080bd000e0a8ca5e81630ac218245b18bd9237e078407785dd0392076c03682511c69058e0b18121297a001c15181e12946416c8df8bc3059507860b18121017a001c12694bd000e0a8c8bf8bd904d646fc8cf8e3482c70484a5e80bd000e0a8c01982650d5e1acc8ac8b728243001c15186b5017a001c15181e10ac218245b181210d5e1acc8718303089e09ac23f80cd03ea470c81b825102c601a45c2447f9b462f8c684430388be3b42090c007049a07845b18561017a0a8c35786b30606129c0908383a37e38d2090c6090ac209ac33e825d06420484257838286070c0c1a495b904d5078605e931f000e125c23f86172426416c97c9133006250cc0f042cb85aa18dc165447f800e02f424b84a9049a4c7c0f0c47f05aa4c94a2e81e089530c0c13544a78066129a24bc007017a0a8c3598033000e0a8c24b84a78d5e160caac449788be579a179cc0b06f60de42a3807100220bcc94140bd800e0a8c35a80bc82bb0b540ae435f96861abc2ec40bd817a125c1af415da8ba057223fc63705aa29e44e88ed91cba06dc676435f800e0a8c2e086b322c609ac33d919f0b0e1b3430a835f094e46fc23f44a78a8e302c5a1435f8c6e0b5453c89d1264a3cf205ec007054609948b1835f018202dc05e86af0d6a17043ee85d91686264453c824d0c6e0b544e88f3d1db208bc253435f800e0a8c35a800705461acc255916304ca001c15186af0b82176431b8b4314f20d7ca388405237e06ac6868e7b03663aaa1afc5c1000e0d7c6d291bf035612a21afd163210e39c41af44af8c2a3dea255c00705461b4c2e091630cd220dc6d28379168612ac30b8f7d034112ae00382a30da612b435784aa895b417ca7d940a89572644003824d14f218dc41b8fab29de0b544e88d531d8112a61268e3486bf224c448888b112a0d7c443447b9062039423d44978fb211a2241c387199d058e003955103ea058c11281bd105a1bdc417447f8bbe31ec683447b90c22234438875b106111962328419083626d2232c99513390b1e33782c6889b114c6d483a08893104c26f40fd86f6312407e444582b64742001c0031bae000c6a08d84880b185c92543f1828205ea175c69d05d50b3628284c92356123c6e982cd0a510f3e2869064878f444437442418d3609021c2c25b100a11fc24883a086df1a0c9c641238246186a17cc06f01b10bde28f90c90bbe39d2175c2631abd0b7633980c71f9e47bc90a42cd8c1601b41d89176858f19e433e8eb685632ca41aa8464854f397c730838923a90a4e17592e884af36f4129424baa8a2a0a120d23d013e0a4a04bd3470e32025a11cc77b2991084e35c844883ff1ae4a5441e5809a07920f1c6b914e64d1a0cfc051068247ca0c9c0b72ba505860de87ea82b3196c6a24137808e137403286a1026e124c1d982a32aed04de350804705461374032931704da02f409b410d87660062077c0530c161434ae087d3180604940e580a11ffa42ac1f8404780ca03d4077810d02de011c003852b0c860dfc16f83c11a261c4426d804b022e058439d842a821b001c032958701c2001c032958701de1a840328573008e1b64003850d03e652e433b86110a1a0f04321837f04d602f4389871102b2134c1cf870f08d61c3497e830707ee52ac08c909100961e8c21240ef808e001c03286a101de084c0be8193021a12940f141938d420194077817d000e084c0cf81930949067e00381e30327064c0cf82f92949067e02986190a1a35147c88beb220e017c0c8819e8327014c2868c03024a02dc05e80a703fe1b0c0c99577002e574a0ffc6190a1a35145f581ff21d20faa0f1c17d000e084c0f1417d80a6186436d8f7d02de2d340be410d800e090428681f304720434abb42418766))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc44e83cd1ab203041eb405988ba3a34749844308d601641bf839d1d1e0c1c1c08caf00460d9ca14438188ba3a341ce8e8f06fe01dc1e483cd07860f2c6ac879507ae380407a81151bbe32bc096808908d62f6c011942927061bfc39b815f0a623a5ca428dad08e60adc7c5405988ba3a34749844300b23a3c38c8caf1d220e3c011942907860c241b3405988ba3a3422d8e93070201621b3d0dd0df5016603b8bdd110e135c2ef83cd1ab200bca1d805886bf0c241964353871641e49b0433f800e423a189cbdd06260c54402407b8066411403d433988d62f74859830f1d22439474742a987f60fe474c934d1d2d01de03b82a8863b11c4000429989020c7474741178a663064a47410387ea3a4203bc29900da01ac19f8caf003a0a640818e93291e1bec85383531d1a0ce403b806922a2045c0204353995e0074081948f0df6429c7498069079a2cac8a88116867f38046b18c9e86730f041e28109a7be3a42083d3610df61df437c9049003a0fdc1e68b5d16fe2ce48a884252992041c08485ff25390c762358485000236b2168c39d090e11f4a76429985323a5c749853106390a6674b829905a2356218ece010122327a168ccaf1d260fe4081807700da0b443d1842307820f141e68e91217e3a32168c1030dfa4d82154cd590533023c64f418981f2377a081ce9302063a5409cc393195d045e09c8d948207368403681030b3e045a081cda11d2601dc0368bdd03123a5c1038e8d08661d24444846b091236b409e82991d0a023c0488d591c0214c40818d95006656b2081c103169e1fb214cc225193d081e0ac8e9283133a4c6d091af1d1a05661c78cae827303d407c8bef1bbd01f603e8e30822f32bc7498da1071e10cc74640f38b7e001a077d4f502b2529203dd3670531009e35c80ef224200d433b86730cd619d41e0861703ae0c7419c93d50dd21c1407981f70dc2031c01385e31f621c44138813900f503ce35c91210e0a07a40d883aa81df19cc83886b9006a185c0eb81f518220b840c48ab900be031c02480990dd2012c06d82c30b16060c15482d10bae081c3a340db822e136a01ac05301de300ca7c80a101b635141e7903100e200d206dc6c3067e03bc60194f90142036ca52809b01e50cfe286943b240503be07780db2b8103be2e0920281b7036c2e2800681b7014c90186172aa21f4c06d8587041e0cfc00380ef04a22fec7fe42bf82b60afc3bb872f05ce1ebc7694321a1aa001a18ec5870d8a19fa181d287026e518a17bcef91de211b477b42f58d1e285a179c8ab11de107446a42c59d463a92147c73520da2fcc235851e8517001c16a42898bfe4b2213fc29f00b909ee2838d2284bf3a9ca068393070e328a075c66d0cf603ac52d425d800e0a8a118c2071b91085e3648c4c84130d4c135411b806244ca04bc0c1012e046c0f741fb8ca63f820f7c04709b9078e96e8c1c812f07bc0f185bd012e159c34d86b92085025e34d862b086e025c2b386b91b3a0794a9141ef808e2f520f3ccd903a3337c2718c7e835744fc57241a38a0e151a0cdc6830c0a1f5c3a7878520660f440f3415d8c2a473a0aac2d500bd048e26487a081fb0db434c91bc817b0fd41e187f8816741748248477080651445d640ad815a02cc424409b80de026a059c237045e216a056c2312131026e034825080bb001c15186b5000e017433b826b05aa017c1d193bd0dca038c390871308e2512202ec0070546026c2db80070546017405686b5297902b6056805d04d6097c00382a30d661ad405e85a501661b3c1f294d2817b001c056826b05461ad444c827b28ba4c940cd405d800e0a8c35a800700ba02f415186b3013602b42dd827b01fa001c2138b450a3e517486485df1e6d03f600391bf02a9017605e80ad295e19f400382a30d66026c2db85bb0d2601742d390bb169253ec1a88b4301f9020e89981f1011e020a02ec007054602f405694af0cf619f4359809b0b6e16ec349827b024622640ae94ef0346001ca5786cf0a0a0d44a2e824d01fe2d0c38c859f04fe329402e85d711d505760ae81a38d9a1cc20aec6cf0642141438c9570824752bc12e85b70b761a4c00381e106a203f433d8b430b3e1cc436685eb2266048c2a48449262648ac1ba41239692058c3d940fd94ce21c48e0889503f621841628830817b09ac056c00705461ad400382a3013602b406082650d2616dc3598d97017a03f464080fd018216dc1c180c10d26365c2838b4329d6151a07ec5b70182001c07e82171bf2169c2cd8123237e274416a8ed71cb206dc67441238d2619fc0608d9717b2048c28394fb0a8e046418e83e88247141c2dd928b0a8e0464a4b81ef024503f671a80c1264902f605680c1000e0a8c04d869304ca16dc6cb85bb0242376c5a180ad0136001c6cc82a30d6616ec1268d450242030413280bd042e447c6fc81a3051e507400b914313a20b5436683b90aa246fc1048a7c817b1a4c33f80070242376c1269219008a01a4729828926d227442928394815b001c15186b5000e0a8c04d82650d261acc05690630186462c33f80bd01fa1a4c83180c32316001c2dd867f291a115c5e3815d08722d0c01085a706ea1cf407f80730356558c1b381d0835706c417b415da7f62d0c2d390d081fb001c151809b04ca1acc056869320c6030c8c580fd0cfd) (ReplayFast.packedGroup 6 0x2cc00240299d26016474a80391d1a00cc00280291f4a36b4059ccaf06fe02cc0acc39b1d1d02ce042813d1f8202cc8cd411f8052248c0c48838822f1e8c083c6fd008b45a4718403980b23a5474980451d2e14b41fc80391c0232bca148d2b0e0203d43d380f90ff100e603b8159008a3a5c02c8e951d2600e46d68e3d1f7a1bfc064d429195d00e603b81430071011603b80451c02051c7498039995e00e40ba40458646016400280451b5a05441d0840f1f8d0116657812f1d26016474a8533011200141bf8077004650a408b86ff0e020b7c39b87a71f1203d407c87f908560fec11b8e99008a3a1202cce9300b232bc0df8e8d1c020224002837f28521c043d3811f01f2032474b853122e9032614c80c9072903e603b83c1079a0f5c6ac40c9805220dc74694290df24124002829909a6032459c8e8f0b7e2d92064c12f1d1a128c00280c901f205e46ac40f9853250a438087a70df6429c04484a306fe041c07c8e8f1bbe103c0a6852682f300a441b802f2bbd0326a1486fb0efa1be482e8023000a0dfc01480b100ee2f6c41a883916ba356401783d7018a0f0404a80c90d2205e47f4411f837e3a34a1487010f4e1bfc39b86f920ba3804044800506fe00a4058807717ba03d45ae8d59022a047c6ef812d02be14c474b8299290a134c6d6820717e608b445b93b51fd106fe1cf800480b33a4c002805902270e7c7464059995e01dc04294290df2417401c811302ea3a5c0a18141028a0fe46d68ddf1d161d0c1678806807303d408c8274800b00a403b80051d1a00e465780591c0213442358e9328521be4824905d16723a3c2448dad17e605666ef8111166d016602c8159000e06fc41841798ef20c241d6832f065a1b7c2ab84311d0609648084159995e05e40028e8d01ea3a4c0ac827596ba35620acc15901ea055c03b8bdd022a047c6ef8207025a29fc116c08900ee32bc011942927061be437f82df0e6e057c20b875303f208b41288e84840f34741ac4179807200a426c4059800a081c74640399d2a00a49518e95005246fc01c86a11d2a0014746807708d63e7c36a8e93071a32bca1486f90dfe412482e879f167212ec7478533092a38046d6814717e605e40888dde807332bc74b8e95007214b474940399d2a001474683911119001601c8029000a46fc74a403980521344002c029007200141a884d90b82177c7494005995e3a4c01c80b91d1e0e240028e0105320fc474b400581723a3c235858d1f7a02141c483f704ea00cc0148005018a1e2c08c870126c2356201cc46b01723a3c03b8e95195e0e2c18683c106723ef474983f7067e0214700800521221e2c3d1870108464d842968d591d2e04640a3800702f100161e080b91d1e00cc014807727260d84748800517c600e46ac86fb00b2429c6ef804117e603d47d28dac867f0fdc1c58b3b0f46424437e8361000a523a186c0b91d1e0e2c014807726aa0c447488353272635643c387951722045439b8e0101ea377c0968b271d2509d605c8029014a027c13a830d1d2a127434a92a286731634749430d84ea00a40ed84d917ba1a542c1935084eb00a404f8dad01723a3c13a84d11d2909d62388a71071632ba05cc033017104e61879576817b1c24040850d078201dc5ee8e3126da06dc0688d591d0a3a645f182751eba07e418640b9861e577a02cc111000e46ea014ce9300b23a5405c81390052223203dc46b08de0dd42078e96805300a474780bd061e3a4c65780591d2a02e403d8dad027201dc299852d1c023a5c207814706ea11ac1e18ddf17e63ef437f93611ab204640ba40bd995e3a4c02c8e95017200a4747807b1b5a04e42218e8d28521be482e80bd0a660ee4700846b079502f6a1487010f4e1bfc3cf84b9017a11ac1c1407b80b23a54749813900b23a5474980b900523a3c7e48e970a5a2232014c0b900b23a54749844300ee0e1c1af846b079e0e04299852d1c023a5c0a3833f0c4232bc6ac81750052007407a8e8d067201ec64f43cf86be11ac02c8e951d2636b418eccaf0b1a0c747de8e0107972fcc1e4cb811bbd0f0e08891908703016474a8e93070e02e4446435f80b23a54749838701720e5c53840b980b23a5474980b906be3a341e18e8f072e0e021e1ccaf28521c043d383b9017a3a449e3849f0b3e0f0474c83fb0ff10e0602c835f1d1a02e41bf8e951d26110c1c08e8f195e50a437f879f09720ee6299852d1c023a5c1dbc40f0f890e061af805906b60e821afc0b906fe016474a8e9308860cf4199839b195e3a3c11c8d590f2a38042998397117908e69b087010f4e08e423684711d2e36b48308e0116760f149d88e9084734d8437f879f06a612e4748852d017f4ec474b40b986fe016474a8e93088611ac59e835f1d1e08e405f80b9258a0ccc657858d0f3e12e42998e010f2a35641a983811d2108e602c835f1d1e11ac1bf8e951d26110c03b8caf0b1a1e7c25c85330a5a380474b814702e900a659c8029079a08e21afcb3d06fe3a4c2218077073632bc74692c5004650a424f83d70df63a446b3877d06bd0e5e23684711d2e0e56a428dac87030edc1de93b100e251ac817849880b33a4c221845d1d1a0e0402c83c1195e056401194290df61df4a64839d1d1d0e0e38c8e9087033a4c22e8e8d06cf056444c405980b211747468e9300ee)) (q (ReplayFast.packedGroup 6 0x32c08188ee82130f0401b41038b86040c46f410785465622081c10309461aa440587bd020e00dc08184a30d52202c3de8107012e239445595092441041e25f912d07463da4464410389922352065c4c90196235207cd587006d03d69cf80468197032c25188e52002202c3eb802b11be17ec87b83230bf61a0494c93ff1089032e06585b9094603d434586a310161ef426484bf11be17ec07c833d0c16432421a938709ce211207cc6a310261f4440886f10c8622ac17984f9259e346409940f5897e2322065c4bf1192128c34586a310221bc406580f901ea128c45583d511d62394144833d0c9a186442f40f5819603d207cc68b0d462044378864901eb23ac30f88e48197128c34586a3101a190c34085b9279a237c0f7939f04b62e9444292bd108903267a09426817f00ac2e088f0817b02f41ff84071ea502f67a884011eb502e6aea8cd281670d2419e85ce814321fc643409583663942047c08f1bd101f652b8af902b625a203dc4c9295e030c10f80172bbd01e62fd88de80ef33840da8ed480b34dc467040458faa0012020c031102d00e62828507006d00a6591829a80471a2417a401d88261902004c391010240a4011400584da0014004803900523a340208e8f003a36b404f8e9301f2011465780590e163562022c5032a061184830854902a2403200ece93195e01140508ddf00823a3c0148e8d17ba0074a1483fb0df23a6482e85a908d62fca022c0291d1a00e474a8045072232ba022c0451bbe01e46578e0100523a3401c8009000a14ac03b80230dfe1cdc65e8d59005e0f5c06283470696099a03cc0291d1a0024002807717ba01ec74b85411d2603e4657805900f2356203dc0451bbe00e474a8e3d1f7a1bfc65780291d1a50a47494079a0363df41eb40459702011401c85490009011600491908047008ca4740419d2600a474683f7003a32ba014ce9300823a3c01c8e95001201dc1c380290f461bf403c8e91008a35649b08cae808b0f741eb402980823a3c022807d00723a541c383f7001200142958caf010a00a403d84231ab23a441e093610dfe1e7c01b84bb08da02fa03ec009106d01ee002852b010a00a40c4842280f300e474a8387212202cc9c940458072002403b8045002a0c441a38e91172235641e28059195d01162218e8f00723a541c38045195e021408b808500723a541c383f7000a14ac01484231ab20f0411c404588ae110c74780391d2a0e1c1fb80050a5611ac25c87b50f2241243d193931d2201148d38548808b102c9d890c10782356403f8422808332bc74980451ab2010402c83c1078a127c748405980723a541c993610e021e9c37f87370df6429c03c8009000a14ac21183f91d2e46dc03e8ddf1d0a32f41548e00808b00e474a8e93195e02141c981170051010618780391d2a025404f80a11b5a377c09a80411ab20e6c03d80cb0e4e1e9c657802980123a4c03b83d700723a54002852b010a0e4c0144041861e0e6c04f8dad0142377c09a809500723a5403d80cb1f7a1bfc657936107263a4a01cc03900823a4c1b3839d0071010605c8e8c80730014657852b1d1e00e47498da107ee021400e8e8d08ba01041e0817880830074746808500120014295807717224d546ac831126c23a4438083c525ad00e67478e93195e0fdc089801d8012001429580f9285242b43fc4009800a14ac07a80091ab2046408a8e011bbe04b400e8e8d1d2602240af87350dfa032200ec0091ab2046470081151bbe04b407a80050a563a4c044815f0e6a1bf400e8caf1b42011200eccaf0012356408c8e01022a377c09680050a5603d4749808902be1cd437e801d008900a61e083dd0206108a00ec30f0012356408c8e01022a377c09680050a5603d4749808902be1cdc1bf801d07261b2474a845d0a7a4d54a7c80bc8013001407a852b00523a3465780091c023a4c01c81391b4100e603c936102121bfc74b8737203900762838551210246bc6d04009995e00740148e8d006603d4002811102ce05bc6ef80391b5a18848308e930626010400483c1078a301c748849f27be3e548d340419d2632bc1c98da109123a5201cc09d026a32bc03c8e930082417401c80cb07ee0fd42358e8f1d220e6c38c40419d2632bc00e80790e061be461b804126c23a441e0837f072636841888e95180e1c6201cc13520ba1d4c3a181f9059e09bc1698e8a805303d46578b5d1d2500269b0807916b5001674980591d2a00142998e0102ea36b474980591d2a047c74784710639001601c8e8d1d26001408381751b5a00241fb8158801300a474b810700b23a54004846b08e20edc7474009820e047c7478009026a0f220c4c3c51ab1047e01c8e8d07360012004c0591d2a3a4c002837f1f82002437c93f1195d0026824905d06c2002406541079d26380401c8e8d006600141bf8caf020e062408f8d588313022403b83d707820f7474883f502f3045c2114107995e3a4c70080291d2e00e474680591d2a00141bf80f50212356408a8ddf025a2c9c083828f1b590426044801d26c21bec8538041186e0f04084410781ea32bc0148e9700b23a5474981151bbe04b459387371f923a3c2c680b388d60e5a014c0591d2a3a4c002837f005203d46578085016638048dc81070e6902ce0598dad02eb2dac31040b39d26016474a80391d1a) (q (ReplayFast.packedGroup 6 0x142c97682a3086e3fd4011801d0596052464f40db8a164bb426e82a31fea10dc9f9832326060cec187881b01b604a48ed814105b6059c44c40db8076226445488dd11a613e4341841905de419a045c50b25da10dc9f98ff5004607fc36e921b0116036c00883110ca6209206dc43727e6008c0f283548117142c9768ff503fe1b7490d860d00160a8c01180531806476c0a082db18463ff4181889900c62f9c04540b580fa019490b408f811e0d3c1c6821e8167097c16281b1036638d4241822a811f0b34647402380460d141998ea92772008c1a28333167a509c047860d0f39023e9dc8023068a12fc59e800b086e02d4047943307ae1e54034902f01660a8c34a948325a502ce00590150ec6430c9dc8b3d006e008c1a18323097e459418091c7160a4f049328161161d023e05a800b0ec6418c0118343097e10dc1cd93230d2a0a8c27085ca8047469436584bf2a06002c21b8023011e036c2e384c720c6026c06b80b281b7002c6e7808f054602d625f80c30272099a047c0230016047c25f9165048a1fdc2e54023a34a1b349628b3d1b9e1b2c005811f086e540c25f81f103ee3dac1eb83a100d20da48178c9f0166008c04e9426804707dc3ca803722ca2c241eb835b00da0a3c011808f1f4e49949e98b050aaa16443f1935f161d02ce151869525a5027600b860d0ade072c16940878db24bda005c00b2772002c04e939f097e2cf412d82b1086e02cc23093ef06662dac05a80db010d02d634e86c50342094c93a81c700be08ec1418398810f34fc1588b3d010e096c34e843721360bac30985ca8167002c04e8b3d05621a7421b86cd0d8e076204ec4bf167a021c12d82b10d3a10dc98082cf1b9e54fc98886cd0d8e0d141548f7905d50076a8393f28017096c1358087001634fc884400b84b616bc34e84370016007404e9003284d027600e9427013a02cc34e825b0016426c00e80b5086e15ac6de943717ce07d40f8845b07ce4a64a19409d81661a7412d829b0016426c9c0801d086e1274a98845b02a61b3ca5d94271b7a44ec9e0401d84b6002c84d80871a7e15a42e7400b816602d4a8180871a7e0ac4137843708d61b1c374870d0dca1184016801d002e0c1489990ef044e42e404e871f001606040c184e50e0900768a486c3086e04ec10c8faf00be0a0400e80c70cba174a10cd1490d3a10dc2508d811f9e017c86d8281018e0eaa09dc6e522921a74137846b0b1204ec2508fcf00be0a048748705018e089c0c083ab03fa40b209dc6730d3a12047d7805f050246642d940b5810e096c34e843708ba1274721830f0a22103c9b9835501b61b0c05a93791f6207c410c919702a61fea06dc43721362ee4921813a8167021c69f825b05621a7421b80d301b6117401981d5101e2ee4059835483ab075418891de83b30b7c0d041d5a292408c02f40f7854e47541c781d881b7096c2d780d3010e34fc12d82b10d3a2dac87e85cf050e408c8c58f790e0a017c3748fcf036216cc32a83aa810f096c135825b010e54f484d4087a29203dc12d82b108d6075402f82810506009c137826b0dca549438280c721d21e541d5822701b6021c0fe809d217a436c1f9864083ab009c30b82b1256103de07b84bd0d8e362433980271a7e096c158869d086e11ac2c4914905ae0ef418b92cb0776005c75885b517a61284039806d081a0754143915f05ba09e216bd14904de017c04c828305021c8c3728705075607f4135916f21d210141139083205a061402440f78d8e362433980270d86096c15884372a7e118419d927500be0b5c8a480f705060dcc72180b5232e1e3482542d7886e452402f867301ee0a0c16b42eb8ae20b7e007825685a717a4a2c85ec859f0ccc6e742cd869e0e4c10f40eb85e203aa158c2b122e10af695f917285631ae421b88050ada2142154c13b2145098e14f9172827704ec069869d04c60e6c9d34263873e04ee00a813b017657f209dc00d087e034c13180150d3a04ec5e882eb229247b41d4413b801a10fc0698263002a004c34e94271fa604ec9d38751069a103c60f8b55004e02d4885413b802a004ca138fd3273e0a7caa3843f01a61a748b795a70552009c09d42a98a0a02fc30a9547087e098c00a800d0d3a47b4257853d07da479c1bb807300da04849838b1485331a64abd428981520aa49e78b21053102a621b9323093a02a41444299853229ba144c43f002a00341448bcc855310dc5e6849d28ea126a14cc00d0022122c06b428fa32e0c02144d52d0b060ac213cc4150b6509d61d280a91ac9098681291a105f9059e943808a80f700ac46f88eb2a2e54540f7827504f209840b3807b01820a74ae142798bea0af213ad51729ce13d4422425992a6144c4a4422d905e20b4420822d107908e621b91bc845b08dc5a8421f869e324c1c88e26842f20ac424815b10a5081e3418820837f0eac013824c8313140c6be959482f3180427e832b06ba09aa0bad05507d505be25a91e482cf1324a5740618c6601820afc31708122d543fe4159832e398a0a8c0c7085102be1a480ae8273096cae5413589fa1312099c6110a7504b63088d28823f12fcac741178bfa1bc43cd87db20fa0c9c2a98278822b0cf459e84c9059a085c80d905f2929044e30c94a50e1607da088d0632645040e38a94b88197032c26688f08197) (ReplayFast.packedGroup 6 0x23e1ad87210e460eac7ec90da80430084388870d071a1c4a010cb6b01ae0a0c140829f04b6001c0108071028a054c1ba8fb9011e15247d380ff086e4a8c8b98e352546001c56b871701da4be462981591a0e33d46858531012503b67ab93c480432dac06b82832326096c07680211bd6126a010c02101d903a65b5800704c50086246867916d63f6406b829f0042007c08085491f9603a4048823d0cb9008600385d30ba251a4015913b0aba0082080cb6b053e10dc95180d70502001c89d8e3481db035c003837500e60b62074c0070a923f2c0d1817281af464c12d80d70e320dd41bc805f00e2169c2cc8e5481af2dac14f80d706e6036e2e780bf0ba1035e1bb937904b63edc2d38491284502d62c4835b04de1ae4390817526f21c8c382828307561b940fe80b5044e40b486d817f030a088431e92c7009102d640f90da814f1a5c2d185d0813b2934ab58a36804f185c35c8027031d025e1768b7a811706940e590d0808b0a840798044810f0c5c18f85b280ff14cc78c4067856a074a012c5730d42011c03281ef026e0074033850b010e180404b80250116189c191889900fe13e425b84190d52202c40987970fa20f6404e853880ff15cc00e86a1008e07bc04b806700ca04dc012808b0c4e021c3008323213e18344fc86a5101620543ae877700fe29049168a0280ff1a8402381ef012e019c032850b00fe07fa04bc0870c02010c023806500ce007409b80a712fe25cc4c5868d064e1a9484f881113621bc404b89b508ca08dc32740a7810e010c0238067003a13e4053896d12d60e9a053c68d00ca264427c86010a160c9c25b84190d4a202c40987970fa20f649b1809d8076055c96f4087808604dc4d0801d113201940f7813700ce011c045850b0ae61a84012801d010e135c9f7408780ca1a8400e8067008e04dc2b9802503de022c3138087096e2c849e7860d0dd6148c2f385ed0c3a06f404e81011452029c6c389ec814f019c032850b03de07fc02386a100fd02765118d8713cd022e21d8439013a079400c4087808e019c09b85730d4200944fc86a510221f9454889e925c6011c03281ef00ce04dc350850b03fe2a5c03fc0970db9019e09b8067153a04dc0338acb003a4bcc977860102de2262033c07f202e007409b8a6100fe0ca425986a91016019c40a877725de47943ae85f1026e010c4d0922d13e101fe033801d026e01fc52c89e50dea12dc09b89e50d4e20543bb81ef1512070c2a28a8c80ff01fc00e889880ff019c97782b7074d019e977801d026e07bc02380430d42286c033807f144225f44ea8a190c025354306868d0832427c3518a2f101620443cb811707a61f7c519407f826e011c80b8a2880cf007402386a114364bbc09b8a25145a2b2c30091e4803b019c043801d026e011c514804700fe28da00ec047003a019c09b80650d42288c0838a39202e28aa043c08700c9019e0328067010f011c350810680ff1a2caf14067803a0adc97781370d024edc352880b0f56021c125908d13e22a3c54990e1085e15d200ec067003a01fc0458a09202e27da045c2b70d1a4bbc043c6011f7501fe9dc8064803b019c300804700ca010c03f801d258a5614191909f130501fe033804700fe291a033c047026e28a403293b9026e019c4f886f51559019e2de813701460adc97781371f7e27c2021c06700862112033c067010e0c8c0dd86a909463fe4a8a4087a532019e15c806680ff405c51b4067a5de03a2021c1950582180c15784fb11a900960128023001610dc033862100fe1174021925f2466021c04585c8810f019c00e817680ff019c00e950302ed019e00582a3004a0074011800b00ce1174021808711320b54943807e8117002c0aa95bc810f019453b82d528c601fe7788ef7070e3bd2033c067003a002ca8180b480cf0094033801d0046002c03f8a7700ca2a0203fc0231a9200740eb846b1c2e01fc7098387171638641be8e1080ff05ac021c30f24b900960058023003a3fd404380b502ee0a8c033802522062262012c01d1fea05dc23581d70912120424f8e151b4e386c09e8d8d1a92009470b807f078a010c383906d1eb1021e7fa8067003a008c0058437179a4f3c04380a701da035c06d808a81af008c5e693cf003a10dc0058ff5010e029c06b40db85da54dc01b92871a96387c4a840a780e242fc04580a7016a050c1518e1b1ba2138c70a408b8932212c24d40879fea019c00e800b010e051c0a68153054634f405a904d1c1d021e0118ff5086e118c5e694450d9a2c84033852520ea103c04390ff0bce44ca043c00b00462f349e78b5680cf0074011800b00ce1e5404580db2a06021a06dc45d24ba0c3c58888988117002c151406780160a8c7fa801d0046002c0bb8067010f02d40b5889880cf05dc9e78b21006200641878899278a440a00ec023001610dc285808b0e8203047fa93f3024e014c0338699010e0a8c9e4934f22921284094830f0039021e011800680cf008c3a0800b04ba008c3a0808700ce1742043c02301b61d048a480870b91036e21b80c10116142c093805300463fd43a0800b05464f249a791490252007479f912504d1022e0608023000e002c011808b01b6002c26e850b25da0a8c7fa82d5250e303c094811f0c32014c16581f68253142c9768ff5004657845bc411f8016)))) (q (q (ReplayFast.packedGroup 6 0x14641d9812d167a00a40e682f9015d00a6337800f030e015403480d9005104e619e85090c160f9c28c83b3005e417c09c908b1ff6084c78180c124d6458c9cf801f190d04e63058519005e0cf428483e7076604b435c8b3d0cde3dc40c382c72b0e00bc02a90e701b20a740144135816a1132096c67d26ce00bc8b640eda64203b206cd4cf01b210ec23341298056018a093ca9d2ad22682031c6a111be009403185d2823f0a4c44c41178d1a276208acc691131043e0ca819a80bb004c02e410788362262080c329113103fe30386b9267e2f140e581f707be41a207bc0130d36096c264818902d2401c19e81a50cea00d40f182ac81db045409140e987f22c7a06dc19d0089031e1378065149a1bd4346826f00ca1a9440a8777018e4c3c91b40c78d1a09bc03286a510161d7426e8afb046e2c0c72081bd1ed902de1c68898816b104459240b382fa014c30c850708b255dc2498b8f00e601c483294a5024245f402986b9032204b2057cfdb1f0a455a055c4b528cd029e28381fe812713d43c2408fa3b214da03ac1c52151018e00981ef0c0e1ae40098bbf00c9013619d92488073002c155880a8017002c15986a4806b096c0458202801700d40058ff50026030459e8036801700d4005803910be010c46f403980c601d201ac075002600d4053939f011e1aa425186a50cc21a041b688bb09e200ac01c8017002210f42b488ef110a237c12d88050b3a1b0c15b80ab012500e635286870d52128c1b69553005622ec01a80a70cc2197c01c88df015e067c01b88ab009a04d405894d2815f00ac35488bb011e23bc03c939f110a1a9434384a306da554c27886a1231600640d2941f046e187415b87f0815708dc12d85fb0d52128c08787f11d0e18740ab826b256e3e5c6cc91d303bd029e05384f11175029e03a885f014e4e7caba40a78d4a197c00985b901ce237a049c8ef11d621142f992810576510428888ab1efe48e2047c0130b7a01d637786a480c716e4009405b808626da01ac0e10d5100ce30a91e880430694643401391322dac02d8033053e008400980631a2600d45df803711e100d65b5829f0042004c01980e900c602fc2e7805b1a2600d412d865123a601d401b929909aa4bec7ab40758042004c5b5829f00c6184c05f852101ed018e00385d321fa00ac30b855d049a06ba02dc021002643d2019c033006b00840098b4280672dac14f80210026001c26b84d900b6002c0bb851d004f01f4015801e80430084009825b000e009c34d80330abe2dac14f8283050e018c2d985850b6a307c40791712b72115c768803529ea3d5c0e0818d043601841d7807501aa36a2019c0270d36008412d808f22923ffc019809f1b2e115c5dc408f80260084013829f0ba6096c34d8283050e018c40780a70126023a053c0070c2249748b9409384b6004c01080270d360a0c1438063053e024c2e980071f96196c8b9916f0165024e135845f0d9d023eafe826a80c719cc9fc923100bd009e0138d3f0ba1009e05f808e80432dac14f80db16d60a7c009825b000e1a6c01091730126508c0d2859b004e16d4031913519de017a031c80f00c5009e019825b0ba61cb4013935120321c72049c29f000e45cc019869b04b60a0404985d30486157c2d982210c7a1ae4a3b80af101e3d5caac40938b6a184c04985b30ca619540fb8cef02a2365cab1875e812719cc2b5831500c7509c6cb40218d362dac009825b000e45c40198021174a02dc0318cc5049a462c2da8655166a16cc14093f880c745c40098b6b004202dc12d8ba500661a6c14f8063018e365a031c25b0cea0f1c0319422804300cc34d829f000e008404983370ed60314015855f0b6a4d442ae81be812700cc34d825b0176115c031829b078e2ee2031c69b04b606947c2859b0dd64ff433f402180661a6c12d8007198a09342da8655066e02ec22b918b177216cc82b93f8803f01f410b8043242d004e00f801300c6024c18780a72326096c00380211941024e187919304b6001c0498bc100e6090c1b2829a81270c3c8c9825b000e024c039824306e65132049c30f014e4cfc0498376814f464c12d80070d7245240ba829b04860ddc1ba846b0169018e00f830f2326096c0038063014e034c0558bc10e3219fc121805e814f0c3c8c980ed0922201424486b903a9018e00f8063263e03b4049c55f0125018e00f801301a60c3c00380210031004e00f830f2326096c003800f0026018c339856b03162e9c1bc8be706ee2cd45908ba500da01c4121800b0a1245dc1488611053e1742031c013061e464c12d8063014e03b4248848903aa19fa076cbc100e20362053c30f2326096c00380ed06ee0dd40d2846b052e02d405340ed801e0c3c8c9825b000e1024121805f05360a540d2829f06f223c484d802b06ad029e009800f061e464c12d837706ea06947bc829706ae0a7c0634063801e0c3c12d80a706ee0dd4031835701af16dc063c02b11e1029e036807108121f3c666860b1641024e83181da811f34fc2e7402180660af200fc021002a0c6c008825b062e023c02f831917722ddc34b80a7003e173a047c02106360c640088015002e096c003808f22922f145dc824306f5023e18c83170022005400b825b050a0a045bb810b018e073a010c021000e035c1218b6b0502096c04782d106e9) (q (ReplayFast.packedGroup 6 0x18a017c02d10be010c295813700c500b6016802f0a56010c484802d005e14ac084801f00ca002c40a877710261f4402186432aea262427d837f0a561a840ad812705ce0b9400a8229046a0b244d59457088a03a4024402d805a01ac049808d2aea1a0402692ef15361e12026c02d00d6021caba805b00d226aa016c093010e002c40a877710221d14046874f0fae55d40218507003e096c1bf802d009a504c0ca8a6d234644dc117905303720b0c0ab819b0076065c8f1931b1552153ca429422805b010c68990330782010c29586030c860c8c5ba83a30e221c841fb830708421e8c848877f06c62ff40168069299101ae03680a100d6010a050c08700162034aba868129822682049c27b0086217a046c80b0016021e0f7827b0049013628386d7003e2fa426e800b04b6202c3eb804d146e05e44bd9413144d018e017806300d6002c40a877710221bc4405825b010e28dc0bc8a28810f021c55b817915a9021e00f837f010e268495a8f6f046645541fd80890846083409886ec810f55d40bc89ab015a043a035c04d003d018e350857300c62814aba808710161a9442f865f00d6039a043c05b2aea1a043c2806b80aa560a02dc5f50c0617ec4e685071a462722017c05b003e01ac01780650016202caba864524a22422017c01f00ca002c40587d72aea15cc017807d0b7a0922017c4f5003e0194005880b0f7a2034aba85730b6200bc01c86ad139a26ac07285050dae10c45cb84e9074614440b28b7480fb152c0348a3680db005400f406b802a00da034c4f100710156137804728ba1a84137931704aa1a3435288090eaa0b5413b81971afe053a026c4c92979012e34686a5102a1ddc35f9598809312cc29b403f894602ac44c836d1a6900d62d683fd017900ce36386c50d7244cc9bd8124805f1a0c8fc40299e0a3bfc2718de480432d0c1d08898803f004c094401d803e23c400e800b101620543bb95c311aa00548ff854902ae008451b882f298e2202010ce8711dd007e69f801d80ca23c48d488d4802b00742e384cd22ca007c8d48015167a2fb406085c50162008412c81ab15d64f1434185fb0f81008616a945d02ee4f14711401f803a2fb406084cd22ca142459e851f26261b4c17d401d802a00bc478801d00520cf42848b3d276e007cae488cb232a0084351880b0f7a00cc30c83e707463d9c5724033a76e232c351880b232a1a0447f803f0f09007e2e18b3d005e147c00a88f1003a00a4284801f0042040a017c02f0d921864305848e805f0cf47fd867d0cea00542239316805300545028ac70a120cf40608467085a11a42518015167a0084478801d28b6202c40987bd0fa22bc42778f7724ee14da010c08d003a06aa00fc0c70f6d005600a86190a320cf459e8509003e18bc26484cd00a200ec1569297017654142e580210d7204340fd8d9c8043147c2e585090c32128c15683a318a600a438a86cf2972196c0bb802100fa325c70681b71bf90086284851f0e2a52e400593451016204c3de87d1004200bc7d9943110fe3d9c29b8ada805f485c8ca85371ece2b62010c5090a3e1c54a5c81770c321b3c32d93c1037a3c0c0109217192e38340da8e048043002c40587e900422e6c4a68c8b128900a62e58509252e02c404680cf0356096400584f510161f5c394802700422ff2013c6bd273e54ea010c00b10161fa427a8509252e4e7c0bb80212ac6544c386822709b615e407d8038804305dc32d93c1037a3c0c5cd80a0803f005430c851900a2142419e82ad18a62cf42dc80f7252e0084266801e804311841d080351f9d007e28f80bb04b6114c5dc90ef22921c3411386230e2a0a740bb808d0356096437484db001615e407d8093101500560148015003e146c89683bf00da54acac3901a803f00a400f8615067a14240ae914d043a1cca00fc0151a7e00bc01480ed067a14240108fcf077e172c9cf90c52b0e007c26d91d3284e4a5a010c0151a7e00a419e850907ce1b14013803301da4e7c126958702ee007c01086e680670cf4064916c804f34fc2e54015802a4c0c019905f087234fc01480ed0b7a2dac060829d004e49ac80d84db00d64f8c6434015802a18540264015a60600cc82f84390022005469f802f00520cf4284837f00aa0f9c1d1831f0b96162434d80871c8a01a413e82870cfe43bc85780490e1a09c402582310e4101a68a48c3080ab00cc21c8d3f067a1b141f085cb002200541b58bb8806710e400880151a7e142428d851900661b1461885ca805f00a401785c70b7e18da017c02f274a00bc0148b3d00aa18dc2d0825b053a0902017c02922e600bc02ac51b0b7a0304861901a805f45cc014833d0a1200bc28c803307d21b142e5840d14e60efa017cc130182406a014c02901b201a49d2860b0a3200a406c80690a121ae401780af176617a49c8941b014a027c0758054815f182c28c802f0052036419e850907ce0ecc59e80b5089a084c05740d9867a142430583e707662cf45f6908b0cf2113405a8c2a80d300a419e85090c160f9c28c806922da00bc06c80bb176503661d9833d22da00bc109833d0a1202be35c916303f6172a034c029067a142430583e707662cf433c8c2b026a00a433c8c2b0a121ae409181f303f61b72014c139274a561c0144055a30e172a014c509067a119c21d860b07ce) (ReplayFast.packedGroup 6 0x1ad438985bf0e1e00bc388400380161a542609165007e10dc3a080030472003c0089483002a008c2e38177006e09349cb81048023003c260803f0d2a000c11c843700220c3c0238826802313048b2803f001e1a54001823917ce055405d80c30e82012421b92790eb21b34365873f04ca17345bb8fb900863314008400f898200fc34a8003047210dc07e829906e6003c93c86cb0d8e1cfc1328fb8801f130401f8695000608e41b984370176030c8b282d527f256aa001c74100921a542609165007e3fd49768bcd18d605dc36684ed0646013405493cf1642012c1b880d1093e00645c480f10062003c0018df712c62ec44ad404d89822f3434a803f086e0e6c088404b898231ac5e680490d2a00fc1444049898201242548bcc80931fcc34a84c122ca00fc21b80c3017608e401b8ba703ba19fa023c071205e44e2001cd4318a2007c001404384ae006201fcd3f001500f6083864e807300e4788403b823e0c9201ccf1909c6379a01bc6b9243e0552019c37f06c100be1c38898805b0e2444c402b871e2262013c3911131009620f8898803f0e4c44c401d89622262007c00f0235005e15b8b508023197420880208017002c478400d8c1a159c0e490370c6a088a005c02b11be003400580f9003d002e008800d0016011c00b805513a5005e008800b005a07bc306800d13e21a3443b40118016011c350801109fa0f6c15b81170d4a202c19584fd0c02500410040118016011c51b82b70c02019401681ef004a1ae48bd8681066a202c3c289f700962b52005d39f002e0044005880b001a1a040518885056e04743c24017801a2a3c00e939f002d0076005880d0d025302008c01f005a003401b80f50016202c3d5880d0d02096c13592b716d605c4058801125de00740bc8dcd027e112c228842d0ae62a4c04e869d056e042c9ed8766803b003412d802d04d603d45b580110016202c51b8acb056e0dbc5474017856e28da008c0370c262efc36b85bd0022402c02f80992942415c3914011814e4b2c1de9081002e046489a400d826e00b400f800d0022005c00a825b04d6064c41b400d826e003400f801504b600b4005880b0fd21eac3eb86190ae61a8400e85f50aae41ec19183ef04d64be4058913300a2006404f8027006600bc0de91212106176ca11805f051a54d403d8e82805f096c135809f0c3244cc9cf802e8067096c135809f0c3217d42ab83ef002a4be4899939f0ae60e8c5cd81bd005f0b8404194790422508c2e54027826e00b4005880b0fae00743f485f50aae41ec19183ef003e005497c800d0c3244cc0288019273e1a8401392db007d009e5ba92ef2b8600e200ec01f004e141401680150d4204dc006801d25f200cc02880190c3200bc1f38faf077e482c0398505273e0b846d594790cb61532017c00b10161eac191802f00f6459c5694027805a007c00a86a1026e002c405800d003a00cc028803b04b61ca42b992ef007a00bc03d939f04d6235448c887f0162023c01c802704b100f6350800d005a007c00a81370016202c3d5801d25f200cc028801904b620543bb8573007a4e7c48c817710fe136c01f8043044a0b9c1358a4328da28da021c015026616f4a9a84d3016a0e8201fc0151f9e3ebc1d091e709a500f600f801525de002c4058573273e246401c820727a100ce006802d003e00543508137003a4be430c9132803b55dc059829d00a61f4ca529121003a00cca92920902f5007630c80ee801b00f400e800d003e005401686b91a261a8426984a518a64bbc09b825b0016202c3d588150c324e7c13580b11d0623541d08a37057e0d6c23c8938807b007c006801d005a314c35c8d13002a04dc00588150eee202c3d586a10b7a4e7c01e83b1008600fc51b887528023a0a021c0150d3a096c35c826b02260b842f29350807f1a7412d8225047e091c06a803f0586215414d403f856e0b8a01ec02d003e04dc006801d273e16f434e8c53002a096c00588150eee202c3d5861907ce0fa4028803f007a089411f81e904d64be483480b10352034c741829b146e244c913403d8d9616f434e86b91a26186407f865d0cf215bc291936501a6453c01e403f803e1ae4689801501c1007600f800d005a04dc00e833106820054017850d00a61ae47d18d0f1eae195c6ce402f85520314687401d803e1ae40068d13002a303400f8323002a04dc005880b0f56459c00e939f146d007600f800d005a04dc191800b10161eac8b3801d0746124c35c8d13002a2b2c40987d115822f5c4a1401d8d72344c00f80151596002c40587bd1ed22b02006c5730d42172c01686b9003e005409b825b001620543bb880b0f561a6c2b380610cfe00740068011273e4adc028819f068211041358b6b019a4bbc112809b070a00fc91a8a3712264f14173401d805a04dc12d869b0ace1ae433f808b0b3a4e7c00e802d0ace007c30c802f0d424e7c00a825b0d361ae4a90867e805f14141d99510803b1ae401686190d4253d400f851f002a4bbc25284d3003a570c9e2920715d6023a016c0f510be0124017800b10221bc401692b5009900b6017800b102a1ddc40886f110be010c295802d00c60f0400f837f009255d4056940905ce0834098804d1ede0fec04486ed0845013601688ee80930124017802d2aea15cc036807c8093217c021852b005a))) (q (ReplayFast.packedGroup 6 0x660018350802b000c5474011800627da006c0031599002e0018ad4800f22ec001c03f0006006c0034003801600340018b60801b008c005804700a2032c70f400b80162354018800680172354007850300621542003d4bd000601140088054800300f40118001000e00f406b8037006616241a880590042169c2cc800b002a00a401d802d008200d47d0805f1af6083c02d81d703f2003490f801919c63304678807504de09cc639827501b9006600f8f491d863d0c0c2937d0bae100400c40419992007c76e403b9d3e007c658402d802a00f406b800706a206d48b5402b807e0a2a014c001002a00cc01e80d7000e0d4401085a719ea3a845d08001006e00f400380d706a2016400a80331e9a00842d38ea104163d1c1fd8589044a00d47d0805f1af631140eb800d030a487c7a2937d0bae0066314874c802b035c01e80070075002e3898711016e1c32003c001007a035c0198015000e19d433b87130e22002c05b85a702be1c340209524800f00f401b8019007e0a2c022800700ba000401e80d7006e00cc016802900a23b5c00f8cc68033000400a803d01ae013c01f804b0056351401b80350066012402b806300320a2c35880670b4e167c1b9822302da014c6ad885e805300d401680291c91018e1048018809f0004019802100c60dc41b980650232013c68740658002012c7c7860b1af1018e01e80188017002c00040598b3e0004019802080a70164004801d1c6900be0198000804f00fc145802700a23c92013c03f008e00bc79a802719cd00be004810100a5003e0258000800b0014017400b801e002a030c0050459017e002812080bb0784005405b800a026a02cc0050549015698a800a80a70014a314051800a5172026d28b0015012e359800a80931a4c0054047800a0b52022c00502ed010e0028884807b16fc00540378b76002a01ac005049900ce35a800a8063132c005402d800a02b2003c005000d00ae1f28f128053217c0ca88de8047000c00c401b8016000c266801980ba000200ac00b0002000c00a827e802717f401e4011800a36ac0a3852880130014a2540079692058a002c00b054200065b5800b000a000416a80f311c9001600c8009001616fc00c94150016006c01185bb051600446698007000a004c77780b902423bd45e0802c8037008c14580110032000c0098eef029e002c0d385b72885004e14580110056334a000c01100020a2c2c493ba8003002c000832105aa162400c8009835a00440a740018016162400c8011000200cc8b285c7001218fc176841308220bda004c00b0066459400080190b1206b40028011002600c49e3801b012e103c29387c51df63bdc7798b170256383c10584011dde0024669401b80161624000803300624f1c8b280190022006c06f86391bc63bcc2718ef88037000401980310b12004401b801b1dee36cc2378ef88037002c00c81ad000a082c9e3916500260bb416d8b170256052c0a2802900363c7478a8e1b080200240e8401b803600d201bcdbb1e4211bc78f40318016459400c8589035a00140088013271618e404b8030806700642c481ad00660e7402c80190b1206b404a80048067000400c8589002200cc01c863f00e2104c20880dd271e3be2019c039003216240214001803216240008037006600e4021d0b50c7d00e62e3800a8067002c2e38589002218fc31b83f3081a10442ea8ef51de63bc4185839f00663bbc3c18793075900de00580190022004c8b285c70c7e2b7c1768413008900069a980190b1206b40028011002600e402180471df636ec3fa8f1b1e1e01640008036808f001400880130416163c1ce938b1b6a0e7c5bd80591dfa3c242058037010250a4783812f1729010e00580190b1206b400280110026459404b8adf2716103c3e291f08073004c01c839d15be010c023807f1e39011e29785311e2d010e00585c7003216240d680050022010c022cef91ac23bda021c00b22ca006472982db04a2051470481b5191900e600c8589035a00140098f0d15be016401b85311e12163c78d403780224e2c01b8e13208a3b2a01bc58f1c3a411403b4031800a530c786846f1b8100660058019282e001401880f30a7d00c616a8019802200c40028211003100c60088197029d00b60168ef0805f221411b88ee8037067406740118016004c161802f0daa0c8407982ff05fa024401f801b278e00440188035006e08540228f0d10d500de0058013005e0c8407986d505860bfc01f801b05fa0244008803110d600d49e380451e1a1954206863e806b49bc50440318016004c01783210daa0b0c17f82fd0122006c008803f129e03cc1308db901b6033a00dc00b005e1b5416182fd00be00c40039165099a004c01b850f0d9e0bfc6b980910b8e093c1368b3f003607b40f581d7073a0c846048fc501e63e6401a803f073e0ed4095941904c2011410281e70072359c04281990366354201bc00b005e001c8b286d505860bfc02f82fd04da2dc41cf83e88063002c017800722ca0e74005802f000e4594abb8267073e0ba2017c03f28b900ae0158ef48027002c3698013099e3fc2009c0070026517400580130da600bc34986b7099616dc00382d5029e00642d3911f28860452017c0130047001ca2e800700260b549dd401999a639340db8ec8802330940378ff2801f) (q (ReplayFast.packedGroup 3 0xfc021886f000a005a001c001007223ba000c03f00a2010c0018237056e44343b986f1002622ac00186430002173415b80070d0a00ac071803f001e018427f8c3f0012235402e885e8013001c27f8003056e44343ba87d1003a009488e40018006000406b8079056e000c11b80070d0a00bc7c984ed009a0082001c043000600dc477400380062394477803f00a21844015803f01c6006c422886f01ca1d5a001c8e50006002c05f803f001200340088015004618043e5400391de00fc02880bf003200ac46f810119c600bc793801f0006009a011c003023d008600192ee801f003c8ac40098006002200dc00f1f1d) (ReplayFast.packedGroup 0 0x200f447280030c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38063 : (runProg 6 (evenMask 217) (s38063,get4 s38063 0) p38063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h109 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s38063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),Z5488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R Z7413 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4835 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R (R Z5707 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2220,(R Z6771 u68 68),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7569,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z660,Z4932,Z660,Z660⟩,⟨(R Z1656 u94 94),(R (R Z5859 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2368 62),(R (R Z6869 u68 68) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3359,(R (R Z7743 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z6200,Z1819,Z1819⟩,⟨(R u116 Z2587 116),(R Z7058 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1175 71),Z5598,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2051,Z6580,Z2051,Z2051⟩,⟨Z2828,Z7457,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4853 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1433 90),Z5739,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2241,(R (R Z6798 u68 68) u82 82),Z2241,Z2241⟩,⟨Z3071,Z7608,Z3071,Z3071⟩⟩,⟨⟨(R Z699 u94 94),Z4992,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z5960 u68 68),Z1706,Z1706⟩,⟨(R Z2449 u109 109),Z6893,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3425,(R Z7767 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z954,(R (R Z5267 u63 63) u127 127),Z954,Z954⟩,⟨(R (R Z1866 u68 68) u104 104),Z6268,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 Z2646 116),Z7176,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3690⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4748 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1217,Z5633,Z1217,Z1217⟩,⟨(R Z2131 u109 109),Z6660,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2877 u127 127),(R (R Z7512 u28 28) u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4871 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1520 62),(R (R Z5760 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2271,(R Z6821 u68 68),Z2271,Z2271⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7659,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z5019,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R Z6028 u68 68),Z1751,Z1751⟩,⟨Z2490,(R Z6927 u104 104),Z2490,Z2490⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩,⟨⟨(R u29 Z1032 29),Z5303,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1924,(R Z6352 u82 82),Z1924,Z1924⟩,⟨(R u116 Z2703 116),Z7266,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4801 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5662 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),(R Z6724 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),(R (R Z7541 u82 82) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4894 u12 12) u76 76),Z599,Z599⟩,⟨Z1614,Z5802,Z1614,Z1614⟩,⟨(R u45 Z2308 45),(R (R Z6847 u28 28) u68 68),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R Z7713 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z782,Z5052,Z782,Z782⟩,⟨(R Z1787 u3 3),Z6112,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2538 121),Z6983,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,Z7841,Z3594,Z3594⟩⟩,⟨⟨Z1098,Z5451,Z1098,Z1098⟩,⟨Z1960,Z6420,Z1960,Z1960⟩,⟨Z2758,Z7324,Z2758,Z2758⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6516 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2803 126),(R Z7434 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4839 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨Z2224,(R Z6780 u68 68),Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z7584,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z667,(R (R Z4936 u63 63) u127 127),Z667,Z667⟩,⟨(R u1 Z1666 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),(R (R Z6875 u68 68) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R (R Z7749 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5246 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z6216 u104 104),Z1825,Z1825⟩,⟨Z2613,(R Z7068 u82 82),Z2613,Z2613⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1187 20),(R (R Z5607 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2055,Z6592,Z2055,Z2055⟩,⟨(R Z2851 u63 63),Z7464,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4857 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1459 29),Z5743,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2245,(R (R Z6802 u68 68) u82 82),Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7627,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z5002,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R (R Z5976 u68 68) u82 82),Z1726,Z1726⟩,⟨(R (R Z2453 u109 109) u127 127),Z6897,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3452,Z7773,Z3452,Z3452⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5274,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u45 Z1885 45),Z6292,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2651,Z7193,Z2651,Z2651⟩,Z3707⟩⟩,⟨⟨⟨Z288,(R (R Z4771 u12 12) u76 76),Z288,Z288⟩,⟨Z1228,Z5638,Z1228,Z1228⟩,⟨Z2157,(R Z6688 u104 104),Z2157,Z2157⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7517 u82 82) u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u29 Z1556 29),Z5772,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2279,(R Z6831 u68 68),Z2279,Z2279⟩,⟨(R u126 Z3201 126),(R Z7688 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5028 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z6044,Z1755,Z1755⟩,⟨(R Z2502 u104 104),(R Z6936 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3522,(R Z7811 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z1053,(R (R Z5309 u63 63) u127 127),Z1053,Z1053⟩,⟨Z1935,(R Z6368 u82 82),Z1935,Z1935⟩,⟨(R u116 Z2713 116),(R Z7278 u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4807 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5670,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R Z6732 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7548 u82 82),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R (R Z4899 u12 12) u76 76),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,⟨Z1637,Z5814,Z1637,Z1637⟩,⟨(R (R u45 Z2318 45) u61 61),(R Z6852 u68 68),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3322,Z7727,Z3322,Z3322⟩⟩,⟨⟨Z794,(R (R Z5056 u63 63) u127 127),Z794,Z794⟩,⟨Z1793,Z6136,Z1793,Z1793⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R Z1972 u104 104),Z6440,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2767,(R Z7358 u28 28),Z2767,Z2767⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6544 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2812 126),(R Z7445 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4844 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z5718,Z1388,Z1388⟩,⟨Z2230,(R Z6786 u68 68),Z2230,Z2230⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z679,(R (R Z4965 u63 63) u127 127),Z679,Z679⟩,⟨(R u65 Z1692 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,⟨Z3385,(R (R Z7754 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5257 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1833,Z6236,Z1833,Z1833⟩,⟨(R Z2634 u52 52),(R Z7077 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4739 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1195 20),Z5613,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6612 u104 104),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2858,(R (R Z7491 u28 28) u82 82),Z2858,Z2858⟩⟩,⟨⟨Z440,(R (R Z4862 u12 12) u76 76),Z440,Z440⟩,⟨(R (R u29 Z1470 29) u61 61),Z5748,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2253,(R Z6810 u68 68),Z2253,Z2253⟩,⟨(R u116 Z3114 116),Z7639,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R (R Z5992 u28 28) u68 68),Z1739,Z1739⟩,⟨Z2463,(R Z6907 u28 28),Z2463,Z2463⟩,⟨Z3469,Z7779,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z971 20),Z5293,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1900,Z6308,Z1900,Z1900⟩,⟨Z2659,Z7232,Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨Z292,(R (R Z4775 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1233 u84 84),(R (R Z5649 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2162,(R Z6715 u68 68),Z2162,Z2162⟩,⟨(R u116 Z2905 116),(R (R Z7524 u28 28) u82 82),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4886 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1578 u63 63),Z5783,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2290 u76 76),(R Z6835 u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3301 126),(R Z7693 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z6060,Z1759,Z1759⟩,⟨(R Z2506 u104 104),(R (R Z6949 u28 28) u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3534,Z7820,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z5431,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1942,(R (R Z6384 u82 82) u104 104),Z1942,Z1942⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7297 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4826 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1352,(R (R Z5679 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2198,(R (R Z6754 u28 28) u68 68),Z2198,Z2198⟩,⟨(R u121 Z2957 121),(R Z7556 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1641,(R (R Z5842 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u62 (R u45 Z2354 45) 62),(R Z6857 u68 68),(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,⟨Z3335,(R Z7734 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z804,Z5212,Z804,Z804⟩,⟨Z1805,Z6168,Z1805,Z1805⟩,⟨Z2556,Z7010,Z2556,Z2556⟩,Z3616⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5463 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1976 u104 104),Z6460,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2772,Z7374,Z2772,Z2772⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3868,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1169 71),Z5588,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z6560 u28 28),Z2041,Z2041⟩,⟨(R u126 Z2818 126),(R Z7449 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z5734,Z1392,Z1392⟩,⟨Z2237,(R (R Z6793 u68 68) u82 82),Z2237,Z2237⟩,⟨(R u121 Z3058 121),(R Z7596 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z689,Z4987,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2426 u63 63),Z6889,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3412,(R (R Z7760 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z919 20),Z5263,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,Z6252,Z1846,Z1846⟩,⟨(R u116 Z2642 116),Z7160,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4744 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u20 Z1201 20),Z5618,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2117 121),(R Z6636 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2873 u127 127),(R (R Z7502 u28 28) u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z473,(R (R Z4866 u12 12) u76 76),Z473,Z473⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5752 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2264 u12 12),(R Z6814 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z5012,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z6008 u68 68),Z1744,Z1744⟩,⟨(R Z2480 u64 64),(R Z6918 u82 82),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3473,(R Z7790 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5299,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1920 u69 69),Z6328,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 Z2695 116),(R Z7254 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3729⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4780 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1250 57),Z5653,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2173,(R Z6719 u68 68),Z2173,Z2173⟩,⟨(R u116 Z2917 116),(R Z7535 u82 82),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4890 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5796,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),(R (R Z6842 u28 28) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3305 126),Z7704,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z772,Z5045,Z772,Z772⟩,⟨Z1764,(R Z6084 u104 104),Z1764,Z1764⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7827,Z3579,Z3579⟩⟩,⟨⟨Z1077,(R (R Z5442 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1950,Z6408,Z1950,Z1950⟩,⟨(R Z2740 u61 61),Z7303,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4831 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5701 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,(R Z6760 u68 68),Z2210,Z2210⟩,⟨(R u121 Z2961 121),(R Z7561 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨Z1652,(R (R Z5852 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u62 Z2362 62),(R Z6862 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z7738 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z808,(R (R Z5221 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1815 u67 67),Z6184,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2579,Z7026,Z2579,Z2579⟩,Z3620⟩,⟨⟨Z1129,Z5474,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z6476 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z7400 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),Z5489,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6504,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z7419,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4836 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5708,Z1373,Z1373⟩,⟨Z2221,(R Z6775 u68 68),Z2221,Z2221⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7572,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,Z4933,Z663,Z663⟩,⟨(R Z1658 u94 94),(R (R Z5861 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6870 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z6204,Z1820,Z1820⟩,⟨(R u116 Z2589 116),Z7059,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1177,Z5599,Z1177,Z1177⟩,⟨Z2052,(R Z6584 u104 104),Z2052,Z2052⟩,⟨Z2837,Z7458,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4854 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5740,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,(R (R Z6799 u68 68) u82 82),Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7613 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4995,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,(R Z5964 u68 68),Z1712,Z1712⟩,⟨(R (R Z2450 u109 109) u127 127),Z6894,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3427,Z7769,Z3427,Z3427⟩⟩,⟨⟨Z956,Z5271,Z956,Z956⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨(R u116 Z2647 116),Z7179,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3691⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4749 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1222,Z5634,Z1222,Z1222⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨Z2878,(R Z7513 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4872 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2273,(R Z6825 u68 68),Z2273,Z2273⟩,⟨(R u126 Z3195 126),(R Z7662 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5020 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨Z2493,Z6928,Z2493,Z2493⟩,⟨Z3505,(R Z7803 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z1038 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1925,(R Z6356 u82 82),Z1925,Z1925⟩,⟨(R u116 Z2704 116),(R Z7267 u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4802 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5663,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u122 122),(R Z6725 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2941 57),(R Z7542 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z4896 u12 12) u76 76),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5805,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2310 45),(R Z6848 u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5053 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1788 u3 3),Z6120,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2541 121),(R Z6987 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R Z7843 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1099,(R (R Z5453 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1968,Z6424,Z1968,Z1968⟩,⟨Z2761,(R Z7353 u28 28),Z2761,Z2761⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3859,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6524,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2806 126),Z7440,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4840 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5713,Z1378,Z1378⟩,⟨Z2225,(R Z6782 u68 68),Z2225,Z2225⟩,⟨(R u57 Z3021 57),(R Z7588 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z675,Z4954,Z675,Z675⟩,⟨(R u1 Z1672 1),Z5869,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6878 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z7750 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z853 65),Z5251,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6220,Z1827,Z1827⟩,⟨Z2625,Z7069,Z2625,Z2625⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4734 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1189 20),Z5608,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2056,Z6600,Z2056,Z2056⟩,⟨Z2852,(R Z7469 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1461 29),Z5745,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2247,(R (R Z6805 u68 68) u82 82),Z2247,Z2247⟩,⟨(R u116 Z3102 116),Z7629,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z705,Z5003,Z705,Z705⟩,⟨Z1729,(R Z5980 u68 68),Z1729,Z1729⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5276 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u45 Z1888 45),(R Z6296 u82 82),(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2655,(R (R Z7205 u28 28) u82 82),Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨Z289,(R (R Z4772 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1229 u84 84),Z5640,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,Z6700,Z2159,Z2159⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7518 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4883 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1558,(R (R Z5773 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2280,(R Z6832 u68 68),Z2280,Z2280⟩,⟨(R u126 Z3202 126),(R Z7690 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z6048 u82 82),Z1756,Z1756⟩,⟨Z2503,Z6937,Z2503,Z2503⟩,⟨Z3524,Z7812,Z3524,Z3524⟩⟩,⟨⟨Z1056,Z5310,Z1056,Z1056⟩,⟨Z1936,(R Z6372 u82 82),Z1936,Z1936⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7283 u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4808 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5671 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2189,(R Z6733 u68 68),Z2189,Z2189⟩,⟨(R u121 Z2954 121),(R Z7549 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1638,(R (R Z5815 u63 63) u127 127),Z1638,Z1638⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z6853 u68 68),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3326,Z7729,Z3326,Z3326⟩⟩,⟨⟨Z798,Z5209,Z798,Z798⟩,⟨Z1794,Z6144,Z1794,Z1794⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨Z1106,Z5458,Z1106,Z1106⟩,⟨(R Z1973 u104 104),Z6448,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2769,Z7367,Z2769,Z2769⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z5506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z6548 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),(R Z7446 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4845 u12 12) u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1389,(R (R Z5724 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2232,(R (R Z6788 u68 68) u104 104),Z2232,Z2232⟩,⟨(R u121 Z3046 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,Z4981,Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5874 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u45 Z2402 45),Z6886,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3386,(R Z7755 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z868 20),Z5258,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1836,(R Z6240 u82 82),Z1836,Z1836⟩,⟨(R Z2635 u52 52),Z7078,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4740 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z5614,Z1197,Z1197⟩,⟨(R u57 Z2093 57),Z6616,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2863,(R Z7494 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4863 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5749 u63 63) u127 127),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2254,(R Z6811 u68 68),Z2254,Z2254⟩,⟨(R u116 Z3115 116),(R Z7644 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5996 u68 68),Z1740,Z1740⟩,⟨Z2472,Z6909,Z2472,Z2472⟩,⟨Z3470,Z7783,Z3470,Z3470⟩⟩,⟨⟨(R u20 Z973 20),Z5294,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1903,(R Z6312 u28 28),Z1903,Z1903⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,Z3716⟩⟩,⟨⟨⟨Z293,(R (R Z4777 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1234 u84 84),Z5650,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2166,(R Z6716 u68 68),Z2166,Z2166⟩,⟨(R u116 Z2909 116),(R (R Z7525 u28 28) u82 82),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z535,(R (R Z4887 u12 12) u76 76),Z535,Z535⟩,⟨(R Z1600 u93 93),(R (R Z5785 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2291 u76 76),(R (R Z6839 u28 28) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3302 126),(R Z7694 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5041 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z6068,Z1760,Z1760⟩,⟨Z2507,(R Z6950 u82 82),Z2507,Z2507⟩,⟨Z3550,Z7822,Z3550,Z3550⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5432,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1945,(R Z6392 u82 82),Z1945,Z1945⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7298,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4827 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨Z2204,(R Z6756 u68 68),Z2204,Z2204⟩,⟨(R u121 Z2958 121),(R (R Z7557 u82 82) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4922,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1649,(R (R Z5846 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u62 (R u45 Z2356 45) 62),(R (R Z6858 u68 68) u104 104),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,⟨Z3337,(R Z7735 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z805 u76 76),Z5215,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1808,Z6172,Z1808,Z1808⟩,⟨Z2560,Z7015,Z2560,Z2560⟩,Z3617⟩,⟨⟨(R Z1126 u94 94),Z5468,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨(R u62 Z2774 62),(R Z7378 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u71 Z1171 71),Z5591,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R Z6568 u28 28),Z2042,Z2042⟩,⟨Z2821,(R Z7450 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4849 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨Z2238,(R (R Z6794 u68 68) u82 82),Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z7602,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z691,Z4989,Z691,Z691⟩,⟨(R u65 Z1701 65),Z5910,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,Z6890,Z2432,Z2432⟩,⟨Z3415,(R (R Z7762 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u20 Z922 20),Z5264,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u116 Z1847 116),(R Z6256 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2643 116),(R Z7163 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3675⟩⟩,⟨⟨⟨Z247,(R (R Z4745 u12 12) u76 76),Z247,Z247⟩,⟨Z1206,Z5619,Z1206,Z1206⟩,⟨(R u121 Z2119 121),Z6644,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2874,(R Z7503 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5754,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2267 u12 12),(R Z6817 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 Z3191 62),(R Z7651 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z6012 u68 68) u104 104),Z1746,Z1746⟩,⟨Z2481,Z6919,Z2481,Z2481⟩,⟨Z3475,Z7791,Z3475,Z3475⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5300,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z6332 u104 104),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u116 Z2697 116),(R Z7256 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4781 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5656,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2175,(R Z6720 u68 68),Z2175,Z2175⟩,⟨(R u116 Z2922 116),(R Z7536 u82 82),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4891 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),Z5798,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2299 45),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3306 126),Z7705,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z774,(R (R Z5046 u63 63) u127 127),Z774,Z774⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z6973,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3589,Z7831,Z3589,Z3589⟩⟩,⟨⟨Z1079,Z5443,Z1079,Z1079⟩,⟨Z1955,(R Z6409 u28 28),Z1955,Z1955⟩,⟨(R Z2741 u61 61),(R Z7312 u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4832 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,Z5702,Z1368,Z1368⟩,⟨Z2216,(R Z6764 u68 68),Z2216,Z2216⟩,⟨(R u121 Z2962 121),(R Z7563 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z655,Z4927,Z655,Z655⟩,⟨(R Z1653 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2364 62),(R (R Z6864 u68 68) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z7740 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z809 u76 76),Z5236,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u67 67),Z6188,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2581 u52 52),(R Z7030 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3632⟩,⟨⟨(R u7 Z1132 7),Z5475,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6484,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),(R Z7407 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1143 7),Z5491,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z7420,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z5710,Z1374,Z1374⟩,⟨Z2222,(R Z6778 u68 68),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z664,Z4934,Z664,Z664⟩,⟨Z1659,(R (R Z5862 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2388 126),(R Z6873 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,(R Z7745 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6208,Z1822,Z1822⟩,⟨(R u116 Z2598 116),(R Z7063 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z5601,Z1182,Z1182⟩,⟨Z2053,Z6588,Z2053,Z2053⟩,⟨(R Z2849 u63 63),Z7461,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4855 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1450 29),Z5741,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2243,(R (R Z6800 u68 68) u82 82),Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7614,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4998,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R Z5968 u68 68),Z1723,Z1723⟩,⟨(R (R Z2451 u109 109) u127 127),Z6895,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3428,(R Z7771 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z958,Z5272,Z958,Z958⟩,⟨(R u45 Z1876 45),(R Z6276 u104 104),(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u116 Z2648 116),Z7185,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3694⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1223,Z5636,Z1223,Z1223⟩,⟨Z2141,Z6672,Z2141,Z2141⟩,⟨Z2881,(R Z7515 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4873 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u29 Z1554 29),Z5770,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2274,(R (R Z6829 u28 28) u68 68),Z2274,Z2274⟩,⟨(R u126 Z3197 126),Z7663,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z739 71),Z5025,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z6036,Z1753,Z1753⟩,⟨Z2499,(R Z6932 u82 82),Z2499,Z2499⟩,⟨Z3512,Z7804,Z3512,Z3512⟩⟩,⟨⟨(R Z1046 u5 5),Z5307,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1928,(R Z6360 u82 82),Z1928,Z1928⟩,⟨(R u116 Z2706 116),Z7268,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4803 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),Z5665,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2186 u122 122),(R (R Z6726 u68 68) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7543 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u45 (R u29 Z609 29) 45),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u45 Z2313 45),(R Z6849 u68 68),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3320,Z7719,Z3320,Z3320⟩⟩,⟨⟨Z787,Z5054,Z787,Z787⟩,⟨(R Z1790 u3 3),Z6124,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2542 121),Z6988,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z7847 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1100,Z5454,Z1100,Z1100⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨Z2764,(R Z7354 u28 28),Z2764,Z2764⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2807 126),Z7441,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4842 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5714,Z1384,Z1384⟩,⟨Z2226,(R (R Z6783 u28 28) u68 68),Z2226,Z2226⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z676,Z4960,Z676,Z676⟩,⟨(R u1 Z1675 1),(R (R Z5870 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),(R Z6880 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z7751 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z6224,Z1829,Z1829⟩,⟨Z2630,(R Z7072 u28 28),Z2630,Z2630⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4736 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,Z5610,Z1191,Z1191⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨Z2855,(R Z7474 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4859 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1464 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2248,(R Z6806 u68 68),Z2248,Z2248⟩,⟨(R u116 Z3105 116),(R Z7633 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z707 7),Z5005,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5984 u68 68),Z1734,Z1734⟩,⟨Z2459,Z6900,Z2459,Z2459⟩,⟨Z3456,(R Z7777 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5281,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1894 u5 5),Z6300,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩,Z3710⟩⟩,⟨⟨⟨Z290,(R (R Z4773 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1230 u84 84),(R (R Z5642 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2160,Z6708,Z2160,Z2160⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7522 u28 28) u82 82),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4884 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1559,(R (R Z5778 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2282,(R Z6833 u68 68),Z2282,Z2282⟩,⟨(R u126 Z3207 126),(R Z7691 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5038,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z6052,Z1757,Z1757⟩,⟨(R Z2504 u104 104),(R Z6941 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3525,Z7814,Z3525,Z3525⟩⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5311 u63 63) u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1937,(R Z6376 u82 82),Z1937,Z1937⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z7293 u82 82),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4811 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5673,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2194,(R Z6744 u68 68),Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R Z7551 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4901 u12 12) u76 76),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1639,(R (R Z5816 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2348,(R Z6855 u68 68),Z2348,Z2348⟩,⟨Z3328,Z7731,Z3328,Z3328⟩⟩,⟨⟨Z799,Z5210,Z799,Z799⟩,⟨Z1799,Z6148,Z1799,Z1799⟩,⟨(R u121 Z2550 121),(R Z6997 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3614⟩,⟨⟨Z1118,Z5459,Z1118,Z1118⟩,⟨(R Z1974 u104 104),Z6452,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,Z7370,Z2770,Z2770⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),(R (R Z6552 u28 28) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2815 126),(R Z7447 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R (R Z4846 u12 12) u76 76),Z387,Z387⟩,⟨Z1390,Z5732,Z1390,Z1390⟩,⟨Z2233,(R Z6789 u68 68),Z2233,Z2233⟩,⟨(R u121 Z3047 121),(R Z7593 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨(R u65 Z1695 65),Z5890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u45 Z2403 45),(R Z6887 u82 82),(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨Z3388,(R Z7756 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z877 20),Z5261,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1839 u52 52),Z6244,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2637 u52 52),(R Z7097 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4741 u12 12) u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u20 Z1199 20),Z5615,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6628,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2864,(R Z7497 u82 82),Z2864,Z2864⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4864 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5750,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2256,(R Z6812 u68 68),Z2256,Z2256⟩,⟨(R u116 Z3117 116),(R (R Z7647 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z6000 u68 68),Z1741,Z1741⟩,⟨(R Z2475 u64 64),Z6911,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3471,(R Z7787 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z976 20),Z5295,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1918 u109 109),Z6316,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u116 Z2693 116),(R Z7250 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3725⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4778 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1235,(R (R Z5651 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2169,(R (R Z6717 u68 68) u82 82),Z2169,Z2169⟩,⟨(R u116 Z2911 116),(R (R Z7527 u28 28) u82 82),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z538,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),(R (R Z6840 u28 28) u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3303 126),(R Z7696 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z754,Z5042,Z754,Z754⟩,⟨Z1761,Z6076,Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R (R Z6954 u82 82) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7823 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z5433,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1948,(R Z6400 u82 82),Z1948,Z1948⟩,⟨Z2719,Z7299,Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4828 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1359,(R (R Z5692 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2206,(R Z6757 u68 68),Z2206,Z2206⟩,⟨(R u121 Z2959 121),(R (R Z7558 u82 82) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨Z1650,(R (R Z5849 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z6859 u68 68),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,⟨Z3339,(R (R Z7736 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z806 u76 76),Z5217,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u67 67),Z6176,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2566,(R Z7017 u104 104),Z2566,Z2566⟩,Z3618⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5470,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1981 7),Z6468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),(R Z7383 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),Z5596,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z6572,Z2044,Z2044⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4850 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),(R (R Z5737 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2239,(R (R Z6795 u68 68) u82 82),Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z7605,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z693,(R (R Z4990 u63 63) u127 127),Z693,Z693⟩,⟨(R u65 Z1703 65),Z5918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2434,(R Z6891 u28 28),Z2434,Z2434⟩,⟨Z3422,(R Z7763 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z926 20),Z5265,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u116 Z1852 116),Z6260,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2644 116),Z7173,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3677⟩⟩,⟨⟨⟨Z267,(R (R Z4746 u12 12) u76 76),Z267,Z267⟩,⟨Z1210,(R (R Z5624 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z6652,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2875 u127 127),(R (R Z7507 u82 82) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4869 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1515 62),Z5758,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2269,(R Z6818 u68 68),Z2269,Z2269⟩,⟨(R u62 Z3192 62),Z7654,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z6016 u68 68),Z1749,Z1749⟩,⟨Z2486,(R Z6922 u28 28),Z2486,Z2486⟩,⟨Z3500,Z7793,Z3500,Z3500⟩⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u109 109),Z6340,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u116 Z2698 116),Z7262,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3735⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4782 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5658,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2177,(R (R Z6721 u28 28) u68 68),Z2177,Z2177⟩,⟨(R Z2928 u104 104),(R Z7538 u82 82),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4892 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5800,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u45 Z2302 45),(R (R Z6844 u28 28) u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3315 u127 127),(R Z7707 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z779 u12 12),Z5049,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,Z6100,Z1771,Z1771⟩,⟨(R u57 Z2525 57),Z6974,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3591,(R Z7834 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1082,Z5445,Z1082,Z1082⟩,⟨Z1957,(R Z6412 u28 28),Z1957,Z1957⟩,⟨(R Z2744 u61 61),(R Z7319 u82 82),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4833 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5704 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2217,(R Z6766 u68 68),Z2217,Z2217⟩,⟨(R u121 Z2963 121),(R Z7565 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨(R Z1654 u94 94),Z5857,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2365 62),(R Z6865 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z810 u76 76),Z5237,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u67 67),Z6192,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2582 u52 52),(R Z7054 u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3633⟩,⟨⟨(R u7 Z1135 7),Z5476,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),(R Z7408 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),Z5492,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6512,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),Z7430,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4838 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z5711,Z1375,Z1375⟩,⟨Z2223,(R (R Z6779 u68 68) u82 82),Z2223,Z2223⟩,⟨Z3018,Z7581,Z3018,Z3018⟩⟩,⟨⟨Z666,Z4935,Z666,Z666⟩,⟨(R u1 Z1663 1),(R (R Z5865 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R (R Z6874 u68 68) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z7748 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),Z5245,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z6212,Z1823,Z1823⟩,⟨(R (R Z2611 u82 82) u122 122),Z7064,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1183 20),Z5604,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2054,Z6589,Z2054,Z2054⟩,⟨(R Z2850 u63 63),(R Z7463 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4856 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1455 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2244,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7623 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5001 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,(R Z5972 u68 68),Z1724,Z1724⟩,⟨(R Z2452 u127 127),(R Z6896 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3430,Z7772,Z3430,Z3430⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5273,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u45 Z1879 45),Z6284,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u116 Z2649 116),(R Z7192 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩⟩,⟨⟨⟨Z287,(R (R Z4769 u12 12) u76 76),Z287,Z287⟩,⟨Z1224,(R (R Z5637 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2151,(R Z6680 u104 104),Z2151,Z2151⟩,⟨Z2888,(R Z7516 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z493,(R (R Z4874 u12 12) u76 76),Z493,Z493⟩,⟨(R u29 Z1555 29),Z5771,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2276,(R Z6830 u68 68),Z2276,Z2276⟩,⟨(R u126 Z3198 126),Z7686,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z740 71),Z5027,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R Z2501 u104 104),Z6933,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3519,(R Z7808 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z1050,Z5308,Z1050,Z1050⟩,⟨Z1931,(R (R Z6364 u28 28) u82 82),Z1931,Z1931⟩,⟨(R u116 Z2709 116),(R Z7273 u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4806 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5666,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z6727 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2947 57),(R (R Z7547 u82 82) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u45 (R u29 Z615 29) 45),(R (R Z4898 u12 12) u76 76),(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5810 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u45 Z2316 45) u61 61),(R (R Z6851 u68 68) u104 104),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3321,(R Z7723 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z788,(R (R Z5055 u63 63) u127 127),Z788,Z788⟩,⟨(R Z1791 u3 3),Z6128,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2544 121),(R Z6993 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨Z1102,Z5455,Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R Z6432 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2766,(R (R Z7357 u28 28) u104 104),Z2766,Z2766⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z6536 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2809 126),(R Z7444 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4843 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R (R Z5716 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2228,(R Z6785 u68 68),Z2228,Z2228⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z678,Z4964,Z678,Z678⟩,⟨(R u65 Z1689 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u109 109),Z6884,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3384,(R Z7753 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z5255,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z6232,Z1831,Z1831⟩,⟨Z2632,Z7073,Z2632,Z2632⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4738 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1193 20),Z5612,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2086 57),Z6608,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,(R Z7479 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4861 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5747,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2250,(R (R Z6808 u28 28) u68 68),Z2250,Z2250⟩,⟨(R u116 Z3106 116),Z7634,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z710 7),Z5006,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z5988 u68 68),Z1735,Z1735⟩,⟨Z2461,Z6901,Z2461,Z2461⟩,⟨Z3458,Z7778,Z3458,Z3458⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5284 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1898,Z6304,Z1898,Z1898⟩,⟨Z2658,(R Z7228 u28 28),Z2658,Z2658⟩,Z3712⟩⟩,⟨⟨⟨Z291,(R (R Z4774 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1231 u84 84),(R (R Z5646 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2161,(R Z6713 u68 68),Z2161,Z2161⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7523 u28 28) u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4885 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u29 Z1564 29),(R (R Z5782 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2285,(R (R Z6834 u68 68) u104 104),Z2285,Z2285⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7692 u28 28) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5039,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨(R Z2505 u104 104),Z6942,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3528,(R Z7818 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z1072 u69 69),(R (R Z5312 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1939,(R Z6380 u82 82),Z1939,Z1939⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7294,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5678,Z1341,Z1341⟩,⟨Z2196,(R Z6748 u68 68),Z2196,Z2196⟩,⟨(R u121 Z2956 121),(R Z7553 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1640,Z5838,Z1640,Z1640⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z6856 u68 68),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,⟨Z3333,(R Z7733 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z800,Z5211,Z800,Z800⟩,⟨Z1802,Z6160,Z1802,Z1802⟩,⟨(R u121 Z2551 121),(R Z7000 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5462,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1975,(R Z6456 u28 28),Z1975,Z1975⟩,⟨Z2771,Z7371,Z2771,Z2771⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z6556 u28 28),Z2038,Z2038⟩,⟨(R u126 Z2816 126),(R (R Z7448 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4847 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5733,Z1391,Z1391⟩,⟨Z2236,(R Z6790 u68 68),Z2236,Z2236⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z687,Z4985,Z687,Z687⟩,⟨(R u65 Z1698 65),Z5894,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u45 Z2405 45),Z6888,(R u45 Z2405 45),(R u45 Z2405 45)⟩,⟨Z3390,(R (R Z7759 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z917,Z5262,Z917,Z917⟩,⟨(R Z1842 u52 52),Z6248,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2640 116),(R Z7158 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4742 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1200 20),(R (R Z5616 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2112 121),Z6632,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2872 u127 127),(R Z7501 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4865 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5751 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2259,(R (R Z6813 u68 68) u104 104),Z2259,Z2259⟩,⟨(R Z3120 u122 122),(R Z7648 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5011 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z6004 u68 68),Z1743,Z1743⟩,⟨(R Z2477 u64 64),(R Z6912 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3472,(R Z7788 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5297 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6324,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u116 Z2694 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3727⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4779 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5652 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2171,(R Z6718 u68 68),Z2171,Z2171⟩,⟨Z2913,(R (R Z7530 u28 28) u82 82),Z2913,Z2913⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4889 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5788 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R (R Z6841 u28 28) u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3304 126),Z7701,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨Z1762,Z6080,Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z6955 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7824 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z1076,Z5437,Z1076,Z1076⟩,⟨Z1949,Z6404,Z1949,Z1949⟩,⟨Z2735,(R Z7302 u104 104),Z2735,Z2735⟩,Z3776⟩⟩,⟨⟨⟨Z334,(R (R Z4829 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R Z5697 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R (R Z6759 u68 68) u104 104),Z2207,Z2207⟩,⟨(R u121 Z2960 121),(R (R Z7560 u82 82) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z653,Z4925,Z653,Z653⟩,⟨Z1651,(R (R Z5851 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u62 Z2360 62),(R Z6860 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z7737 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z807 u76 76),Z5218,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1814 u67 67),(R Z6180 u82 82),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2570,(R Z7022 u104 104),Z2570,Z2570⟩,Z3619⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5472 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1984 7),Z6472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),(R Z7398 u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1174 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z6576,Z2047,Z2047⟩,⟨Z2826,(R Z7456 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4852 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),Z5738,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2240,(R (R (R Z6796 u28 28) u68 68) u82 82),Z2240,Z2240⟩,⟨(R Z3069 u127 127),(R Z7607 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z696,Z4991,Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z5956 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6892,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3424,(R Z7765 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z943 u3 3),Z5266,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u116 Z1858 116),Z6264,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2645 116),(R Z7174 u82 82),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3689⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4747 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1212,Z5632,Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R Z6656 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2876 u127 127),(R Z7508 u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z484,(R (R Z4870 u12 12) u76 76),Z484,Z484⟩,⟨(R u62 Z1516 62),Z5759,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2270,(R (R Z6819 u28 28) u68 68),Z2270,Z2270⟩,⟨(R u62 Z3193 62),Z7656,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z725 7),Z5018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z6020 u68 68),Z1750,Z1750⟩,⟨Z2487,Z6923,Z2487,Z2487⟩,⟨Z3501,(R Z7798 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z1027,(R (R Z5302 u63 63) u127 127),Z1027,Z1027⟩,⟨(R (R Z1923 u69 69) u109 109),Z6348,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u116 Z2700 116),Z7265,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5659,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2180,(R Z6723 u68 68),Z2180,Z2180⟩,⟨(R u57 Z2939 57),(R Z7539 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1606,(R (R Z5801 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2304 45),(R (R Z6845 u28 28) u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5050 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,Z6104,Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z6978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z7836 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z1088,Z5447,Z1088,Z1088⟩,⟨Z1959,Z6416,Z1959,Z1959⟩,⟨Z2748,(R Z7322 u28 28),Z2748,Z2748⟩,Z3783⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4834 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,(R (R Z5706 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2219,(R (R Z6769 u28 28) u68 68),Z2219,Z2219⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7568 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z658,Z4931,Z658,Z658⟩,⟨(R Z1655 u94 94),Z5858,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2367 62),(R Z6866 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,(R Z7742 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨Z1818,(R Z6196 u28 28),Z1818,Z1818⟩,⟨(R Z2586 u52 52),Z7055,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3635⟩,⟨⟨(R u7 Z1137 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z6496 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z7412,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38063 ok38063)
