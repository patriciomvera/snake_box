import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 855775192826560548) (lf 90117)) (node (lf 15100813457) (lf 8265060165114212745244) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 1008918473831350348) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 720650709586149384) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3539325) (lf 118758396592166) (lf 221195)) (node (lf 26941055082509) (lf 1080981565829988392) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150666050922397696102) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 81373255860236) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 963870384875814966) (lf 8781541996272953114686) (lf 10134659219)) (node (lf 1507476) (lf 8412724198492798189612) (lf 1507476) (lf 1507476)) (node (lf 1777753) (lf 1130531059885998102) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7010483405318030360596) (lf 16577650871) (lf 16577650871))) (node (node (lf 981870491076804746) (lf 1035953267681312868) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356260897) (lf 8265060184905422045248) (lf 35738356260897) (lf 35738356260897)) (node (lf 123710025162911) (lf 1130512369932877872) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 7969714100451206758426) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138823) (lf 3473755) (lf 1044931877552914468) (lf 1138823)) (node (lf 10773096719422698307588) (lf 123155772080156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259986953) (lf 119861129461846) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 6272640657369000624136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 1026906486007955484) (lf 1044936280029069354) (lf 112710479093893)) (node (lf 4228243499) (lf 1080989262411497512) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 138001058430984) (lf 13893198023) (lf 13893198023)) (node (lf 131957436039342) (lf 7453205258689818394636) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10256632915856606773254) (lf 963875882433953856) (lf 118760544075846) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 1130494776672829472) (lf 16711885015) (lf 16711885015)) (node (lf 893021) (lf 107762072190996) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 1106026) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027619828400288) (lf 119859653066816) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490649) (lf 1130514569895690302) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227941) (lf 882806692369694746) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 15972810788) (lf 1409392645)) (node (lf 819750800901554310) (lf 1008900880973791272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258756) (lf 1008926170412744794) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404901) (lf 828759097586614280) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187975) (lf 119856096297000) (lf 7453376415266868084784) (lf 1187975)) (node (lf 35737416605737) (lf 7896026213243641315372) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1130507969470382092) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541424) (lf 7231889365801174908940) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14563942551) (lf 1008916276754251848) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 112162400469046) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 138001863180324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 909809593067274262) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 6715389547731715719196) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130522267282505802) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 747685501624156192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3252619) (lf 972878685722574886) (lf 1122439)) (node (lf 58827026571307) (lf 1035933474257109032) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813212455107) (lf 1080987063388291168) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173291) (lf 107761266884616) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 2214731789) (lf 864785690750451723) (lf 1044943977549987910) (lf 2214731789)) (node (lf 1080969475564880044) (lf 105564659515436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 108861046964236) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429716) (lf 1008923973604081750) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094009373) (lf 8855464076158700388406) (lf 4094009373) (lf 4094009373)) (node (lf 15101305051) (lf 1130525563401519142) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 999900282413105174) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 8855256896282189807644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649892996) (lf 9150611991234194735176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15571132642) (lf 76974940848136) (lf 15571132642) (lf 15571132642)) (node (lf 3375425) (lf 909828290536620064) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3391821) (lf 972868784883023908) (lf 548871)) (node (lf 2617548835) (lf 112160655638556) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1026932872340865100) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 7305631303900850290696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 105562176487435) (lf 8560289140584953397286) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 119853881704488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990904631520952460) (lf 16107044970) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929839) (lf 82472767504396) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 1026920779927552054) (lf 122058542137406) (lf 12013756563)) (node (lf 30239992635415) (lf 1026915280154820652) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 909808493555646484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702560) (lf 8855355995265201438784) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926708973726) (lf 1130525564072607792) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1507364) (lf 1204363)) (node (lf 30239321546787) (lf 1035913683316555804) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 8855446079352376918102) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 7305658325498614562824) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 8781541985277836836906) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1080990361923141672) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 16845438984) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 909804095509135372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517546408279781031942) (lf 1035933476740448320) (lf 8191327255104513048646) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 1130507970812559392) (lf 16711885001) (lf 16711885001)) (node (lf 2105595) (lf 122055723565076) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 16107266160) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570617411) (lf 9150593972437638709312) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441441) (lf 1130534361105285182) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 999900282681540634) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 7305676356389798494246) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 864791188308672552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258696) (lf 1035947768177016922) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 8560081958509419560968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302667) (lf 126452897726504) (lf 122057602613296) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 8855256905078282829868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241853509) (lf 1130525561656688652) (lf 6241853509) (lf 6241853509)) (node (lf 974899) (lf 96766418878476) (lf 974899) (lf 974899))) (node (node (lf 10805747849) (lf 1117002667811340360) (lf 10805747849) (lf 10805747849)) (node (lf 4093992987) (lf 117659958689846) (lf 4093992987) (lf 4093992987)) (node (lf 9224371956382669815962) (lf 138003608223780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 91269531746326) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 6778626117) (lf 8265105225299742343240) (lf 6778626117) (lf 6778626117)) (node (lf 15504007331) (lf 16846094424) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 6494001599448057430048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7305766428382346068006) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1026930672914726952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 136354475212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 8191246156226359771144) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288604689) (lf 981879282806915079) (lf 14497022040) (lf 3288604689)) (node (lf 1080969475564863632) (lf 8412634126500250615852) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511405016791359471638) (lf 137998775910422) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 126456051843126) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101304989) (lf 138001058709546) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 7527136358968959959068) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1080973869248757832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7453340377673756033056) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 101166478606372) (lf 286739)) (node (lf 6644097059) (lf 8486484144393913319452) (lf 6644097059) (lf 6644097059)) (node (lf 8486466157489772093574) (lf 8855473095452583051340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 792708304429416456) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217707533) (lf 819740903148535836) (lf 7010555475006696325162) (lf 42334217707533)) (node (lf 11611226252) (lf 1026943867054456872) (lf 11611226252) (lf 11611226252)) (node (lf 120960037978252) (lf 1130484879457419272) (lf 120960037978252) (lf 120960037978252)) (node (lf 110620845065368920025317422) (lf 7010456379322219577356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312403) (lf 1116992772475125814) (lf 108864805060676) (lf 10537312403)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967257) (lf 1130507970409906202) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185273) (lf 7969759133148945661972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 1080990363735162982) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691323553) (lf 8265105220901695832128) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 138001998348358) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 6494019610548032061466) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3375461) (lf 909834881834975268) (lf 1597587)) (node (lf 56628003266595) (lf 1116978477548781596) (lf 56628003266595) (lf 56628003266595)) (node (lf 128106595147973) (lf 8855464093750886432854) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227497) (lf 8781397851398063046664) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385041) (lf 94567060045864) (lf 855785096081817648) (lf 385041)) (node (lf 16040468655) (lf 136347495776296) (lf 16040468655) (lf 16040468655)) (node (lf 712787) (lf 1130484879725854732) (lf 712787) (lf 712787)) (node (lf 1657386792662138928) (lf 6494001588452941152268) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118209782145171) (lf 1116998269764829248) (lf 122059347443786) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9150485880549023481910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130522264463933472) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 7453178242589612261398) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084556) (lf 819740897712603164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 125357211287616) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564941984) (lf 1130525565414785092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 8191210137324945391642) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 7010555472807673069606) (lf 13221601413)) (node (lf 26940786663433) (lf 100062672109608) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 136354072559706) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835899593) (lf 972878683709308936) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433735) (lf 131950724382760) (lf 12752191550) (lf 1433735)) (node (lf 106114751783085) (lf 7896071249239915102252) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257321074708) (lf 1130491477332590612) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1666396739890462770) (lf 909828289194442764) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563844233) (lf 1035940073810214988) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371881738282) (lf 119858981978166) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241869901) (lf 1130500274633703462) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 828759098526138390) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 774704904928591900) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 9150566955237920948296) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162520133) (lf 1130525566756962392) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 91270202834976) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 8781505954281794551846) (lf 79791760605864921497911300)) (node (lf 95668988559498) (lf 13422362664) (lf 95668988559498) (lf 95668988559498)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 118756383326216) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805715081) (lf 94567328989228) (lf 1044953873154637912) (lf 10805715081)) (node (lf 1466531) (lf 112161729380396) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 138001058545686) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 828747003763834900) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107144219) (lf 119856096428122) (lf 6107144219) (lf 6107144219)) (node (lf 864796144030826654) (lf 7527172407557188288576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1130514568553513002) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 122055857782806) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 8486367050803601473564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 131954818023496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 82472499068936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 108862389141536) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 101166881308708) (lf 1138821)) (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 131955086458956) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 9127100424) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 963856091224653852) (lf 909828291207708714) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 137997836386312) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 6125039685380314759180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220741) (lf 900825483422728203) (lf 127556503011396) (lf 1220741)) (node (lf 105015777091763) (lf 131952938975276) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930391) (lf 16845586458) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 12349243412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537050976269) (lf 15435874315) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194036617376) (lf 117660629778496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457315872) (lf 138003608961118) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 7969759136447480545306) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3506533) (lf 1071965570347876388) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 819749693805658152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 1117010363385987158) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 7453250292487068925960) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 105562444922920) (lf 7453340386469849055280) (lf 647199)) (node (lf 12819226791) (lf 16643981352) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 137998104821772) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 8560036924712169029644) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416376981) (lf 12886040640) (lf 127557845188696) (lf 12416376981)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 138000118136868) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952513) (lf 7305631311597431685142) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214846491) (lf 85769020833820) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1080969471202246720) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1130525565549002822) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 108861986488346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3482023) (lf 8560081975002093977638) (lf 73735)) (node (lf 57727649128485) (lf 918839882200645672) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979607107) (lf 1035951066711900256) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 7453340364479616499720) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695919) (lf 1105960) (lf 1044942878038360132) (lf 1695919)) (node (lf 132504104607917) (lf 8486367059599694495788) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 1130507970007253012) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 7453367388276404027404) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 1117004867103031372) (lf 14564139169) (lf 14564139169)) (node (lf 499757) (lf 8855446061760190873654) (lf 499757) (lf 499757)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 7527091322972686172188) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649893058) (lf 123158724870216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13134568226422340206628) (lf 1130534363923857512) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3522875) (lf 7305703374689027883040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 8191246172719034187814) (lf 13490004101)) (node (lf 59926672416811) (lf 13690830888) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601153092) (lf 131956697071716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194637) (lf 8781695088973470040072) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 11543863340) (lf 108864402407486) (lf 1543675923)) (node (lf 12416606357) (lf 9150548925446248644652) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 1130514567211335702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 7969687075554907602964) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 123154631311456) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 9150485886046581620800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913148743045081579550) (lf 1130531061228175402) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223))) (node (node (lf 12953329821) (lf 105563585773596) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 9150566957436944203852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 7305604282303086018568) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 127554087092256) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 891803990382395428) (lf 155653)) (node (lf 15101075617) (lf 8412634117704157593628) (lf 15101075617) (lf 15101075617)) (node (lf 127008023060679) (lf 8855446073854818779212) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 6125039683181291503624) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3383707) (lf 122056931524646) (lf 352267)) (node (lf 33538393350157) (lf 1117010363385823272) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 131956831289446) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7969660049559096819724) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 963870385144250422) (lf 111063425695806) (lf 10403094675)) (node (lf 1499191) (lf 1008900881645305900) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130534358420930582) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 7453205263087864905748) (lf 2039929) (lf 2039929))) (node (node (lf 981871590588432522) (lf 1035953267949748324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 8412634137495366893632) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 1130514568956166192) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 8781370839695903424538) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1071953475719790628) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1026906484061798428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 8412724221582542372950) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 6494001586253917896712) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552835717) (lf 1035913685262712860) (lf 7453340383171314171946) (lf 112711552835717)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 87970325725196) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256777031044682629126) (lf 963875879145439243) (lf 122059079008326) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1130496975696117792) (lf 136904298930377) (lf 136904298930377)) (node (lf 892989) (lf 108861583835156) (lf 892989) (lf 892989))) (node (node (lf 86322065875085) (lf 1138794) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8412724209487914467392) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 16845881406) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 1071984262045827108) (lf 2483134469)) (node (lf 1035923583015338118) (lf 94565113888808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 123159932829786) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835916005) (lf 7305703361494888349704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 123154362794024) (lf 108863462883376) (lf 1302673)) (node (lf 62125695672361) (lf 8264961094718503436332) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1130512367516958732) (lf 14698569923) (lf 14698569923)) (node (lf 140753663492272) (lf 7453250294686092181516) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 12416376969) (lf 1008916277022687304) (lf 12416376969) (lf 12416376969)) (node (lf 2039993) (lf 8486466144289054965814) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675162) (lf 138001997414436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 10066624534) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 5167947843) (lf 8265060189303468556360) (lf 5167947843) (lf 5167947843)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 792721498568949792) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3375481) (lf 999900283486847014) (lf 1237127)) (node (lf 7181017131) (lf 1116998268757737512) (lf 7181017131) (lf 7181017131)) (node (lf 120410416455883) (lf 1117015860944126048) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564976683) (lf 8560172030501967134728) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 1071965575314260038) (lf 3288473613)) (node (lf 1080961229026328720) (lf 109962706092076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65427317907479) (lf 1130534358286712852) (lf 65427317907479) (lf 65427317907479)) (node (lf 1859763) (lf 111060070252556) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 1035945568885194763) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1130531060959739942) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 125357748158536) (lf 1630279) (lf 1630279)) (node (lf 127558718603460) (lf 7305577260705321746440) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408193) (lf 12349341728) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 1044926379994693668) (lf 155659)) (node (lf 2885984291) (lf 8412679153700431380508) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 8855464088253328293964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 7453205256490795139080) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1400971) (lf 126452897726475) (lf 8781650069469870669862) (lf 1400971)) (node (lf 97318390292621) (lf 1080983764853276712) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 16643981418) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897103) (lf 6125012663782550487052) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 127556100358206) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307046488) (lf 9932406804) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 33537319477275) (lf 15301959780) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 9150503900445091135552) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708908190) (lf 1130531061630828592) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 7010510430214329516058) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3440993) (lf 127555697704996) (lf 1335435)) (node (lf 30239724216359) (lf 8855473069064303984668) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123534404) (lf 9150593984532266614870) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273269289) (lf 91268592222216) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 111062083518506) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1117019159478976552) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 9395535884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 105560230330375) (lf 8560289158177139441734) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 1130512368859136032) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056413) (lf 127553281785876) (lf 2056413) (lf 2056413))) (node (node (lf 121506572181645) (lf 16644104312) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 123158187999296) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942040) (lf 1130514570298343492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 1071957876719599642) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 7453250308979743342630) (lf 10000343173)) (node (lf 26940786663461) (lf 963870381587218472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296242312) (lf 126458467762266) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835915977) (lf 8781442887394336833544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433739) (lf 126453166161960) (lf 8781695110963702595632) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 9150404810258172526636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973254165) (lf 1130534357749841932) (lf 5973254165) (lf 5973254165)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091))) (node (node (lf 12416458901) (lf 13422878792) (lf 12416458901) (lf 12416458901)) (node (lf 4228276251) (lf 8486484158687564480566) (lf 4228276251) (lf 4228276251)) (node (lf 1810525) (lf 138004279394340) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 6494019608349008805910) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 8264916049926136627228) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 963880278534307912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 16846143582) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 828753601639006240) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 7453340380972290916390) (lf 40134926016521)) (node (lf 783720904639398026) (lf 1035937872303685672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 8855473108646722584676) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164705535279146) (lf 8781541966586139164680) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 14899675230) (lf 9731940489)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1130494776001740822) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 8560262104693537964044) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080612379) (lf 14362435670) (lf 2080612379) (lf 2080612379)) (node (lf 4228309039) (lf 12214681654) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130507971483648042) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 108861718052886) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293649) (lf 7896071240443822080028) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630151028807) (lf 1117002666804592712) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 7969849211738563002400) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 972870983906312228) (lf 548883)) (node (lf 11476983971) (lf 981870487788011548) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1080976068272013388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 101164196855816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 819740903416971292) (lf 7453277332776530870314) (lf 42334217805837)) (node (lf 11812577420) (lf 1035951066443415592) (lf 11812577420) (lf 11812577420)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 7453178237092054122508) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220755) (lf 12214919222) (lf 111063828348996) (lf 1220755)) (node (lf 11437512784544503578662) (lf 1080958476085968940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 1130511268944838682) (lf 8120901705) (lf 8120901705)) (node (lf 136904835801273) (lf 96766955749396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025421) (lf 1117019160485757030) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115288670369) (lf 8412679173491640680512) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 138002266783818) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 828755800259641370) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3391845) (lf 909835981346619428) (lf 1597603)) (node (lf 56628540203047) (lf 10469851164) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 125358687682646) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 6494019600652427411464) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 94567328481320) (lf 12349472816) (lf 647185)) (node (lf 11745452199) (lf 868392) (lf 11745452199) (lf 11745452199)) (node (lf 745555) (lf 1130485979237498892) (lf 745555) (lf 745555)) (node (lf 1657386792527921200) (lf 828753600296828940) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7896026205551422750854) (lf 1116998270033264704) (lf 127556905664586) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 1130525562998865952) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 84672461881366) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 864776894657396764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1035933474525855808) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 1130534361507938372) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260715) (lf 8781505947684724785178) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 7305703377987562766374) (lf 13221666949)) (node (lf 57727649128487) (lf 1080963973643681832) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829040083011) (lf 1026943867457142880) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905372803273) (lf 1044936277747367944) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1695879) (lf 136348502523944) (lf 972881985465417790) (lf 1695879)) (node (lf 132503030849709) (lf 8043645201829859950636) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531274456344330260) (lf 1130494775867523092) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2056439) (lf 12349177868) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 112159515033676) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371881738266) (lf 8412724203990356328502) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 6241869853) (lf 138001058676774) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 7305703369191469744150) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 8855211860285916020764) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 119860189937736) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971973) (lf 1130534362850115672) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 8191102054232423186464) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 107763280150566) (lf 9740205152082650513412)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1117018059967381604) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 122054918258696) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456905) (lf 1080958477629521964) (lf 1071978769453793374) (lf 11879456905)) (node (lf 1466515) (lf 8265105209906579554348) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1130507970141470742) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 7010456383720266088468) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107160603) (lf 14630838362) (lf 6107160603) (lf 6107160603)) (node (lf 105565935550638) (lf 7896107289032050409536) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690034767) (lf 16845717546) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))) (node (node (lf 10805829789) (lf 864776897476165660) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 136352864600136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 6125012661583527231496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 111061412429856) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 891809487940616228) (lf 1204357)) (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 972852292208590856) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 12349423658) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 15033172008) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 6272613637970259607564) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10537312389) (lf 918839882200645639) (lf 130855037943876) (lf 10537312389)) (node (lf 105015777091751) (lf 136350985551916) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 1130525562596212762) (lf 15101272279) (lf 15101272279)) (node (lf 1121531562716496056) (lf 972878684514615316) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85837127663781805736280084) (lf 15436177510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119024) (lf 8265123235300205346880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401323098144) (lf 138004682702958) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277089) (lf 7010555466210603302938) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 13556596772) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 864785690750451752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502109321) (lf 14362165334) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 93467615510536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647215) (lf 109960491499560) (lf 7969849220534656024624) (lf 647215)) (node (lf 16040452263) (lf 7084369473998944649260) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1130494775330652172) (lf 6107586627) (lf 6107586627)) (node (lf 140753663541480) (lf 6494019602851450667020) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14563860629) (lf 918844284475113544) (lf 130856380121176) (lf 14563860629)) (node (lf 136902151184567) (lf 8412634131997808754742) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350227) (lf 138000520839204) (lf 122610379350227) (lf 122610379350227)) (node (lf 17248821441) (lf 87970996813846) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 1080949679992406044) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 12885770304) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1130531063107223622) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 111061009776666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3359091) (lf 891813892429758502) (lf 188423)) (node (lf 57727112224777) (lf 963875879145439272) (lf 57727112224777) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 8855473106447699329120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465800) (lf 104462731952136) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 13289062470) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 864785693569187884) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1130512368053829652) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 107761535320076) (lf 2056419) (lf 2056419))) (node (node (lf 14564139145) (lf 13691347020) (lf 14564139145) (lf 14564139145)) (node (lf 499741) (lf 9150593966940080570422) (lf 499741) (lf 499741)) (node (lf 761933) (lf 1130514568285077542) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 909828289865531414) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 7896026204447548293148) (lf 12819095703) (lf 12819095703)) (node (lf 918844288368394372) (lf 8486529204579442917448) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134550210374361710628) (lf 5682227753418909384712) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244351) (lf 96767761055776) (lf 3244351) (lf 3244351)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 8560181054193896308774) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1008923970718318632) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 136354743648356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 828743704692031500) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 864791193341919286) (lf 7969885257028256448574) (lf 1812111379)) (node (lf 1507506) (lf 117659287601196) (lf 1507506) (lf 1507506)) (node (lf 9076770979996205891734) (lf 16845553686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8781343814799604269076) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015575691422) (lf 109964048269376) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195735) (lf 1130534359763107882) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 8043681221830785957916) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497987) (lf 119860458373196) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608643271) (lf 7453178234893030866952) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 765703198936973348) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 909818389160312868) (lf 286725)) (node (lf 8265006124671624773776) (lf 918820093004709916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486173379) (lf 9150593979034708475980) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 6493974564656153624584) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 85770966892555) (lf 127554489745446) (lf 614411)) (node (lf 59926672416781) (lf 14362001448) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 136354877866086) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 5682272791614206427148) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 7969903271426765963326) (lf 10403111059)) (node (lf 34638307680295) (lf 8855446056262632734764) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 1130491477735243802) (lf 5973401673) (lf 5973401673)) (node (lf 1693419988264484952) (lf 87970862596116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1286173) (lf 1080989264223535204) (lf 1286173) (lf 1286173)) (node (lf 35738221944865) (lf 8486421113790339317824) (lf 35738221944865) (lf 35738221944865)) (node (lf 1008928926708973774) (lf 16845766704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 101165404815386) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3277151) (lf 108863999754276) (lf 1335431)) (node (lf 10773348921001831055364) (lf 8855464061865049227292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 8486511197877514797142) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243881) (lf 828753600028393480) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552966797) (lf 85771235967004) (lf 7969849217236121141290) (lf 112711552966797)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1130512367248523272) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 7969714092754625363980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10256777044238822162438) (lf 981890281211904064) (lf 127556637229126) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1130500274231050272) (lf 15101272265) (lf 15101272265)) (node (lf 761917) (lf 111060607123476) (lf 761917) (lf 761917))) (node (node (lf 121506572230797) (lf 1117024658312331376) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 8486511185782886891584) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 1130525565012131902) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 12349292570) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 828755801064947750) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1116987273641295912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 1026940568922259546) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608659657) (lf 96766150443016) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433745) (lf 125353386082344) (lf 111062486171696) (lf 1433745)) (node (lf 62126769446957) (lf 8412535047308448284716) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1130514566540247052) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 14563860617) (lf 1035937874786959432) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 8855401025763917086774) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 138002265882660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 7527046286976412385308) (lf 6375596059) (lf 6375596059)) (node (lf 5167980613) (lf 9150503904843137646664) (lf 5167980613) (lf 5167980613)) (node (lf 15369789603) (lf 1130531063375659082) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 909815090625413152) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1044936279760633894) (lf 1368199)) (node (lf 7181033515) (lf 12885426216) (lf 7181033515) (lf 7181033515)) (node (lf 120410282221763) (lf 15033253984) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 7453376393276635529224) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731785) (lf 900814492802809900) (lf 13557497930) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 7896125292435443646508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1130488178931875862) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 7969903243938975268876) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320429704) (lf 1080981567373705302) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362592311) (lf 1035927976967716918) (lf 4362592311) (lf 4362592311)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 100066027552796) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 9150620998433449492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369781444) (lf 7453151213295266594824) (lf 15369781444) (lf 15369781444)) (node (lf 3440961) (lf 972878685319921696) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 1071947978161569828) (lf 286731)) (node (lf 2886000675) (lf 117658213859356) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 125358016593996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 87970057289736) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1663115) (lf 131950455947275) (lf 8781695105466144456742) (lf 1663115)) (node (lf 11812577450) (lf 1117012562409111592) (lf 11812577450) (lf 11812577450)) (node (lf 120960038027404) (lf 136355548954736) (lf 120960038027404) (lf 120960038027404)) (node (lf 61030076833871) (lf 6272586616372495335436) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 100064887128118) (lf 8191327250706466537534) (lf 1220629)) (node (lf 65425170161703) (lf 125355869110316) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882121) (lf 1130500273828397082) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 91269397528596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129505521691) (lf 126452897759334) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 112163071557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 1130534360165761072) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 7453232287984164061210) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3490145) (lf 130854232637476) (lf 1597579)) (node (lf 56628540153895) (lf 126454307012636) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527523827993837576) (lf 123159664394326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 7969741112153366380552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980775231620) (lf 10470088732) (lf 7969903260431649685546) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 15435874344) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 1130531058946473992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 972854491231846412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429708439) (lf 105562445267008) (lf 8781650087062056714310) (lf 14429708439)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1130514567882424352) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 130851816718356) (lf 2105565) (lf 2105565))) (node (node (lf 720662262378037388) (lf 16644137080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97322144410151951708749891) (lf 1026926275271098432) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976714764448) (lf 16845930564) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 7453340374375221149722) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8781415882289246978086) (lf 13221568645)) (node (lf 22542605918217) (lf 1008906378532012072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 14630600794) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 909828288926007304) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695883) (lf 9329000488) (lf 891817192172601406) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 100067101294636) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531274456747098180) (lf 1130485979774369812) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 981896878281670732) (lf 14563942549) (lf 14563942549)) (node (lf 4228210715) (lf 981884781439172662) (lf 4228210715) (lf 4228210715)) (node (lf 6510321755) (lf 138004682096676) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 7453250300183650320406) (lf 3285391) (lf 3285391))) (node (node (lf 10805829787) (lf 8412490002516081475612) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 9150548940839411433544) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430972003) (lf 16846225512) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424567) (lf 7305658338692754096160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 7969849215037097885734) (lf 9740061023700435124228)) (node (lf 95669055742090) (lf 1080973869248479272) (lf 95669055742090) (lf 95669055742090)) (node (lf 981896882577490058) (lf 9150621013826612281444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355929156955920744490) (lf 111059801817096) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715085) (lf 1008900883859898412) (lf 15570763880) (lf 10805715085)) (node (lf 450611) (lf 918828889097732140) (lf 450611) (lf 450611)) (node (lf 122610110881991) (lf 1130496975025029142) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 82473304375316) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 1008926172627337306) (lf 1946378259) (lf 1946378259)) (node (lf 11732417495893667069982) (lf 131953610063926) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927827197264028) (lf 1130511270018580522) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293453) (lf 111060741341206) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 8043645193033766928412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 13422641224) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 107762877497376) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 1044928579017981988) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 9150566931048665137180) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 13691076684) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 891787497707962376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 864776899690758172) (lf 7969786166841337839658) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 123152416636968) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 7969687071156861091852) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10537312403) (lf 12214951990) (lf 118760409858116) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 11543593004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1130512368456482842) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186392) (lf 855785094202769428) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 8486466149786613104704) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348696) (lf 2056376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178785) (lf 7010528444612839030810) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 13288128548) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 131951865233436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 8855473100950141190230) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738601) (lf 828755799051681800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 100064886702120) (lf 972878686393663536) (lf 385035)) (node (lf 12819226795) (lf 1117024657037197352) (lf 12819226795) (lf 12819226795)) (node (lf 680003) (lf 1130488178260787212) (lf 680003) (lf 680003)) (node (lf 141303419363561) (lf 7010510422517748121612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805764245) (lf 12886007872) (lf 130855440597066) (lf 10805764245)) (node (lf 1515703) (lf 7896125297933001785398) (lf 1515703) (lf 1515703)) (node (lf 12765570287955625001034) (lf 1130534359092019232) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018049) (lf 6125039690877872898070) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489035404) (lf 1008892084880736284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235326147) (lf 8855473088855513284672) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214430691488) (lf 1130514570432561222) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309867) (lf 107762474844186) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3408241) (lf 96768163708966) (lf 882786900221427845)) (node (lf 57727112241161) (lf 1116992771199516712) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 8855464099248444571744) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 1071957875511640072) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433759) (lf 136347495235595) (lf 999903583229689918) (lf 1433759)) (node (lf 132504104607919) (lf 8265006130714777223212) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531274456746983444) (lf 1130496974890811412) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2023651) (lf 972878683977744396) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 1080976070084001868) (lf 12416458889) (lf 12416458889)) (node (lf 1414163271698956314) (lf 8486511180285328752694) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 794717) (lf 1130507971215212582) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1008916274808094792) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 1130531064717836382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 828755800662294560) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205152083120300038) (lf 3375485) (lf 7453376409769309945894) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 1080976068271767592) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 15301689444) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 127552476479496) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 1080958477897957420) (lf 1071984267011932264) (lf 11879587985)) (node (lf 12282388643) (lf 8412679162496524402732) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7453178241490100633620) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 14630871130) (lf 6107127827) (lf 6107127827)) (node (lf 105565935550622) (lf 8265042170506912530496) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690001999) (lf 1130522265135022122) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687))) (node (node (lf 12953329823) (lf 8855301932278463594524) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 9150548943038434689100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 828747002958528520) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 118757993938976) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 11811553316) (lf 1335429)) (node (lf 1017911383730471075) (lf 1008892085552283676) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 57730333745223) (lf 981902373625217110) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1044909887320260616) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 1008892087498440732) (lf 972878685991010346) (lf 95118293082253)) (node (lf 7449485359) (lf 1035953265466703912) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235950) (lf 828750301761896460) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1237015) (lf 918839882200645643) (lf 111063962566726) (lf 1237015)) (node (lf 105015777091735) (lf 7379562420672666271798) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 1130534358689366042) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058409375531192) (lf 7453340371076686266388) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85837127663781805736230924) (lf 131950724382826) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 8412697187890150195264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025212121) (lf 1130511271360757822) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178789) (lf 7453277323980437848090) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 14496235556) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 918828887084204072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 131955757547606) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 8191120055436793167880) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81605370723245044590002182) (lf 112159514787880) (lf 8191210149419573297200) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 7379517379178834346028) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1130496974353940492) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731804336) (lf 828755799320117260) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805764233) (lf 963880280480464968) (lf 130857453863016) (lf 10805764233)) (node (lf 16711622839) (lf 8486421108292781178934) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 16845832228) (lf 122610379350219) (lf 122610379350219)) (node (lf 1157561459784024256) (lf 792716001010810902) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 4228128799) (lf 1116978477548240924) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 9150666030031676768320) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 7969903251635556663322) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3391859) (lf 909828290939273254) (lf 319495)) (node (lf 57727649128457) (lf 981890277923356712) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385855918090) (lf 9150621011627589025888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117024664621449416) (lf 7969849198544423469064) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187857) (lf 819749699509993516) (lf 972886383511928902) (lf 1187857)) (node (lf 132504104607889) (lf 8855301941074556616748) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 8560172032700990390284) (lf 2056403) (lf 2056403))) (node (node (lf 828750302433935496) (lf 981902375571374166) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 16845684774) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 12349259798) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 8043600157037493141532) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 1026930673317609544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 828739306377019400) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 855785095008075808) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3473789) (lf 8781541983078813581350) (lf 1138699)) (node (lf 33538124898317) (lf 1035945568885194792) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124504285601103884) (lf 1080990361923174502) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 900819990360948790) (lf 8191246185913173721150) (lf 1812127763)) (node (lf 12349489300) (lf 981879283881033772) (lf 12349489300) (lf 12349489300)) (node (lf 9076798002144061472918) (lf 1130522263792844822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6125039689778361270292) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043492070650799079562) (lf 15033491552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 1130507971886301232) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 7305631313796454940698) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 8265042150715703230492) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 8412724216084984234060) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643239) (lf 84671522357256) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408201) (lf 792724797103849508) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 11140382756) (lf 548869)) (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 123158993305676) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 828750301493461000) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 9060024331) (lf 8560262118987189125158) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 1008926169741606952) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120960038027460) (lf 1117024657037197418) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856929871) (lf 7453160222693544607756) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 1008906381418037302) (lf 118760007204926) (lf 12013723795)) (node (lf 34638307680279) (lf 123156845821996) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901719) (lf 137999044345882) (lf 8120901719) (lf 8120901719)) (node (lf 206716307161192) (lf 7969714097152671875092) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 1117018060974129252) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047702576) (lf 918839884214009920) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8265145767599913156766) (lf 1130522265537675312) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 909811792090529818) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3318163) (lf 111063023042596) (lf 1597575)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1008923971389489238) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7010510420318724866056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 1080949681804935196) (lf 7453376411968333201450) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 126450951569448) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1130514566271811592) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 101164465291276) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 1008911878976176192) (lf 130855172161606) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 7527172402059630149686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 138001058627616) (lf 16711950553) (lf 16711950553)) (node (lf 208914457788476) (lf 118757188632596) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 88521223348365) (lf 16107233392) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 8855446067257749012544) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1130531062570352702) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 7010528451209908797478) (lf 4630683653)) (node (lf 1035927981531652230) (lf 11543085096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 125358956118106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 7969786148149640167432) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695889) (lf 125353654517800) (lf 118759067680816) (lf 1695889)) (node (lf 62126769446953) (lf 8486322023603420708908) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241804357) (lf 16845471756) (lf 6241804357) (lf 6241804357)) (node (lf 974931) (lf 8560054939110678544396) (lf 974931) (lf 974931))) (node (node (lf 14564139159) (lf 1080973871060746312) (lf 14564139159) (lf 14564139159)) (node (lf 4228358171) (lf 9150548930943806783542) (lf 4228358171) (lf 4228358171)) (node (lf 9224362949183415074970) (lf 2056228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 7010510428015306260502) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 7895981168451274506268) (lf 4228112407) (lf 4228112407)) (node (lf 6778593349) (lf 112163608428616) (lf 6778593349) (lf 6778593349)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 10737713184) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1071957877524906022) (lf 1630343)) (node (lf 7181000739) (lf 918844280247222312) (lf 7181000739) (lf 7181000739)) (node (lf 8043708269824413548682) (lf 131956428636256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 108860778528776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 918828891312324652) (lf 999910180299456586) (lf 3288473609)) (node (lf 1080969475564880016) (lf 8265060173910305767468) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151174) (lf 1130491477466808342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035161941164210) (lf 122055186694156) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 972878685320413320) (lf 1117010364392734806) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362592303) (lf 8855473083357955145782) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732817) (lf 7379562406379015110684) (lf 35736342732817) (lf 35736342732817)) (node (lf 56629748359235) (lf 126457259802696) (lf 56629748359235) (lf 56629748359235)) (node (lf 15571132612) (lf 81372987424776) (lf 15571132612) (lf 15571132612)) (node (lf 3473729) (lf 7305766425083811184672) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 792726996127137828) (lf 548875)) (node (lf 3422871587) (lf 8265123215508996046876) (lf 3422871587) (lf 3422871587)) (node (lf 8486466154191170060422) (lf 1035940071595622476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 747672307484622856) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 774704907143184412) (lf 828759099868315690) (lf 1155085)) (node (lf 96768634470540) (lf 14630469672) (lf 96768634470540) (lf 96768634470540)) (node (lf 990904631520952460) (lf 1130480481410842632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076833839) (lf 828747003226963980) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1243008891726479364) (lf 1080963975456096310) (lf 8781695118660283990078) (lf 1243008891726479364)) (node (lf 65425170161687) (lf 1035922479409578028) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510288969) (lf 138001058578458) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185305) (lf 7453250299084138692628) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 126453166194790) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8043744292016778559552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1004422578034032798) (lf 138001461477438) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 91269800181786) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3514795) (lf 972881979022753828) (lf 1335443)) (node (lf 30239724199971) (lf 1080949679992946716) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502125765) (lf 1026938369899003990) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 8560036922513145774088) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253969) (lf 10470121500) (lf 127554758180906) (lf 253969)) (node (lf 12819243183) (lf 131948912394280) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 1044912086343516172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429905047) (lf 1080969473014235200) (lf 118760812511306) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 8855337975369133785142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 16845635616) (lf 51133398212635) (lf 51133398212635)) (node (lf 17181917404) (lf 828747003898052630) (lf 17181917404) (lf 17181917404))) (node (node (lf 990879889489084564) (lf 774704900767809564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277955) (lf 8855464081656258527296) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191840) (lf 1130522266879852612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195179) (lf 7969849208440028119066) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 828759099599880230) (lf 10000375941)) (node (lf 57727112241189) (lf 1026920777309929512) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 131956025983066) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789388489) (lf 12349145096) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1302663) (lf 131950455947304) (lf 909831590682116158) (lf 1302663)) (node (lf 91882494649641645491159056) (lf 7527136367765052981292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531274456747098132) (lf 1130488178797658132) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987))) (node (node (lf 12416360585) (lf 1008918476045942860) (lf 12416360585) (lf 12416360585)) (node (lf 3422904347) (lf 8855419040162426601526) (lf 3422904347) (lf 3422904347)) (node (lf 761947) (lf 1130496976098770982) (lf 761947) (lf 761947)) (node (lf 3318163) (lf 93468555034646) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 8486276978811053899804) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 117661166649416) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139264581) (lf 16846274670) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522871) (lf 7453232291282698944544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 8560145025396877279270) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 1117002666804314152) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 126459138850916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 8781559980984648679432) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 15973417070) (lf 11879456909)) (node (lf 1499315) (lf 8855355984270085161004) (lf 1499315) (lf 1499315)) (node (lf 122610110881943) (lf 1130500273559961622) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029725442067) (lf 1026940571136852058) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1130512369530224682) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 118757322850326) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884652048) (lf 8265006121918684200988) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151012419) (lf 9150666034429723279432) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 8560172043696106668064) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1071950177184858148) (lf 1106053)) (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 909801896485879816) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 918820095219302428) (lf 8560081977201117233194) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1080987063388209192) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1130491476527284232) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058063) (lf 8781343810401557757964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1286293) (lf 900825483422728199) (lf 122058944790596) (lf 1286293)) (node (lf 11437512780695877238806) (lf 9150666019036560490540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509769) (lf 1130514567479771162) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315186360) (lf 909828289731313684) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477269) (lf 15436144742) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 8855401031261475225664) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 138003206307928) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3457381) (lf 999907975236206628) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 126458199326806) (lf 119310502125705) (lf 119310502125705)) (node (lf 57731139051561) (lf 7305676339897124077576) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385055) (lf 105562176487464) (lf 1044936280431722544) (lf 385055)) (node (lf 16040452267) (lf 16107044904) (lf 16040452267) (lf 16040452267)) (node (lf 679955) (lf 1130491476795719692) (lf 679955) (lf 679955)) (node (lf 132507192074417) (lf 91268860657676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659209) (lf 12885426187) (lf 122060286967896) (lf 10134659209)) (node (lf 16711622839) (lf 8043699250522946633782) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 137999849668644) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17248952545) (lf 828750302432985110) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 1035913683047612444) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 126456722931776) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 16845946950) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 8560172040397571784730) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3457393) (lf 7969786164642314584102) (lf 1105927)) (node (lf 26940786647049) (lf 12214255656) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 125359358771296) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461640) (lf 7305766411889671651336) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695903) (lf 136348770959400) (lf 13154844740) (lf 1695903)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1044936278015803404) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 1117004866834595916) (lf 14563942537) (lf 14563942537)) (node (lf 532541) (lf 1008906379203444790) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 7969786155846221561878) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 7084369465202851627036) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134568226422340206660) (lf 1130534363252768862) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506491) (lf 7453250305681208459296) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907717) (lf 3391869) (lf 108862791794726) (lf 9731907717)) (node (lf 26941055131661) (lf 1117004865827602472) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 9150666049822886068324) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 130851011411976) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 107764890763326) (lf 1204243)) (node (lf 12282388627) (lf 963864885371519020) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 84672327663636) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1035951068926492768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 8855337980866691924032) (lf 105565935485086) (lf 105565935485086)) (node (lf 12913153249393756454942) (lf 1130525563669954602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 6272613645666841002010) (lf 3293455) (lf 3293455))) (node (node (lf 15100813471) (lf 9150449837458353291292) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 8265123241897275113548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214755541699262988326) (lf 7231817306008113594376) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 122056528871456) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 972874282441244708) (lf 1597573)) (node (lf 55528357437477) (lf 8855446047466539712540) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 9150566962934502342742) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498665) (lf 1071931485487136776) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 999900283755282474) (lf 95118293049477)) (node (lf 3154468903) (lf 125351439925288) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1130500272620437512) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 7010483400919983849484) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832446984211) (lf 918839886428602432) (lf 8191264204709729747014) (lf 47832446984211)) (node (lf 101717107859607) (lf 7527136373262611120182) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 137999446999072) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 8560145015501272629268) (lf 2056411) (lf 2056411))) (node (node (lf 88521223397525) (lf 136348770959466) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231053472) (lf 8486484164185122619456) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212065) (lf 1130512370872401982) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 855785094605422618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 15570108452) (lf 4630585349)) (node (lf 127005875298467) (lf 963864884028997672) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906121) (lf 136353804124246) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 8781415865796572561416) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 117656804573224) (lf 107763951239216) (lf 1187979)) (node (lf 1450033) (lf 7527091331768779194412) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130500272888872972) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957360) (lf 7010528436916257636364) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12416458903) (lf 981894679258415176) (lf 8781695136252470034526) (lf 12416458903)) (node (lf 1581241) (lf 8855355989767643299894) (lf 1581241) (lf 1581241)) (node (lf 122610245001371) (lf 138001460477988) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 101165136379926) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 10469310492) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 131954281152576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 16845979722) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 8781623041275036631066) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3506547) (lf 12349390886) (lf 581639)) (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 126458870415456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 8560145008904202862600) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1140957193) (lf 864785690750451719) (lf 999907981276201030) (lf 1140957193)) (node (lf 864788446912544912) (lf 9150449846254446313516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 16845537300) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056371) (lf 7453376395475658784780) (lf 2056371) (lf 2056371))) (node (node (lf 972865490509791368) (lf 1008923973335646294) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362575901) (lf 1026920777712959542) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1130522264866586662) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 972878684648833046) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 8264961085922410414108) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8855464086054305038408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603460) (lf 7453115184498247565320) (lf 127558718603460) (lf 127558718603460)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3506557) (lf 111061815083046) (lf 106507)) (node (lf 59926403964941) (lf 117654858416168) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849541) (lf 15435907174) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 7453151215494289850380) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 918834388870463542) (lf 8560181067388035842110) (lf 5570256915)) (node (lf 1458324) (lf 119858310889516) (lf 1458324) (lf 1458324)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 828750302298767380) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590655615114) (lf 15033524320) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356260913) (lf 8043699256020504772672) (lf 35738356260913) (lf 35738356260913)) (node (lf 123710025162959) (lf 1130511270421233712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 7453205266386399789082) (lf 3162391) (lf 3162391))) (node (node (lf 12953329809) (lf 109961632350236) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 8486511192379956658252) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726957799) (lf 8191047997842755108872) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 101166210138148) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p32983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a928c499093a36d23a4c749249f1dcc05e4741817a1dbc3b987410e921d6c3fa922fa45e01c2926c8610fe9492e02e805f1ab14926251858ea48f081c1385245841a08da921c3a709c20fe291ec71f247949060178270a47f4874692523d89e6163a91dc71f093212746c191951b0148e633383a70a62117a8f1c08923c548de8ca8db8a46b34548ca8d16863703f43a64009a3e2002418d8d949393098c55747bf80da000c09042cd859a02f23a2c8730f7d0c6e14991e905720194395871f06360e3c1bd82410192035c0db81df03ae00cc10381b108de48d43a28d251a1a32fc69d8d671b12360c0c4853104f627223a2c05b242248dc91c874504ea09dc65c5239853a34b46628d171b8603a40c4849f23a148de39581b10e3e32f469c8d0b1a4635c46bb8281031214c44e4523583b603248f4923519d948ce3e280bc8e9b1d3405e523190c21e0a3e2c7830e9f21843b9474d8e9a1dd2166c777059a1d3c3e2522f800e0fca908c0810106342a8ffc0e71951476e438877e8013002415c80650dbe48cc12051d180b647fa57ec05b007a0394474c06d017a476c3ad40098572021c917828d23e21cac38f801d005e00cc8fe88e923a2030c06b81b703be074405580a708de06bc23881850012076c9184009805e47f410382b9245e0a3404182a3246e016c0048afd1a1a36246c180fd093e14c4333845d242205da3c8c84d0f212bf612b82750e8a364c0a78ca68e8b0a8c041871f0932199c57e82690f5e1d143b880bd01d234142988d32801334ec6838d1f1a92351407e80e90011474615c8087245e0a34394837706f60c6c8e883a103f2029a91bc2b9245e0a3491a837b06360c946785235805e47f4019871f01ae077c0ed846f19de33a46728cf919fe09d4333853115f948c69188cec91d347c436f88e924670c6c17d51d18e52030c07691d09a83350464c841b1a8523a601791fd0066007415c8087245e0a3438f837323a60dec1be80ab014e035c0db81df03b60744238818508de48cc6778ced19ce33fc6748ce519f20a7404180e9093e14c413a88e923c148ce02d923124660a8c0418d831a8a34b46e1827501d2127c8f052338cce2aca918cd231ace342c6bb8d7101d20a7404080fd0013127c2988008a45f084c138522d8bd20fe2915c37d03d948a61c6831b06e51d363a687850241489e14c805d017a47843b9837d0e920dcc3d38303046948961be922386060dca8fbd1f70f4548860e08120a43f0ae4196521d8342482290dc2c9231e08d290cc8710f45485e07e853102ed485643887f0900b21cc3b8400982ee1e343c887450e9a1dc440280bd0012116a909c1d1055e0e441bb52118f222134402520f81d248360f680bd2417476c3ca52098e3e481e044817ea40b0dec15783a0a407030c16f52018e821d6c036438f83a20e3c1bb51ff81fa02f43b787710ee61d043a287490f2a1e343c181ef02ee15c409151fd83ae473a8fdc785109a1ea28fcc12100da1dfc8fbc8710eb547d619f8372a3e721cc3be51f1a3e20cfc6cd51f186e60cd46cd51ef9106216a8f4c08b23d145fe046917ea3db1d3c3d5484790f2211a8f5c7ab017a1d3c3bb51e38e3e478a8f4c2b504d9479e04491e2a3cb083411a51e3820a060a8f0c2c923bf02f48eec7bd23b721c43b751d9809e029a8ebc71f0936125c6de91951b8d475606780d106f5474e06180c506f5215e19b87168ea71d4c42b51d187420dda8e7c71f239b02240c143758dba1b4c206840f094e13e21b9c37501aa0dca8cfc2bd0d4a035c1bb47cf8a2a18e48cf47578eae1f3a8e5c215042e1b9a8e4c64b0e291d563aa886ca38f1f841c451c58dd6189c382419b82e2066a8d5d1ab0fa1139e37883ed09cd470e17782fca3831bec19b8718a3531cc48d451bf8e4a0e223acc7590fc146f62cb84b11056204e40984cea3770e2418a87e10f93220c3e451b986860bf28dbc22d210146d632986baa36716544088879105146c62b1872ea35f1be42908735235b0d0438c481390d2204a3ebc823105e1f5a40ec883103946ae4418862a353191c38a51a781ea0b7a8d2c6530e291d463a887cd0629468e273880f1033220c40c51a185ba0b5406d519f8e0a46762ca919b90ce21a441551998a0a465e25884cca32b023425083b708dd107620e8e70a3271ccc38e441d9cea107473351918596463e3d1918d90e21ef28c5c0c3018e162a8c4c123230f1fdc302c84d0f0917ee03384a1081a17ec30286e6a30b03340698034a3071c9c41a886910f5460603384a1081545fe251846ea2fb1aec36182b122f712ac06d51798ace12328bbc6d50dc213e28bac7350e3945ce37b871aa2e3159c248516f8182033c102516d80c210f403d516b81ea0e4c17344fd85621a8a27bc4fd0dae13da8b4c7290e5616d22c4cca70a6232aa2c2c58901ae16128b3c6e505f54596393838710ee21e43f151638ad61cba8b0c55108aa19cc29a915f8e4e20748aec88310e919ae33984550cd5456e38385d922b32194419c8791065455e14387b98e4e1ee442c887ca2ab159c39751538aa2115429c51518a9a14da8a7c733067a45362938718985314442838c28a2971bbc384514986be0d8456e514793ea0d744e951458cf60b14359514385da0d941ab8350a2834504285850d16e945065b985151721) (ReplayFast.packedGroup 6 0xa440528180a667035c06a86030d494cc68f180b519d64bf4676816902fe035c06a80cf01921c7c967824719d200cc12d846f1a0233e430186671a05491e07292671a4947e6128824d1a751efe06a80c923ca08d49238d22802301643b188270f5608d4008800523f11d8e02c87630f0e1efa995c49f23ad02d699580b523c6075c36f86d3044e0cc452b474f8e9e08ea997c71f16a14cae1268d46a65334b48ca8d2aa4171e6c3c281b70192016438f8121024e03dc2b88181030a07ba229c0e51a5d02d60eb8453061602d41268d3e996702f490581f088a705a40bf81cd03ae478c02c872919ce33cc07282a508a60e7c98f8251070624dc8f181cd19ce075c679838303b233fc99381b723c209cc953826319d9114e8f1932b196600e40ec8cff264e075c67982a5039a339c07281b700b2035499480bd0ee221cc3a1876f10e21e543ad876502d205fc06180c90e3e01b41148453030206140f68095265b0df413982de88a7478c0e68ce701ae032438f803101ee040c2378015199a33e42298195012d4cae8f181d919fe4c9c0eb8cf3054a073467380e5036e016406a9329017a1dbc438875b2542333401d806d049a33a2994c08300fe33b49848cb2a64f1c7c24b849b19f2465467b40b5839a075c06a80c900b21c7c18592a31a520394036875b0eba21c4439876f0efe1d9c99180b505320a7c6be8d6b254e4c241388273198200bc04a818503014c8e0eb81cd1a5203940ec8da5036e016438f932319b203e409184e11b3e46546d08085264b125c05e532383ae073469480e503b236940db80592542330403f80bd2643125c24d92aca63f35f41858ceea45706dc06180d50522347c91582dea63b0a7c10680830eea1ea405e823d0bd21a3435291d71bad4c6e15792a8a63348c43c74805802a02f440287428f6b209c3da5317863a4ae298ac2b10d494c4e9878d1ca62311bc6a2530f869a35ea986c46f1b054c2e3ef87faa613021c145826ca60f1adc3505255a4aa02f2982c77101794c0e15886baa60300ec02c80e5030e01bc3bec77d021d4a6638f92990242022407b8180a5ff359c1a68d7ca5fb022c96952fba5aa0e2a97cd27f03d94bde02c80df012a01bc97ad27d0ed14bce07e8120a5e3153425c85710a6d4bae07a92eaa5df075c976c2af06ed4bae0e691cf004600bc8f180890dbe1b4c9098331055a090c06d82e725d31a5c39486baa3b30d74160838a82ff4b6404487d10e3e1b7c8ec81cd02fe067c19a82fca5cf0a4c14892e5855609c28ecc7d125b201a419a91e30dbe1b4c0ae91d906551f4e43c87d2a5c7016407281bb03da0484970d2310f314b7e395871f0e524b762da8584a5b71ed4413876ca5b31f4419a8d0ea5af080c2da52d590ce1f92969c213056609c2968c41b1a254b3e1568240a59b1c1c965c72710ca21e443b47d18fa21b7c17f4dd189fe050427a4c3b803601240da81808fa31f4438f92cb0112478c0818181239e067c0ec92b10e520d8c1ce872b0e3e1b4c36e834502a613e42d78c4d191630ec63285070ae23742965c7d125620cfc68752c98e5205240a7839ca58f1ca4961c139026a0e723aac755102d466e8cd8596a5730e341b9481f867e0bea3f0c879103d1f463e88bbb067e1b7c95c8d8e8fa32acc1be835706e6363c5b582ed06a61f443ea888310d21f8443187cd25860d0c64552c5858e0e1a961c6ef0e0e0c4c1298386a38f1f4444191c690cf21a443352c18eee02f295fcd1123c633ca95ec10d05f9204643c8810a577045c17e52b985fa476468752b788de368295ac2711ad54ace1be92b0a31b1eb48c682c8a5632dac1b28bba8eb30e1c3ac87d0a55f1a9c34e52ada4d63682955cda1093236a2953c089254d4aa60eb837aa54f09bc136802f01aa473a952c61b22b5478e0ea91e2a543022438f92a0a547022438f80390076330466c92a18206068c0c0477d8efa21cc3ae529f9a16199c68b45898b1232528fad1f51b294a7639484ab0d861a8293dc49b092e49ea913c2571a6d47f60759252a3b3040c8fe4ccf818603248ec4cb1a44e333c65881871969333e0ca8189199d489e6688d05031e32da8c8c2bd05320174106922709261a9435085e90d4e4644922529b9a5a06ec67c5295a52a0dea932d26519ca06e46735299824203f407c8ccea52f09a405e88050f5d4a0643887aca3eb0cd48fa5263a502498c65e529586660dda949c49d093249ac6df529186fa0dca947c71f1ae246546b7528d841a489c1318ab2a517022c15a826d04e209cc1039226a51308342f8823ca50f21843d35285824233b2941c24b04a23262940c28104ee34e293fc79924fb21843af526180ba0944930527381d249cc690527b9ab646546ac52798012357293bc1fb0b1549d602d80bd0f8a04a2939c0e702aa326a938c71f09ae13842c78d60a4df220c3e8526d81ae0dea935c71f24d346546db526781d2039c64b52658376070468247458f5e1d14165526384ea32e2930c03b00d90e3e36f86d303a20e3c196837aa4bf356c2f88db4a4bb21cc3b351dfa3be0b2a92dc71f1a12345c2f891951a294576368872722ba216a8f7cdb7247a372a418c5d90da247bc41847a581060174106924504d21e9492cc8730f5d1d3e3a787a6a4af0174922523d894e48f292ac76f10e21d92929c0870092)) (q (ReplayFast.packedGroup 6 0x93410480110ec60a9c4138d1d0f5608e2346c1b7196e1d9c072805925e61dfc438875b0d1a32fc69d8039049a01b265bc0e504a20a64008468d80b206dc9798785109a1ea43bf88710eb61d943b380e501ae035465b868d002201b41538005007a353411cc2391b7717a4352468d81ca030c06a8059049a095416f82e704e636ec34682a71a9a1adc6a54dbb810203540648207000a09c465e8d4183120252346c775010206dc05e87a901ae035438f823d0bd21a946a6868d1a0331340b88a32996f01640db92f30f0a21343d987a90eea020407280d701860354106829f017a08f42f482df0d4a09cc134931d0d1a0d340ef8da88ecf03940db80c301aa01643b3808125e61dfc3c28871109a1d6c3ba87a90f6632dc128824d04aa34ec98482df05ce09cc69c8d4b041a0a7c35b8269017a08f43468d4c823f078c05a872b036235743b380810e56078c05a81b100b206dc3b392f30efe21c43ad8785109a1ea465b824d04a21e0c430878f01fa061408f81770a6234ec06a93091a9234e40ef834d1a7d32de07281b701ae035402c801100da0a6414f82a7000a00f469d8239261217a43528d7a8ecf039405a81b701aa1d9c0088299053e34349848d0a8ecf02d41268d06823f061407280b5036e016438f811f109a1e143cd92f3024e07bc68b84d70b2246542c28d1509c2346a08fc1e301ca1d8408f872b03c602d40d880d701921c7c01f876708d612046d64767807a351208fc72b016a06c402c806900da01bc1268d4501ae032438f919508d612046a040b5a676035c06a92fd023e18248eb80b48c13020c6b940b5816a098697e8d72816b36ec05a8d0103ae06dc02c826100064a8c09082a1246509866dd811f016a34040eb81b701ae035406780c900b21c7c1308181005e00c407b846f02421e1442687750fee02f415082a3048636846d485e90c12490c6cf4261839a01a4130924703ae09849058185023e05a40bf81b700b202f465b82630ecd482e15082971af9098608f81d7036e01641308dbb196e02f41508da2996f02d468081cd03ae478c0db80590e3e1b7c36987730eea21844268783024203e465b920b16a20cd41954cb7996e4a846684dbb839a114a130c18525fa05a40bf81cd036e016404780df0ece098413d80bd0ede21c43ca922a8ecf037c08f80b51a02075c0db80d7019e016404a92f70ed21d9c20a886110e61e0c3b88127017a135c27082a10546367c6d486090821047e0ec8dca816b340405a81cd03b2075c0db80d701aa033c06480590e3e0c0c6dd8d611b4a34cc97e80e51aee020c1508d49007a082c9a08afd00da1d6c43887f10e7e4d146e1919508de36e401983a30762092400a8db10bd2047c20d83f4a68b035c06a8495093236e46eb93438c121a929a0cdbb03b20c0c05a8d611a924bf46bb816902fe035c06a80cf01921c7c12d82411baa00cc999846f1bae199c6e14dbb9b764cea99ec25723c14cee05a8d5ca64f00e401d8cbb2542334a93dc71f24f536ee06b80d51b76475e24f849b23ae4c8e35286091b6d36ee97e8d01039a075c02c8dbb0fe21fd43fb887110c221343ad87730f0a4cec01e93271a5235ac99180e5054601b46d4825b2666369a993d33b007a36ec3fa88610ee61fc4438875b25fa07340db8059267a348c072806d04b64c9c6bc8085266602f499fc2a91af54cf66dd87f510c21dcc0e681b700b2020c150845301794cee6dd87f510c21dcc0e681d7036e01649988d3f1a3e020c15080e501794cd61c182cea6634bf469c4dbb9b764c9a916c0d701aa033c064871f1b4246542378d9f00660e8c270922d04914c9e97e8303039a075c0db80d701aa033c06480590e3e09040178033030211bc0c28d2d1b4235c40728083054202f43b788710f2a48be1b281ec9b774bf41818d0102d205fc0e681d7036e03540678059010a36ec3338d6b1a460aa469c8afd04b6091c6bc85e90c0e490c6b74dbb8606340402c8dbb245e4c9c2f492431a9a18246a1532781ae03543528d4ca45f021497e8d01039a075c0db80d701aa4c9c352808525fa01642f492430c12367c695922f1add4c9e6d48d351af648be1508afc9b7703540678059048e17a49218dbb1b7a3534303825b1bb136ee30493331a86096c6dd4d01816a05a40bf81cd03b2075c8f181b700b233ac6738cf319fe4bf4072932719da020c15080bd0ede1dcc43888610eb61fd499a8303267633e43338d03266648bc680933104ba33ba99dc0d701aa033c06480590e3e46542378cf700660e8c1d8824919ea17a499bc41b07e54cd68f181d919fe4c9c0eb8cf3016a33ac97e8ced0542073467380e5036e016404180bd0eee209c4278775109a1f743b988610fea1dbc438875b02d205fc06b80d5019e032438f9335245e340c333836d19f20e0c2378cef00664cdc99cc5e9048548be06b80d500b21a9430493330bd233dc6808421245d4cd68f181d919fe4c9c0eb8cf3016a33ac97e8ced0542073467380e5036e016404180bd0eea21343ee933519de0e0c1b65335a3c64cd46745337836e030c06a869506da1a9c1be82e6a66b478c0ec8cff264e075c67980b519d64bf467682a1039a339c07281b700b2020c05e8775109a1f740b4817f01ae030c06a80c90e3e096c68093331a06199c1b68cf906fa11ac23782df0062) (ReplayFast.packedGroup 6 0x1d9c6b08da51a361f0c1a68d76926f48dc6e147c3816a346c04081b701ae035406780c900b21c7c1388033040e11bc6a48dc3049a00f424c91d7017a17a42f8876f1b7221c43464767a3d6463c0e781db036e016438f8729093e1d9c1cf92f7126e020405e877310c21fd498687c31a4235546ad93291aa134ee1c18ba08f8734ec8fc87c29a771ca40ed81cf073e0354064871f040e082492382711a76348c6b89329870614c45d047c3893e06dc02c8081017a1dd442688250ee621843d3872903b6073c1cf91d7046a17c4181933726521f0c696853104714cde2f4849f036e035c06a80cf019236846cf8d6b0a6209c4019841309ae15e2994c7c307064ca411c47c38102127c38f8ba10f864ca62988d82926f1ca48c781db039e0e7c24f80b5036e03540648d091a2234146868d0b04a20e0c1388937040e1f0a97bc729231e076c0e78767073e127c05a81b701064bdc6848d111a0a3434106825107061f0a3b3c49f23d602d40db80d70192016438f876702fe342499492111a164a7c05e8667232a11bc3b9925b1a2a0e8c1d888611a261fd499b5329816a06dc06b80d5019e032402c8271261200cc1038cb51a0e01fc01c824d017a475c3b785e90be221c468a868d8eb61a323b3c49f23d6463c0e781b700b2020405e876f10e21d6c3b38d210ed6347a3b3c49f23d606dc02c8081017a1dcc43087f525ee4c343b788710eb61d948c781cf016a03540649329267614c46b8826d261209cc3b38cc4a67747ac8c781cf1ae602d406a872b0e3e4c240d88a1703121dac65c53298e561c7c6ad8d4f0a624c240d88cbb0312285a986c0d701aa032402c871f089a11bc01983a3076209c46b68d4f251e4c1e2f89336a5ef463c0ed92b5869a368a951c5f11ab947ae8c781cf08a5475e8f58236a31f00dc67d4d378a6233863338c4c969f035c06a9306969b00dc0ee8cfa8fb706dc3ed485d8e3e126424e93288f7f1efc11d47db8f4e21843ed836c8f870a9c02c80e7017a1dbc3b9887110c21ef43d382cf046e1a145dd47c18532035c06a86a50d4217a435382370f7f463c167411f83a6077c6944037823e00dc6d1468d881a105403841f390f221743684037806e047406a838f1a5d047e08f8037023a02d436f86d306c60c2c19881f3059a1a3452b824d1a911a3618582a5036e01640e992f30f0a21343d487bf049a347a166cd1b03a634120f9c30b169e0d8c08e80b50ade0784997817103e6279208fc037023a02d406b80d501921c7c36f86d31a1234841c781d3066235546b0811f047214c46ad846f006609c495a423986ca4cba08fc0371a42074c6b0927b01aa04741c78d55016a342404081b701ae032402c871f023e359435086a70472353c138826d006609cc2378d5b0a620dac16c8d5101ce0a6c166436b8e3e2e8211cc0371a42035408e838f1aaa02d41a68d08823f00dc69080d5023a0e3c6aa80b51a124ad401b8d2103a6358406a811d071e3554154927b016a342404081b701ae032402c871f04e209b4019827308de34dc6ad85311742354c1c98d5101ce4cf201bc36b023e35740ef80e5016a06dc06b80c900b21c7c11c868d0f8200dc3cc879b10c221343a3875f0f061e9c3ba87c3169a01b4128822b045234346c4808101fa02f400a849707464c325a6c0e5036e0164000800302462d34128822b1b1202f4270849719a749ac6c14b4d9a76001400080e5036e035c06a805905320b3c05e82370d4e1a2c3508dce806f1a3407281b700b207b40c28b4d0efe1e14438884d0eb61ef43ba87a923f201b401b8001000a00e46c281b701ae030c06a80c905320b2416780bd046e09cc353868b014e1a846654b4d836e03940f681f10e5208e4181837303c61a341d081df016a2d341288d0d1b12061c2c98cd702a6361a5a6c1b701ca07c43e081df016a016468380fd02462d346e547c18d1a039405a81b701aa032402c824d0ed61d6c3af887110c21dfc3cc87c103e207b46698d0d05320b24139827504da342a669c18503be06dc07e81870312048c5a68d891992338414c82c904e6333a5a6c71f0ae22a3a346c23906064ae46ca4239816a08e40db8cb701ca016407e92f325c61dfc0c288710d1a1d6c3b58d3b071a34f23b5c059049a00f4036436b9b4606dc1b5876b01ca035406482a5002209345a6826d169e0d3469c4b4f816a34625a6c76b036e0dac07282a50022093408e86df0da60cc408f80b51a0e06dc07282a5002209340f180d701aa016438f8729010203f497992e30f0a0614426868d0eea0e7c16c80bd0d4205c46a68b4d0d0e2d3a3b5c36b016a047c07280d51a12355407e876b25c6334c65d436b816a047c07280d5254634246aa876b19760dac669c185030e334c66791d7256b0d346a751d784e601649848d511a6e0a6c12b803d059201b493e87c086d71dac65d80b51a12047c07281b701aa03240f6879b06d60d344268d4f0f8609b498482731aa234dc12b82c88ed702d46848081023e03940db80d5019206240f6879b069a21346a7876b04da09cc01c8094823f0df408f830306e6475c951c30b1b45491e06a80c9040e083495a522b83de135c2c88584a3af0df408f830306e60d946aa4d4182a616d208fc37d023e1a346ae476780723502346c0b50d1a08e668380e5016a06dc06b80d500b2))) (q (q (ReplayFast.packedGroup 6 0x35b60ef8d6b054636a267ac03725fa02d40db80d70192016438f81e123e20a8c6768d7709c214c46648d710f0a11bc42683a307621fdc1f8841b1ad9047e92881b70e3e1dbc3b9887110c21e543c18cf50ade077c08f9225a46a48ac6644cf58ee621843c1876f10e21e543ee82cd006e02d40db805903c248a46938cf51b1707b491292f299eb1f745a6803701ae035406780c90e3e33fc2988cf908de362c1d88cf48fbb49445a683f7016a00dc97e9211036e016408e81db246a35ac6d482a3017a1dc443988030f5e48e46d047af816a00dc97e9211169a06dc02c925107ee36a46b582a3017a035c06a80cf01921c7c2378d8b0762367218fd25107ee0f8c05a803725fa484402c871f0da61b740b8816d063e078c0e781d103a6217467984ff1ad636a427082a3183a199c3ee431f863e077c1fb831f23e2076c1f1803725fa1c7c36986dd09fe1ebc968c2a319da35dc667c4e118411ebe18f81db059a00dc9148b4d016a4bf490881b700b202f43b988610f0633c466484e11b310c7e0c29251169a0fdc05a803725fa48440db80591ad636a469482a3030e062405e8cd919821dc466788731a7e09cc3a187af063d494605a803725fa48445a681b700b20fdc6d380bd24a24afe5a683f7006e02d406b80d5019e032438f922f08de362c1d88d12a56f4bf469b52ad869a4a7e691818719a949461a68261006d332602c8122998b035c06180c90e3e11ac0548cc50a623322917c03725fa02d4916c17f253e347222fc66708bd47e605a803725fa342c0db805903ba33b491792f2a30f1c7c2988a169b4f0a8499f4d8b8ee621843fa83a30066016420d933907e534461818240969b0fdc4e4c49d1b9d0fde01b92fd016a0fdc24d8dcb1ae6346449bc1df25690fde01b933307ee37322bcc4d701fa048a1fbc0d7036e00dc97e80b52422035435285e907ee10846b982a10636096c6a343f7859a00dc05a83f71a2248a468743f7806e4ccc6e680d701aa1a942f481b700b210842bc885d126e34a40e78cf301fa0fda49bc2cd006e48a40e88d2690bb047c6d281d11a6515e62bc81df1b4515e616680370af236949148d988af3108406b80d50d4a17a40db8da303b6217407e857890bb078c1668037016a07843a0d22919e115e602c83f6859b00dc05a81b701ae035402c82cd1a1a15e46be81db03be00246778d890d4a4ccc9a180fd0bd2362c6c0842109360fde2708123230e0fda2bcc03725fa0b346b380b5069a3432166c03701ae035439482cd169a1a82271c25d08420c6e02c8740861f0d3469142cd806e4bf40048767063602d402c89c92626016405a80370636002497e8767139248440db80d701921c7c6d38d730cce0c3c05e877310c21fd41a68d05059a345c0e7919508de339468a83a30762138496883f0861f1c7c42e849f126d0c1e187830722b9137e1e885e4869703f429886650cbe05dc2bb85790696156427184df22b9369e96c8d37869a35ca49bc49d03a624da521d1951b85272697e92110e3e047c6948d111b5235ac6d281cf19e603f469b87dd836e4c8405e877310c21fd438f8da1245a46541818d9f06db138493a431f806e4bf46b580b52422035c06480590e3e00f4105801504d20e8c33392b6863700dc97e80d701aa032438f872903c647e43508009073e1d9c4e492ad06da0e0c1638da91ad6363c3558da7063600cc237828d1b42199c521431b806e02d468892fd242206dc06a80cf00b2090c120860706060c7c6cf8cf3093a0c6a1b6d1f9006e035c06a86a100121ca40f1839f13924ab497e8767016a494498980b5006e4bf490881b701ae035406780c900b21c7c95f91e104ae0db41209331256200cc333931086db02d401b92fd242206dc02c92bf017a1dd442687dd06060db2928c0b5006e4bf490881b700b236a495f925123c14afe3438bbaa55b0b0c1628a6493931ca40f1803701ae03548fc86a100120e7c9568bbf25fa0e0c16089c91ad54ab601b92fd01ae03548fc86a100121d9c39481e3073e2efc1c18da9257e126424e92aca57f0e0c05a803725fa48440db805923be494612b8d3ea3f31ca48fc86c0a46f49446de84951b8d48d66d281dd19e547e601b87291699463e3b780bc969b4ccc3614767a4160a6c6b540379aba2d346e591f901ae03543b386a50bd2463c0e780b5036e032402c871f257e00dc68280e523ba48d41388033040e11bc8eb80851a2d48d69088d0b041a475a8eec71f092e126c91a4037a31e073c6978081257e47e406b80d50ece1a942f481b70192016438f86db0da6039401b86170c220f8c8ca91dd040e00141068271251e125c47451dda3ae352e24b8dbe806f039404092bf006e47e406b80d50ece1a942f481b700b2352c10491d7261a2d3c6e64d4b81ca020495f803723f2035c06a87670d421a9c0db80591a964c3491b80bd07064774167530d81ae035435280c9092e126c97b83830f82081c1068271251d4bde6c586011b014afe128824d04aa48de3b38d851a972d3c6a54037a3f2035c06a87670d4a17a48c781cf03b62d3401b81b700b24afc69492471b4a0204072932123ae094412a8d7d169e369a8fcd18f03b635741528da28ecf463c0ed876723d747ac15382a91aa947ae6b282a51b511d9e3b38dce8f8700f41104767a3d6463c0ed8b4d016a) (ReplayFast.packedGroup 6 0x32fe18d8295069a24de6d18749a452365222fc03d00e10fde06382e6852b0c6c65f834d052a039c6d182af1b090a5605a845f063632fc1a68d2b011a1c7c06c846f07620e8c14a9195265607140408059017a1dcc43087f507ee0abc49b87490be249e21fbc0b51a5601641fb8d55260e367265fccbf19c235f607280e71b4636146bcd2131a5d24de6cf8d59126e3602670c0b5265602040e2831b197e34ac1518059017a1dcc43087a70e3e117c8ca8db7054600dc02c8d5d1b4608342f8837b060608f265fc34d063530761d880ef09210c6e05a8037197e0c6c97e8d6b05720dec1bb800906060c941be921319da348c07e817125c50c6e05a8cbf1a56117c046932b038a020438f8d73183a036414a82b5055611bc1fb8d551afa0ec42f880e704a20c6c6ce4c1d9ae602d465f8d2b08be00dc6708c1d23d60a7415383771aa20e346a94c1d8e3e0234138803308da11c413682730da6465436d8615265607140408059017a1dbc438876519b2331c2409309183935b66ae8d398be236da695d1f11b5132fe130845f011a1c7c65f80d908de00cc14a8d73055609bc69580e71b0934ae05a86d30e3e117c8ca86db0c2a023423783b108d64cac0e2808100b202f43b788710eb633d460ec72b0e52124436080a502e2307267ac0591aca36f46c68db304a200fc20d8070997f33841308cbe99c3039c06f8d731b0a4c246634cbf816a0d8c8f5871f08be4654046932b038a02046e78d7304da09c4019846d02e232fa66cc039013132fe238827300b202f43b788710eca1b4c36d86150e52026c6639309014a1b0460eca3514661aa63428a2c842302f43bb8827109e1dcc43087a723ae08ec34a8211061a1aa48ae493784a24a32346c05901164b4c1388d5b004a00cc10382a71a8a02f4126803d0ede475c43885e90d1a497a401d27d0f61138e073849509c51ebe12a91d68e93016424d87490f5d1f7607380df197d1ebe02c87f50f4e0fcc20d8d571afe083412882368637106c18d4779841a1d0612891d688bf14c46df40b59b9602d48fa8da288bb0af46d1445381160adc13880330e3e129423740b5869a02d21a5c2b71ae502d6298871f1b7e0234252846f006635cc15b8270806f02d401b8d18859b135c091411f9bae13846814037823e074401b92fd02eb4ad46b9411f88a600dc05a80d701aa1c7c08f81751a2a46549a1922e82eb047c05a803725fa48440db80d701aa01640ba82cd039e07440e98d390fba02f43b8877510e621343c688251a564d0c1a5817708ba1d021a5c71f1a5646541a58d6d069a33846d0434b8e3e35ac9478ced1aee35ec626835b069511760bb80fd08bd0b3622e89370599117e1a68cf288bb1ebc06a80d7006e047c16681df1a72077497e8cf518390b3601b92fd08ba1ebc06a80d7023e34e48f882a3059a48a46b4445d8f5e00dc166811f0fba05d405a92fd242206dc02c80bd08ba48a40ed91f1016a00dc97e9211036e016405e877110e6200c0ba871f0ef233648ca8d79002603f422f8cf89af333643bc871f232a02d401b92fd242206dc02c80bd0ee621843c1877110e6200c3b788710eb605d46788cc909ae35e422f8d929af3035c06780590746001c205841500dd336608f8d908ef300dc97e8d6888bb1dd442688250ee221cc401878d242206dc38f81e108ba05dc0098d73069a367c6d4919508be368222ec1b70186032438f81850ef235b41a68d9f1a5246540c381891b4233646608667009e117423880a89adb0d346d447798e3e348c94f8d770aee07a49638ba0863f1de405e4175823e00dc97e817503a2074c1fb834d063d2d3667f853119f105d608f803701ae035438f8b4d03be34e40ba8d6d1af246549a1834d2555362e681849919f135e60ef811f006e4bf46954d6da5fa35bc9a18cf49a7334e415082a31b3e4d0c6d44d39a5fa35ac6b793431b4d05d605a803725fa48440db8059017a2d340b88d390ee621843c1876f10e21e540ef856f036e1c7c0ba834d244a34a269cc77310c21e0c3b788710f2a077c01b92fd1ad647e46914d2b9ade0d346cf4cf5a51e12646bd4c1d816a00dc97e9211036e016405e877310c21e0c08f80d5019e35bc6918ced25e634e41818afd04b6091c3038d78969b047c05a803725fa48440db8059063e1f745a681e1183a47c415180bd0ede1dcc43888610f2a1e0c0b88cf519fe362c6994cf582e200dc97e811f063e02d45a681e1183a47c415187dd242206dc38f853119ea465469691d119f133d608f80b5006e4bf490881b71a56474467b4c1d859a00dc05a81e12452047c06b80d5268636425a6c037023e4bf418f81db069a0fda3eec0d701aa1c7c991932b1b724d1452147af823e00dc06b80d526450fde38f8d9f1b4a46542988da0863f4a3c2988d76823f02d401b92fd242206dc02c83f7169a047c68e8d0b257e0a8c05e411f863e047a3a0c0fd19d90c7e3ee925107ee0f8c01b92fd0e3e1b4c36e81e303a2074c42e8d6b1b521ebc67984ff09c2368433385311839047e18f87dd24a22d341fb80b5006e4bf490881b700b2047c3a080bd1ada0f8c38f86d30dba13fc0f092d123e11d063ee9251059a02d401b92fd242206dc3b888730f1a05dc07e874119e5047e18f87dd24a22d341fb80b5006e4bf490881b700b205d408f80bd19ea)) (q (ReplayFast.packedGroup 6 0x70c0408059019a03640b791eb017a1dbc438879d1aba0d346b98cc304e209b401c8d47040e09cc12682208f1b0d346dd416f81b2070c05a8081006e016425284a91b7e372c6ae8db7074e0a9405e87710ee621cc430878d0fea330492183f307f233ec20f84d702de3722660c5e90bde1a7435b8dcc997f022c15580da997702342354937869a32fa3fdc71f0db61b4c6de8615189631344b98685069a313c6b782ab0f8f022c13687bf85b6036a0b7c14102dd15e66a7831b1975117630a82a98be2312a0b9ccc1063635aa0b7c0d30dbe1b4c0b78133028e0ca20b7c1c301b20334040802f01ee040413892ad02ed02d60b78d7d016a47e41548173126e0ae400485790d4905ce0b9871f016a00dc8fc858b0b1e05bc935872b0e521f1c6db42a982e602d42b782a908ba1efc04080370e3e35746c28db708be09448ca81c11b7e1264946928b1ae51efe22e871f016a00dc8fc87be88bb0aa4341817302de1c7c6cf845d232a4aaa154c1730e3e02d401b91f90b16163c0b78d2b0ff624dc6ae8d8505320aa249bc16f1b451fee3958729052a49ac3e3c4ed0b6911768f5845c8f7f162c2c7872b0dbe1b4c39482af24260ddc1bd85b5071a13bc196445d82e602d438f803723f2163c26b816f010201646cf923d19e603f40e083f5817a1f1409142a9806e016439482bd06ee0dec35086a506fa0c0c35386c30bd2185c30092f71ab209443df4173a3f205bc49b8173053a3382003c0bd0ede1dcc43888610eb61fd4037800707e10a7639482a882e724dc8fc816f016a020402c83f51a561274914829d0fea21843b9817301790fd649b871f23f235e43fd849507ea106c6df808d08de0ec46d643f5a3f224dc05a871f006e163c26b816f08ba35e401b80590d421a9435385e91b4635746c2925106ee09441fa837d0f8d35e66ae82991b091fee49b80b50e3e00dc8fc858f09ae05bc02c8da3057a0ddc35086a506fa1a9c2f492511aba36141fc82510f8f1fec16787df0f8d24de0b7893707c647e40b780b50102016414a8d2b093a48ac91487f510c21dcc05e81b924d635e4694526ba426368a914d22924a30e8c1d38dbf24731c7c917c08d08dd48ae1538d5ca453127438f80370b1e135c02c92a307f147e605a8d4302de02d42558d2b094e1b6c3698da323f236140048d5d0c2a17c4912c251155947e601b80d902de368c8f7c377071a365214ec29d054e35420b7c16f01ce037c6c28daf869a330a6abc6671b9d350e2538db699eb019415680da9987331c18d8d72852b1b6c36982948f87107c20d8dae8f5f0aec9a145798c064a721bac37508bf47bc67d445180b217a48eb825104aa4bda1bfcdbd247a340a1bac1c3010211421a5c0590d421a9435b85e90f5e3732154c2bb0d421a9430186c2852b0ac435086a50d6e18420b7c34d02dd083e2558dce82df070c05a808102de083c6b98453139249aa107c71f006e128c2c784d7011a11bc1d883a3006646541b180591ae64b4c229827123d60aac05e876f0ee621c4430875b0fea33d41078cc31ab1083e02c83f107f2106c2f88d5682df0d2c0b784991b7d05be130834b055202040e18059017a1dcc4308783016a00dc38f8d7302de0a54108820f1b6a48f425391f919f1083e05a81c30552020402c80bd0ee621843c182110a6614bc1074211806e016438f8d59247a129c67585790b1d083e04582a900b202f43b988610f061dbc43887bd06c600dc38f86df0da61f0c06880d90b1e135c661923d09da0cc46a1825106ea09bc13982c905960dfc959868523ae083c10843758ee621843d3876f10e21d6c02c8033040e08dc11a85e906160dd4674841508bd350e02c931f024e33ba661c76f10e21d6c3b58d428f87022c01b872b0e3e1ca4136827104e6009410382930f86129c2c7858b01b613b407685b48f871dbc438879d1b02350c12887c2852b0aa404081c300b202f43b988610f4e1dbc438875b07c60a546ad925f1b06094411b800500d90a560408d5d074e022c02c80bd0ee621843fa80370e3e17c41fc84d70b1e03641388d85040e1d020b7c08b0102016405e80b5006e0aac18d826d04e209cc012820702de32e414a8db499731cac38f8729094e163c2c580db09da03d42da42958ee221cc3a1876f10e21d9404080591a86330c01e829482df020402c80bd0ee221cc3a1876f10e21d9465c803d244a356c65d83a702dd489602c85f1049a475a65cc77110e61d0c3b788710eca020402c8d4519720e9c01c816f82de02521a5c0b50696373a8fcc58f01fa0c2c26b92749b771dbc438875b1af6022c9698d650ed635321a5c261006e12ac0e18cbf1afe0d2c6ce923d1b22353c6b38ced1b7309446d4c30b002136766db84951b7d35fe14d82a51aa10d2e01b8cbf0956070c0408059017a1dcc43087f50f4e0d2c6ce8d6f1afe0adc6dd4d9d8e3e12ac2c784d70386020491e8d911a9e11446764d918e520adc35086a50c021b0a6bfc0591ab235bc6c0808b056e09c41288207046d0d2e38f80370956163c26b80591b7e0e9c1fc85e906961a9265fc71f0956163c2c5872b0db61b4c39482b10d421a9435b861100ce13b42da80f501b6022c6b9445181fa0c2c93a40b5816a372a18dc2ab26110a5666c809508a205be0b78014816b0c6c05a8295069a32fc670c0091b45) (ReplayFast.packedGroup 6 0x1e144268775017a039406f8d23243a32f21e5c009016a1c7c0448037030603dc8f180591af6375c3e2808326561e14426877508b202f2186c00902fe00dc02c8d151a3a342468b874900ce021424c808b06360aac3e38cb91a0e32d405a8209049a037c8eb8685156d0c1613091eb0d1a002401b80590e3e0fcc2c784d70fea1134046846b08de11c4019803107460ec48e78d131a3a342492d803f083612741fc87f10fe61fe44388873104e1fbc3a187ab07964b94004817f0ce216ec02c92111a1608349229289002a0954126830d060a12dc41847f58d1a1c7c01b83f30b1e135c2c583e304c247ac36986dd0fea478c4ccc51b09f51fd61f192370012016468e8d091a2e17c41d383f91a0e1fe4104824d104e1eac11b43f38da6098436d83e30c2a47ac3468009006e016438f80b519861134046846f00620e8c1d891cf1a26347492d841b093a0fcc4cc87f510c21dcc1ba80bc99871b4c13086db07c618548f5868d001205fc01b86df0dba48dc67091e308a60cc427f82ab0542020c665866724be370c6618cf899971c7c0448037030603dc8f18009016a340c08f8d65061649d422cc0e501be1162229c72b0e3e114a3a4c00924591a36130800902fe1c7c66780b519964bf46d38d350e9235cc333868c9a6b034c97e8ce123c61c7c0668037030600bc07b8ccf09264b3c18183751b9633ec6b984e1010649d2670c0091a31332e0048ccf016a03640668261006e1c7c8f58ccb1a32478c0c1802f01ee09c493483751981333e06c80cd001205fc01b871f041e128c68c8dbf0306199c01782711ae5332e36982610db60f8c30a80090dba373c68c8d5d1b9617c48f18cfb09fe330e2708c3685431b4c36d83e30c2a0b3c1504cc1892600240bf8059064a020c05e877310c21e0c3e286671ab61d3c67c47c580b2340c3a78d64864b124c06c80cd00b20c946a78ced010a0c2c05e87c5250931260e38d0319f2290e3338cec8e9f0c2c09044599a6a487466542cf9af617c46a742a19a9e33b41858b6884c3368c1588009006e1cac38f8a4304c2002438f86d30dba12ac25482a11a321d3c8f18c4919f50a8600484ab016a12a424980d3019a0dd4158803700b21c7c1678d1501060a848f18183017a33dc07b877310c21e0c090845906163562624c4ff199d09866d183750562002401b872b0e3e0984521cd1908a7022490481830046040c52180da86eb002401b80e501be34bc663921d1a31098600484ab016a12a424980d3019a09841508083006e016438f80bd0ee621843c1837508b234643a791e30306114c67d4459801200dc02c871f1a2a478c0c18cf7005e03dc0908303259d114e07b845c86eb098404182a1001212ac05a849300b202f43b888730e8612a425280cd06ea35742298dbe86eb020c004817f006e016438f8d151ab236d40c1820d08b203dc08180150076336a130c26106e9290e07780f5036927261f88937a42a1d6a1bac2b1006e0dd414a86a100ce1f1c6b94375926e0ac400480cd094a12ac2548375059e0c9405a82a508a524de06f8cc288a7021424982b10012016405e877310c21fd468c874f1982478c9218cfa859f002401b871f1a2a0b3c6b74375801200dc38f8d09059e353a192c009006e1c7c68b8d71059f49040c140b5838e072c67f91e31a35002600480e71b0a02d400480e506e905be6aa8d2b0e3e1b6c36986151b3e17c462440b58012037c0738d851b5e368a004c0b502de0b3c67083250012114c5218d5c8eef360c24b8d88864b05bc1678ce1064a124c05c80b501021c7c6c2829d1aba09448c8826315110c961928d8486d708e41b5468d9b6e46546df4453a47636321b6c49308a636446ce42cf82de02d44e48ce1059e24dc38f8a8e864b35cc15a8d42859f33844e4816f006e0af41bd8d4b052e0b3c18180811aba0c9414e8cfb0d1a1d3c07e81c106d90b3e4e48d4b052e00dc67082bd06f60c0c1bb837d0102016412891e50f561e8c41388710eee1ef405e82cf038a1a9c3a786a09a97338415e89c91a8700dc1bd830306ee0df402c8d7301164b4c8f482711aba09cc10382510532486a670cda3069a09846ae89c9016a290e38f8251151d0b2604580bd0ede21c43de834b23ae0c0c103823904de09cc16449c982de361249bc25124f11fee6c484e119dd1e7638f8c4e8f1b17a495747499b9e1a362548db682df05bc3a4868c8e9f12ac6e5468d9b460d34130816e88bb1384091416f82de0abc01b91ee86eb00dc1578377071a484c693434b8e9e02f2108c29f23c905be6d180b5006e1c7c36f86d302de084449b89c91b6e465491e83311b1635741858b508423124c38f82112656375c24e849914861fea108c4930e3e0a548ca8d4b1b9505be0e18081006e01640b7834b126e47ac05e877310c21fd43c18dcf245208440b7834b0386020402c8037126e47ac05e877310c21fd46e792290e3e163c26b856f06e90d2e05a871f0db61b4c25384ab041e350c22e8d5c82df35740e1808100b205bc1a591eb017a1e346e7834d0e3e46541f181c30102372c3ce928f05561a323cec067016a00dc38f89750f3a036c1558d728f3b05a439580ef01ea330c69781b10312461a3c6c0b5006e1c7c36d86d30c2a1fec154878c869700dc14a82b10d42019c3e38d5d1ae60a94106834a82df)))) (q (q (q (ReplayFast.packedGroup 6 0x199c6b78cd5250a00ec181806f0246105426b824101b2102a14ec77310c21e0c3b788710eb6019402c8ce31b7a00ec036806f0246097420a84d71bb2181c207423b823e09840928009006e1c7c8f5829d23c6482411d81c7037a02d467b8ce7094e49da11dc12504c2047c8f5829d08b2478c11d868d19a508ee13091eb024a047c14e808923c6116438f8037030600bc07b8305059a08ec165c4991b9d08ee95380850e3e022401b818301ee11648f18059017a1dbc3b9887110c21d6c3c187c506ea08ec993922700d908ee0428059017a1dcc43087a70ede21c43de8273001205fc12882cb0d0a475c11d820907970c2c674437580b233bc3a78d50859b1c7c04480370306040c07b80310046478c1f984b707950a7600480371a3a343468b8d151a12021424c829d038e02d491e8ce4853b039c02c80bd0ede21c43ad80e700121dac683411f84c20494004817f053a4bf43a491e308b231243a48da707c648dc08f8dbf0e3e022401b818301ee478c6d3800902fe0164042834b017a1dcc4308783199e0b342c7430d870607b208fc7490e3e022401b818301ee478c1f19237001205fc02c830d010a02f43b988610f060d2c1ba8667023e048a1bac05908ba35da1a5ca431a050c3602c8d7119f2370c04184e107e90a866c18d670cce363214ec3e304c20494004829d23c60a8405a8ccf09c50a86092826123d60a7438f8089006e060c07b802f0da6478c22c83e30dba0c141ba826123d6049414e808923c6116438f8037030600bc07b830507c648dc02c8435017a1dcc430878308d6098409291eb053a478c21a871f011200dc0c180f70dbe1b4c198845907c648dc150830d254e09cc1a544358dba1b4c1f184ff0db618540428dc719f2370c92f84e112c50d2e1288059199647842f8836506950c366c1931f19de1fec042927485430a7404491e308b21c7c01b8183005e03dc18283e3246e016422982a10796360c041820d24be1d02182c0d904e2330214ec3e30da61b6c30a80091a3a34242f88009244a3432130c125060a0a74186803704c2071c0e5845e84c30494182830d0ece02248f180370e3e060c08180f700b210d42c784d708a233ac091877f10e21d6c1304451860a1c7c01b84350b1e162c092830d0ece478c22c87f1056e35fc39587291b0a09443b184ed0b6a48741479263148d04a6185812884c304941304435824a0c1418687670112478c01b84590e3e060c01187f1056e00c46bf805908a235446a78d59264e3584041843524f6180405e8d630ede09749004451824a0c1418687670112478c01b84590e3e060c01187f1056e03dc0188d7f0eee09443ee8763086a11446d48cf8886b10d434d47639b5233da21ac6d30e521b74206841309f210d43614451841a020c02c85e908a2491424b87ab19fe209c18587628eef04946c18d81263e33bc3bb808524ea1de426b84128fe335fc39486a50d421b0c30b860125ee356427187ef9b7233da3eecda919d91de66b38777041a11423b3cd7f001200dc38f8d0d1a2e345468480e704a21d9c2c784f319ca071c6d44767801234546c88d0b041a05fc0428d0d04a2039c02c80b51a364774228869b0d4e098c8ef430d860a049414e830507c633848f184e3024a116436f86d31afe0cc418682b708a6360c346cd5b1b7233e2271c009006e1c7c36986dd038e06f405a8ce70b1e162c2d184fa88b300dc07280e7247e1f72229c3a7092a02146bf871f011200dc0c180f723c6016405e876f0ee21dcc438887310c21d6c3a187830f4e114c22c846b99d649c409144598e3e022401b8183020603dc8f18059041a005401d8cd7199a094418591e488a71c7c04480370306040c6b38cd524c2353a186c71f011200dc0c18023005e478c1f186d30dba1a9406d82710bd2037418683758b1e26642c5430d9afe0f8c00486d30dba02d427f830d1b06356c67c8dc304a213841858a4a861b016404284951ae635743bc8d84860b0494004803700b21c7c06680d301b2124c25584a906ea02d467091e3030600bc07b810304e20c941828d811b6a33dc66d8085017a1dbc3b9887110c21d6c3c19261024234446ac4305824a0364066871f006e33840c1802f04e20c9400484ab016a034c18282430bd2180c1864325a4161d9c6b3430d9b9a35cc6df8d850106138a182c0d9019a1c7c01b812519c2060c0178271020603dc8f18009095602d41ba849300b235fc1928083017a1dbc438875b04c30dd46ae8cdf24c23612092cda304c200dc395871f0d1a049497e82ad08a61d24046846b08de307467a41258d1a002401b871f060a0494046919508de34540188182824b0c1413091eb0d1a00240bf803700b21c7c36f86d3061a02248f1818308a60cc4011803101ee040c15584590b1e135c25b87ef0cce356c6da8cf919ba0834276830b1b8204943c2884d0f5208f426585e90bda36ac20684311b891fbe8f18d7119da071c1f944b78e3e00dc2c780591a06338c6bd8d651b7a071c185820d09da1f146e98785109a1ea411e91e5099617a412a8db3081a10c46ec445985561c7c0448037030603dc8f1800902fe016405a83cb07e64a3c6ad8cf9041a0c2c09082630f0a2b3442682d30f522db4342823c87e71c7c0448037030603dc8f1800902fe016404284990cce353c676830b0242) (ReplayFast.packedGroup 6 0x4a4c05e420f8926083a11ccd2d0386020438f932b017a2e843b7817110e21e540f6412980e205bc69b8d8502ea34bc6bf8d5d01d20e0c0e180810e3e01740948499017a1dbc4388795041e081c2c5420f80ba022c06c826d04e647841258d468253017407483830386020438f820f0b16163c26b82070f321e6c430884d0f061dd405e849506fe03f409442078b2207c20bac72900e20e7c0ba80090e3e325c2c48d3a82eb1ca41cf81751b9505fe045829304d905d636f86d3059905be004816f02ea05fc1f18ca682eb01c469b808b056e09b4138829302de03b410380251afe1b7c369872901ae073c35286a1066217a40ba843503a6073c0048c9b0b124a0c649805d047208dc18587da82ff01c469b808b056e09b4138829302de03b40128d7f038602041b680db095612a4925817f04760adc045826d04e6002464d858923fe4a0c164878d23bd05be69b82b7011609b413980711afe070c040816f1ab6360c6a28d2d00ba092c1c180e906da47820b7c72900e234dc04582b704e2081c012801d02de030c06b86a50d4205d41ff80091936325c933928300ba0e0c3e04175804a0074004872907fe327a0b7c08b056e09b41388293040e00941398d7f03860204004836d02de12ac06d80eb08a2327a0b7cd7f038602046c2845101d6036c254924b1aba02040e18d7f02de1dcc43087a70e520e7c36f86d302ea0cc41b5853104c23524125823482eb02040e18d7f02de1dcc43087a70ede21c43de84530bd21a7435384590a62050c0ba44599a663524074824b2669114e11b824b028634f2228c0091936325c933928300ba0e0c8f0443580920ffe36183f38c9201ea1f1c1551b250ca61a68d7082ff002464f817f1b110c163ba80bc859f1b7c3698d89059b14c40ba836b02860cc211dcdcb02ff14c40aa81758dbe1b4c394832907360daa0b7cd851a5e372c074932480e334640388da2824b012406180cf01921cac0bf411f994605546c74071823e01c406a80c900121b7c3698125194e356c0ba833119f20c2c1a68d7104e20f8c0b78dc4824b01c406a80c91a6e09c4395831b0dbe1b4c0ba8331024a047c36d8729017212341f186bb0c1a0fca0bac071039e049408f80c301aa032439480b91a6e09c40a183e3073a1aec1734125824a36fa0b7cd45049e295a092c07101ae035435086a5023e030c06780c900121cac38f86df0da61ca40b783311a6e0c6c136827105b200741b5812503a606c4166823b193601ec0ba8d52859b0dac0b889e482ff05fc054417582b6100c96e41738a4a16d20b7c07101ae03543508b4f023e030c06780c90e561b7c36d86d3039e077469b831b04da09c42f081b105b2007405c814300f60ca409b843306d632c42988a271baa35242ea8db0823f020403881b701ae492c14a923723d6047c6d08d551a56367c92383a70be205d467980fd02de199c0b98d3f008600543a188730ee21fcc05e924301c221720b7c6d31aaa035c14a8d2b1b3e17c40048ca30db61854395816f0a6205c46d28a291b1e074c154c14f035d05d66aa80d7052a34ac6cf85f10da61b6c30a872b0e3e04740e792351a5214c40b786671ad605cc18d81890362284208fcdbf00e2035c14a86d30dbe047c19882a9011e0c6c0ba82cd069a15e2166c30b069a33b20bac34d02e90aa636986db0c2a373c6ae872b091a08ec69c82cc823f01c406b82950dbe1b4c39481cf03ba047c0a18329073a0dac092c5311b9501c66d18071024a022c1558271004a007418d86df0da60aa405c80f3059e036c198830507c636fc39486bb0e5612341f9ccfb1b9e0a841668b6b0d0a2db21f1c0f3004a00741bac43900f50c16079840100f50b3e092808b055609c401282a9005e007436f86d301e6050c06d832902660ffc03d42a980e2049436f86d305520cc46df872b0636123436986db0c2a373c167823b1ab90b3e6b682cd8e3e2d2c5b2845516790aa605c81431b29047e36986db0c2a002438f8c9b195e32942c482a880e33464092811f095201c46d1411f81160aac13880250f8e1a82038c12501160aac13880710172047c6df80710da61b7c1988cfb1b9614c499782a18616357208fc02f004a1b7c36986dd02860ca408f8132853b495404c42618a622d341858d6084770c2c67d417f890e10cc03d41758db61b4c6b78615059e2da2092c1751a31047e0a284f48173002465440b58a623662004d1f5001101c62558294806f4bbc98d838d065900266d1812500121c7c08f919500e24bf41928037016a128c27191e31a3100de38f91951b6e1c7c046803700b202e4670818308b200c407b846f0926128c0bf8609017905fe02c877310c21e0c67d845d1b9502e68f18ce080e31c7c08f9195024a002401b805902fe02bc05c80b50946163c91c84e309ae0e8c1d891e309de344c6868d151a121f0c01f8251139201c20bfc1251afe1c7c08f9195089a00240bf8cd31a2a356407391e30fdd05fe08f871f232a023401b86df0da61b7467091e303060cc4018846f094633ec6ae8dcb09fe0c2c2708b48823f00240bf826104764bf43a491e3189236fc130823b25fa1d2438f8089006e060c08180f7006200bc092845923c600240bf82a11b4e047c02c8085053a0b2c05e429d801205fc97e834b00ca01643b7877310e221843ad8783053a)) (q (ReplayFast.packedGroup 6 0x1cac1548124823f035c93282610e5606c4103814f25321e14426931d1ab903de395871f0e52342c6918d770a62056c0a785af1aea06bc94f8593141d02f6038931719f501c605e8d9300e202f46c7407180e2478c05e80f7039a05a436f86d306561f4408f92fd0e3e02240c18023005e090415d823a823f01c40b486df0da6478c05e832b0fa21ca408f839b01ee073490e872b0542123416440f780e2047c05e832902d21b7c36991e306561f44394839b02de363c16780f725fa0c9207bc071023e02f4194816f061e05a436f86d323c60cac3e8872907360224395871f06d6115c16792fd02c2473c0c080d50186076414680ab036a05440bf80f71a4d0586187806123c61b6c369802f020609041228161018a0aec03d843f047105be038830f00c202f48f1872b03ba030c03d81f1254205bc0b041f18e5612320eec071061e018405e91e301121cac38f92090306040c0da816101d601ec0b7c43b090d02f60b78da30e52047c1cf807123c6002439586d30dba02f46538d831a5a33e40a780e90706056c6e081dd03b2370c2d784f909b6164c5c841dd9b82478c67c8cdd01f2016c696929b241206140f6879910c21e0c09184d709b64b7c6e140bd823e083c97e83250e520e7c03880bd029e056c0bf805b038e0b2c06a81d903e203dc6688d311a6603e426d830c81ef1b4c8f186dd09f21ca439585af038e0774074838301ed07c624b934481ef016c04280890e3e03dc0c08185241907766c381dd1b1103de02d8065005e03dc120830303e20482165c071023e1ca41cf92fd064a02f40bf81c700b60224395871f2412060c0da80f701d60b2c1668307061b07c409143079a62135c26d92df1a650b2e032849301b60aec16542cd80e248240c2811f25fa0c940bf81c700b6021416680e907064832166c11f1b0907c63c2884d0eea0c320bfc085023e4bf41928729073e01c48f18ce719de0e0c0f882cd092a362c0bf8cf683e34bf402f892b19ee05fc1a540bd810a478c0048c9f24ce324c64b805b038e0e0c1838c9101f20cc40ec8cab092e02f43b7877310e221843ca878303e2048409183030ae20daa198c00923c6324c02d80850e3e48240c281ed0f321e6c430884d0f061dd409180bd09ae124c24b858f19550c1e0048c9d193e4a84647828f04ee2b82107cda31b7e01c408f91e30dbe1b4c1988729073e0dac0b487d108ae083c0a7815b23c609846bf8085059a071c186877310c21e0c1a381d906da061418380f919bd0db60e391e304c2022438f8181253203dc18581231abe136c6b04347a3c60984044871f2412060c0c280f7060d0c3604280bd1b0a03a46974307838e1dbc3b9887110c21e543c1812106163544690927306190b368f18ce719de06f40748383017a1dbc438879503e207b467e8593030a33fc0ec9208841f478c0048c9b193e324c64b830b07064a0c524419f81f2048208fc11f055a019403891e30112002438f86df0da6067c0e680f5030600bc00d92cf04860cac1c992eb05ce0fcc654419f9b2a01c408f8065066a4b3c01791cf03b21b4c8f186dd02d21f4405c815b09f2053c0db80d70e561ca42d8819f1a5a33e46e08dc303bb164c26d8c2c833f4bf416691e3055a33ec6e5805b2646337c0cf84e101f246220cfc05b0d4a17a40bf81dd2646490c6e5411f80e2083c8f186df0da60cc4004811f039a48240cf921d02d21f448f186df060e0bf2164c2c906d50a861508cf0865300246504307872605541b580090e56326c6538c93061611542468b40841f083c6d142cf859e0daa11dcd690cce366a107c07123c61b7c3698331017208ec8f581690fa20224395871f060e4a9c18d82ab04e209cc0178181036a4b240a7820f1b250c1e03891e30dbe1b4c198823b02d20c1c3e8430f80960224395871f18750c1e6df82cd9aae35ca11dc2b100e2478c36f86d3066202e40b487d101121cac38f823b063609c4246802f030206d4964814f059a0daa167c45519e20a845a0420f810a083a11dc2b100e2478c36f86d3066202e4079806102d21f44395872904760e7416f836b05224a84024816100f610ec24382cd99f60a846df82c988aa2d02150c30b1aa508ee05c86df029e0bfa107c20f06d6098422b845519e2071c11d8003053a331a130c05b00ba33aa11dc0bd0ee621843c182a1024101c60388d18847310dc305420f9a5e081e0708cc683bb12546db40719b464adc038417f89521eba038cd1900e2368a0bac2b70d4901c66ca807102df055405c41298d0a312a038c16f00e235fc36f86d30e520e7c09481751ab6360c696805d070603a411c8dc303ba0cc41038cf882eb04a406a80c90e5201c41cf816f0dbe1b4c0ba856f03ba0cc4107826d02fe08ec6908d2519ce347c185824b14ad08ee13986df0da60cc41b5852f0a6635fc0e1808104760e0c07492b108ae0984332865f059233ac5928347060d0b2602e91e104960f2c59242619aca353402e824b23c108ee36f86d306620dac2998d51263e2c941c092b322c20dac0b889e5014a2d02107c6df0da60cc4394839f25fe0c3c1c192b106964c3c3338d4f040f0c2c59241758e5201c41cf800902ea0b3c64f41298e5201c41cf816f1afe070c040871f0252356c6c18dc71a5a01741c180e9065208e46e1820f0b16081c3cd884d0eea) (ReplayFast.packedGroup 6 0x1e96055856b035d1c9e13a8e16844308343d8872704411e8e0aa90e4844301141104005812a001413447a1875e0f723cfc20b007a1e76134880300d91e6e021820b0f27025496d82688f1b117c33283888f17159c10243b5876a0ecc373478584e6029a3c1c2bd06f11dfe14b803d04ea082c13487b10e4e08823bcc7310e391dde22e85a90b291dd62a3845c8ee71df4036432f84221ea4302840e864f0c9c36c832e8ee307148e842a9852e0aa214ec07f05391dbe0dd8afc8bf70edc2fd4767892e490a3b1c0fb26011d7e30b841c833f06ec0cf437580ce0dd23a7c1bb19911d2e0dd8cb68e9301fc66c4747853e1e922c4c0090b1101b602c806c80e70164039406f80b201ba03ac05900e908d602e8234813301fc04c4269810609a20bbc08102ed025603f809487e3017c1f843f980be0fe211ec05d047908de02e82368247016c091412780b6049a090c05b0241116e042845a812f01fc04b409b80fe026a3a1d149228d1d0643487cc8e7f21a441a445990f21162394c879101110d643084348e4f21843d046d190e2463a208c87108211a3643888008ccb1fac3f446098fd61f622eac7eb0f7516a6417882c8af320bc4114549905e205a2a3c82f101915164178792875b21641d6454390b221222a0c859108114ce42c880a8a5f21643ff44e390b220da21bc883086d12ee4418844896f220c41e446f8fbe2142236c827109d11ae426882488d321343cd441390e6104a233c8730f3d117e440872688bb21fc393445990ee1c9a22bc8750e4d114e43e872688a321ec393443f90be1b4221bc85b0da10eb63f683ac802b1d2c00a44358e8e0052209c7430029104639f80148477039402c823a84230174108440f81fa016c910440d80ca4b3a205c73123490ffe0468466815b021c05640ab810e02aa120c06504810fce046846887c70234236424980ca0922122c0650489090e0328242848f01941234271811609c2135c08b04d509b6045826c84df022c13743cb8e3e150a1c0c71f0a890dfe38f854686db1c7c2a0434f80ce1032099c063026502a604380a8814f021c053407b80c201ea0bec08902f905ee044817a830302240c0434b8e3e15221a3c067081d0cc60338410864b019c2054037889a00da18dc08b25c90c3e37b91a8861b0edc8c04307801232aa167c009194d0b360048ca48597002464f42c98012326a150c00919250a6e0048c90852b002464a4183801232b2008c011030641ac85c82951fd23eb485182a11cb20a6c78e8139219d0aa68c682688537094407481b9041a020414c805d01f6061c14d803b24c20e143ad875f10e2218439f878b0f461eb43cc801502ee49148f2826903de16fc25d834f0de609e42aa915c8543050c8674295827e433a11dd2f900d908e6073803b01f608ea0f8c7b110c21d7c10e4183830607c400882391f2e412c71c81c3052a3f5c1c1829b1e1e04e484c429b81ce061c97c9260852b04fc84c426181ce08ee3be926084730d347dd421d81ce49820f8c01103e2050c84c420f8df21c52103c2070312061c73f42079d42063c78141f1869a07760a18fa281ef1cec8aa40118022440c07b81839f3a0d3484940f783ba03dc0c18f971e9a3b0c07181f11fae0e0c0c481618386058497081ec8307060c1a68f3083070834041829b038e0c2c1a68e9304ee09a40c187b083bb03dc0ee90aa83e3055484c41dd869a3cc40b781dd01d23dfa0eec30b038e083414d816f1efe0e0c0ee818390c2060c7d141dd810603ac3cc87b103da09a40c2827324a5060e02e8783033e05fe0a78ef482df05547d141618386017418592f28023440c00880f7a0960d347c6401180220c2c798834d1e99004615280f71bf63e7479880e704a2071c00840f7869a070c15280f7212504962d385a90e5d047e033841281ef3d3471c825101ce004205ec58b0b1a12f42a340b5a0ba0c2c7ad403780e21b7c36980b523c600da05ac07124261cac05a831b036202f40b792d8817b01c405e91d323aa0abc1bd80d706e602d48f482d90d420324972801d010a484c0db81db03be0c6c139811f02c247c438f80f70249047e004811f192503de03882af017a0dec0ef92b901ed058636d86d30c1a0dd430a40b582c24b6403882af017a4ae438f8c4d00e20dec0ef80b482c301c405e92b91a1e02f4038816125720abc1bd80d706e635a433391f10d420b6438f826315fd058603882af06f6077c95c80b481ef02d468740bd81ee1b4c36f80bd02c20cb20b7c71f1a01058636f813705f904a63ef8806824b04a43ce40f7865202f6181807124260abc042872b071a4c5c1bb926503be02f407b8125063647a40d88273023e053c6588a32824b01c4157838d06ee030c06780c9262e484c39586df0db61b7405c8125009201ec0a7821d035e042c01a80a9079a121a092c071055e0e341bb80c305220b7a07bc0bd00e20abc1c6837703be0324909931724ca098404283630e5603dc18d91e925ca06c4139801d023e07c40a7929919621dfc3c1887110c21d943c781251a0a485c42e412584e6346404280fd02ee331422a80e10135047e0048c95192e162464c8c8f01fa010c0c480e1012a05dc3b288710f1503de03882af071a0ddc9099317017202f40ef80d701ee199c8f88295024a047c697412580e20abc1c683772426))) (q (q (ReplayFast.packedGroup 6 0x8460308f6d225e03f409184db09ba0c741ba911c83bb0e5439741bd9bca061c705417f8ae207ba071c2090ed647dc11a403f85de0bea002c0052155005617187390739001683f8011000a05fc7dd8015242606e47f94015853e083400a803f049a038c813416f88620d3a071c0e301860e3497640e3871a0abc16f82731dc6038c0c7816f03123fca0b7c14b1e4900fe00a81bd041a0a7c01f826902de0d8c1a487bb0ec211a43ae925d057e3b447f08039055209fc0c481ef012e155c8b241bd802a05bc157829f072207443d7875b0f7505be106829f007e09a413982af071a4c5c16f80c30f5e0dc43ad830300da0cbc01c8e86802b484c0b7829f037a1d6c106928104d209cc3b084692432084418181dd1fc208f400a8f16847b03bc02780a7030a1ef2103c06303b6036a0eec1bd0eb60a7c106928104d209cc07782af071a0b7a0dec76b207505fe3a38fba82df093481d40758d721cba01fc29f010601743d8925924fa4a1c982806d00ea495c249803f007210541f585e91db21e7c76f401581f600ec0c38772800b41fc00880051f76005406180f3055e0ddc1c68e4c802b39b400a816f041a0a7c0de81dd02fe409a0eec1891fc106f604782af071a053c16f820704e609a43da876d012a0104792416f82aa0e44157829f041a052416f827304d21ed43b687a91e2d00560b781bd002a4c5c768401583b60184157829f041a020c02e80870286036c2498fe1037200549608305030a1ed423481ed265a09a20ded0e5055e0a7c106805d071a053c16f827304d2020c2b98ff282df04f408781551eb5043e0e88391055e0a7c10683710606103c3c082df24b209cc134401580c2020c04391fd01b609cc2499296800b41fc3a38fad1bf607740878e9302de3dfc0de829f041a020c02e830b0efe3bd40208195033e03e43c087870c0a005492e925923da0c140028097047a09f413f855b078612d42df83ef075a114a087c1dd02de3dfc7c3830b0f2e06143c9804580ba067c02280f9021d1e5e14f820d23fa09cc13487b124621e5c0eec1dd1e611e5e02e830b033e1e4e77a877f829e3e8a3bdc2b105bd1d1e1a69102850b077c1424745820204ca345d25d0f2d0e161da83dc855300e40c4823a850b0af48bd4221894e13cc1984193a4fe07ba008d0e5002243120bfc27b0f35043e345810e81c700e406f879280230884008907f0532038c07482851f2e3a4c106827704d21ec493e874505323e5c749820d02fe03a40ca804103250a1615487471d8600e40c48251037203a411d806d070a1d743b0925d23e611a404a809703de0a142ab845f0c121dec78781391e9a450c3a5477b81f6043a3a3c299041a1d1c01c877a8e8f09443bf8ea8855342ac15487a30e8e377c6f78041027237923a3c14f1e4a01043a347a38552083414c877b1bbe1d1e0a18e868553083414c87470f4603a46ef827703120aa413447a3829e03a40f18299040e1e8c79280411d511e8e13a879b008a39fa3a3c20d05321dec6ef814f0e8d1dee074818903251d1e10680e903c60a641038ee3032709dc3c940e3a0fe0a6411081931f2e3a4c7bf820d04ee038c13487b124fa05543a2cdfb04a200e40364193a0fe08840c98ec31fae055471c825101c61d1409f8f4c8e8b00e4036875d23e603f43a2814b1e1d1d160c7810e8443431411090aa8e4f0314061837685531ec43e092310606103a11cd26f08ad088683f82a904720aa439382210efe40ea393cdfb0efe3e1a345d1db0ef50aa686290ab1f760a5c041804901d6004483f819300ba08340f180e9029e050c1548573837215ca110c01120fe064c110814f01d206e4106805d052e020c3938e170926083413a87470e8a17a4353868b1cde0af43514727a5821ed43938268863b1e943d34221844203ac18e42218f4637941108e168f87048c98c81768f8306e43d984690f7b4a440f647a383c6083414b804902861e8c154c26904e60aa23d1c0e90372017414b80830ae71ec43d9925924621e44234930503723c940c380fb03de05dc29685730f461e960ef91308f4716442498f6d2262048c26b8586863b030c062837b06060c741978dee85531e940534193a0fe064c1258fc50552092c81342a982aa08e612582511c2d07c61819274832741fc1068297010600441b187a301ce07c411c8ea104ee00e413482a90e8a1ed43b68749012a19e42af81930f191eee03680391da11ebe1069219046a1e761818370847307c43d180e720fe083414b823902963b4413b80390f3908e60f887a320fe1ebc073820d00ba0a5c041813f02b208e413b8e7f1d0e3b9407d803b043a07043ad86d123b6486420884930246495c1d184d709ba17a408f8ede8473083414b82690f6249f411c47af841a0a5c7688f1704ee0874401826883e307c43d1877f1f8907c63d181f120fd1eb6254879f875e0d3a11cc21d1e4907c63bf90270efe03b4073820d00ba0a5c041814b027e08e40f88f091e82061413980fb043a00ec0e080a70eb61044368801f00a2476c90c84932062048c92b83a509ae17a408f9032847307c413a82391e1107c6073820d052e1e7c13481f11e111e9e89985ef0bda44743d391348f473fcc3d18e6c8f57199422f47a98082063c04a47a7857a12a406d4745852e1d141344221841a0a5c13a822104d1) (ReplayFast.packedGroup 6 0x1eac06580c906e2047444988fb06b6152c04380890e9211643f1838903c6216409c885b1f3d1d26043808b123e0a4446e411d8282152c3d5811d010e022c17686ef0e9222541ab83150f961d043e984590fca450c1c382bf04f20a3c44747498192032c1b887ab005204cc05f808d010e1d243a88211040a216409c885b01123e7a42cc08701121f5643087d48ea32164434474986b61bbc176811d0ea105063d588af0e9204ec0a389370282290a3a4c749126d28a63778a28926f03240148133110625d2440c08701160d34762818f1e2121864308f01031e3a7a434c7ab11360d6c48286ef05da047406580c9010e0dc4492836511020c5443083530f9b1f4c3e5474981921d243d580cb0f9a0dc448a886910ef0d9449c4869823a21a40b8808701123bcc7488195110224e2434c6ef05da2254259854f06ae0d9418a87cb0fa607cc22c91430cc222923e6c7cd0e764b5a3eac8691ef51f363a487cd027e0c023e6c7490f561f543e688af02e221dc4bf47d5912624dc0b887d48f9b047419f87cc93930e9c40347d5810e02244e48ef88f9b1f343ea4a4382e2021c0448f791d1e065477847d58dde0bb452187d5113d290e17686ef0a2228a618a870914231d5c43747d586b61d460b883530ea21f524e4cf81032a3a523a4c0c901960dec3a449998a9221b48a5491f8cea24323a4c749011a241e038872e90b304d409c87ab120a216444d47498e92241a42cc8591249241e09a81390f562454457885912721cec4bf474982721d22441c08d011221fe25e837e90ef0334065808d0116022439c86a10a223efc7de8f990cce268a3a4c511110501be01c806f25ea1d223d5c11d010e022443b887f0f562664483872d123d266606480cb010e02241b8887d83f221f24b1c51112d925662888978920f241c493c1f90739247e0d881350365241e0468071010e022c04481170e5e24ac0d6856b0aca078c4838881124e247c4928959125922061ab8880920f02340458089120e23fc482890d0a22256622a90ad220a0d347de49378a22241a493c511124d24ae04380890ad207ec0d84883811602247d3909d069a434a440c6ef05da0d948dd487f810e022409f813903591eae01480c910ee04cc065808d010e022443f81e303f204d409f837103661cb42a5856b10f22564488893306ae0d9476790cf071211d43d5487f810e022443ec117035921ee3aa84ce90f31be438c4877810e022409d8141035921d606580bf05c5204e409845090e71eec26648718df2148439a871890d33bcc0ca8e9090c3061c0c48e7c90bf063c752485d9f3e3b3c0c78f1490b3021c42c836510b73b3c0c48fdc90b302241b28f9e90a33c6c7d3818f1da9213e15982130485213602880aa909319d4131845724de0d42422c21904361b9a208c05d041210420b7c3af02dd210607a839305bd20f608c8300906f03bc14580aa906b075c0bd483183a2036a0e9c0f503a6036a417c4a9066120b68ac870690570d741c444f1897e13c41dd86e6904b018c4124827a2960d7496543f18ea621aa1bac37507e1209603384f690470abc16f4817855e0de2406c5a908b9202e2b281b2901304248e6480788261d721fac05b07e9200e06c80c70486007403d480183aa041409947ff894e0cc23e2c4a10f891fee0dd9233024d0ba62aa8595105220ac408886709aa133c20c86c70e090b8617480c505c11fe62b580a503691fd6157837a8fe712ac27e47f18a4e464a3f7c7250a0646f23f6c5b90bb11fae2588503099d1fa62dc88308fbf0d0c95d47dd8e6a1cba3edc6fb0c9a1f6639887168fa312f41e54103820605ea3e6c36307391f1e25586a28f8b0edc1a743e18e621cba1ecc3d9003e0f823e0c4530ea61aca3dfc05109020ec41ed47bd8dc617923ddc54908b91ede37c91ac8f6b15342cb47af902220cc2eb86cb09991ea632785de8f4f0cfc18047a5825e1c0427f47a38e020caa3cfc7370b691e6e22985430cd91e5e39b872e8f27151422e4787905216523bfc5c500691dce2a4886d0e111db639c872e8e8f20a441588110d23219c26786c70e111a2e2e285c3006916fe28884cd078212422d9c2d30f7d10be2a7842e8b5b4b541c44573a5961c1229cc8670e1112d62dd866c88df1cec397442f896614e2207c2b525510036927800d046d0fbe2b1837e87870ebc2178324812b07b43458094876b014405443ad997648bc1d89170872b15a40da4375926e01ba1a4c1d5020a05ea197c525063b16cc39685ac850b04240bd427da2ea464c102423d81e608d6026916c838f071c1858120842312f42b0857b06d906f60ef858c827b44c424d911c821f14b42c740b5810e06ca059c3bb07721b9a039c567090d011621085ef00e647dc11b4005a15600147dd4011816a433a002c005008a00443a380e524263fca058c3b507b502be1cb872e808b3eec002907f00221d1c0228e6d029e4392022c0dd008a02bc6ef80e10162382a057c0af01663b440708fe0816702bc09e80dd021e3d6a057c1551fe60384771404581ba02bc6f280b1037a393406e80b11c160e3498b8def1c2e488c02240b19c9a04fc0878dee815f43940248087055e083405980af016203741c6814305be0b9c0ad82730d4e09a43d887b7246211bc0308f6d225e084407e812309b61a4489882852269)) (q (ReplayFast.packedGroup 6 0x32be16c83a0995b034c067858c86771bec19d87b684671dac3ad82330da1259637d83371929248649082c712c932ae801825720a5250603280611c56401c12b9054927b2504281850f127925064a0850512bd32a6125824d1c8d329e067806700c63dbc890830b0be2441c3c1913a994b17c412588c899471a8430949978686265c87580d3019e019c031858d0b161be425e84fa994301847274c9f993e422483c85eb2115327e64f912b0bda44b264fc5ef0be244fa4cbc9970e26034c06785210b1a43aa4cbc3431942033c06985210b1a14a44cb8c9e9943034c068806700ca1bdc38b86130e621a824cbc94b132e0fb44b44c9f80ce437a64ec24b1c91326e03280611936327480382551c3132760328061049e096c7154c9b80ca018473a9085049a40fa64cc251049a406264bc7bd05f53256032806305de0cb2649c5c10c21070e0e081c3237532468c2834e8f6312a41a7420b818e0314352404380860a8c105827b086a1ec41344c8fa39609020d1c1a3020531260e080fd030e1f0a61dc0eb00f5307622985430cd120862a1882096cb018c030820302bd2d3e1e38b4d8b76175a5a5c5690b61292e19a91c2931f19dc2aa850f0c5e25fe1e387ae92f30d844bc48e58b8223924bcc681012625de229853308f925d634285bd0cd125ae052828e92870f3c1ea8034815b01440564937932a189446b49278c761884465490d92a608e2476c6f70f6f1cd438b44ef810e022427747779ea2413c18590b084731ddc11c88f90f6e22bc19f88ed02e223fc04580891f2523b619f873b12ea1584046808906fe1b5c8a648e58c8a177a3bbc777047308e44d64895914a1782438c2811d791dde3bb833f10e225aa3bbc8950eed0aa60dc82a8912b0cfc39a80cb01920dec493477789ae0cfc06680c901121ddc2c388e5112a3ea2473c3a7100923964bf857112e91eee01582408eef135c39a8915067e0234044891f0e321404472838106fe15bc25786e5126e1eec476888f11ce15541ad88f10eed1eee39a87170e3224dc29c8359121a15543dd490d8a021bd4176889f0a52250c486898f12ee139c40d81f30b7a25e24c7c08d010e00b400c864307ba1222486c9430aba0d6429c894f078a21ca472c33f09ae247c043802d0032022c2b1890d07b623944a188ed113e253c1e280931d82098c4bc490d8e6a14a438c48e58ac6152c19f873509ae247c38c8501131e223c473835b096223c422e8549099a0f1429488e48f771eec486498f86b2158c29c854b067e11742a487eb021a0c0248fc0cd0192023404486d70b1a0d2a486d2bd0fd5203640685969217146443c423984722452348c567126d09fe10183a0847323e413f833f0d2222bc48582630cea0bb41ac80870116157411c897f1d7a06241018fd4921709fc4bc873b067e032c064837b1207080c1ce48fd8d960c0408684d2914b1b8c17d443f887e21f62a484cc90a3156c228427f84fe1a4445747ab8ad61232348c087011221f229cc6810f5509fe2ac88f906b20cfc452851104fe14e4377870910ca116433f898a8a7314442ac80870112247c48484590d22219408687090e16214437686331206147c47e427f811614442ac818506b2021c0448a4b131e242c8a5886508b219d442d87390e5e14e47c9827f1d1d242e045890d04c64284314890b15fb17042f0498f922a032c015824106b202248a5886508b219d442d87390c821cbc4c78539045a3e22525c5590a220d64525845910ca452c45a4a4b8cea2332524c17106a5256677f8ef1031239ea3a3c7470b2d23c633988f092a7021c04582908f6f021c04487b690b33a14745830b1d2114e62a58359121a216437785610ac625644a9868108a314e42284a43819a03240468089110616341c04937811a021c24648dd8b761762452c0cb019202341bd807090c318ec383485990c222923dbc56903fa06c2348c5550a22117422885490d211eae33a89528cbf12cc26744ef83f206b208ec4ef0cbe04743d58029019204cc065837110b21edc1a188aa90b326b406680cb019202fc29088790e5a1ccc39888830b1608143508859112b22bc0b8897490b3023404580891f2a3eb47d78fb11ef63ecc2c9866712f11ede09f813910b1197e43b84ef823a00a406481330cbe13bc29089ac8cbf1cd44d644ef819200a4099811d09dd08e611c835489df1edc4d6414188a6138c2eb411d8cbe1eac0a0811d115e0d8c44a87cb09de23e446e88ff84c6268a46ec08b01122372277c0c9005204cc046808902e213ba46ec8dd027e3e4a46ec087011602247468f77032a3bba44ac8770239197e08e865f10d221de43b891491030d9447f465f82821eac457835b0a960334065808d01121a8444089a3112a197c7dd48958112225477d81391f55225604480871d2e06547c1813f1f55197e32f866708be18241aa82ed12292206064802902661eac0a0811d115e0d8c046808902e222543e584ef92ea237444084bd09de0d2a46ec08d042214444bf48938196224a44ac0cb0116021c1478893817e0b9a08ec7ab023a22ba434c08701160b64147475186b2212208ec11d02820324065837b0ea121860b8897090bb1b8c17f485b90b6267433d88f090b719bc33a88f48ea31d443e5c72d25851d4642c813f010e022442e47498c6a18b4468411d8282) (q (ReplayFast.packedGroup 6 0xa961c9806700c20b340cf81dd00ce0564660419f819e03042b5878a82c305840338ff082c3019c0318ccd02c2067c0dd8f6a833f33ec00580e500761054033806500c641dc7b590c301f2087412882990eb602648ed85910e9e1434890888719a905860b08ccd19f6002c033806500c6436c83b8f6b01f2067c1be838d19ce4b8a0cfc067033e3ee408682a500ce105406880c1004e005c16f82e70ff21e74892842707b644423cec06500ce41dc03082cd0d6e077489381a5054e3b8403f8ce8854b019c20a80d10182009c00b9121084a0b7c88887f907b5067e031810d082a0184040819f02bd05866668cfb00160394086841500ce01940318061110a05740af8d0320ee3dac7dc819f06fa0e340b090f8833f018c0338f6b00ca41dc06880cf00ae33943ad8cd523b60a943ce819e99cb019c032907701ca3392681ccfb00161054011888500ce019483b8ce9054a20d487c4ce980c6019c7b5806520ee039466a8ce58ed640d266ac1bb01f2039402b875b0ec2476c36884690e9e07bc26b85910aea3352666c00b019e019c0118185030e05ec7dc476f853e1dba3cec79d21f108a691880f9033e08a421a4ccba5ea08724aec24d20351b4e0ca86d2927b0104369c0e1012d184e33a84508a1b136c284850d132e25ea2c4c6b50e5d0ea60308e0c8537019c0308e67083239d2005c00b00c20a6c72742e980ce019437e8610853b018c0308df08537002c49e815319c9064e2b780d3019e019c0318061004e008c36e86d30e3e0a8491c91cf09fe13842c4895c8133064c036400b801633341d486128017106c005893d00ce33a4790400b882a009c00b83db001624f40a98ccb05d2018c04c84e11dd90266030829b05d2332c24d800b127a01940318ce508423cac7768f0d03920264740848509023c940ee8f13010a015c00141dd83ba01d4679409980c20a6c238803901be02647898d0303ba019478680d10182015c67982df0d6e09cc79682a70539340e0328f0d00c63bb423880cf00ae008c2b5856302b205f478280131ded026606f803900ca3c3402b825101323c2a665c06719963c8a680c38d0d6e33ca665c00b0753054c49e423384c6450a093c7550e15004e07283a88017018449e82e900ca018c02b8ccb09363c647278f5d20be0724270814d20523f8c01e824d01ca01b43ad921523b6049c3a7800b002608cc1fc4cfd8dda1c2266ec7550999336e0f4859a875303f41d4493d85d215bc412806719b6337467e8d012242105449e4d018ade33f44128415127a15bc412806500c60eac8408f6f09c240f412688be99fb052c18e4cfb80ce01847334cf981a2033c39d83788007039c12882990da20fd43ad800300d933de2708251117d248649088be99bb019c6728f23083e3c9a66dc0671942436c20f90e8883b019c030841d19af107c66b43ab80c239c2174c41505d2336c67d8cdd0836107c1d583eb22290eae67d8cdd07560ba466d8cfd083e33dc8744cdd87560ba466d8cfb19fa10540338cdd084a444467c90da99ff0a7c92b48b7919e0b1445b4cfd8e761cdc67e8cff00ce33cc8614cff8e6e1cec20f8cf3218d33f60328cfd083e420489b873b01a2033c03185a51fea3dbc3a5830306160de48834cfd998e094446c4cfb99b60ba41d5806700c2399c0308e711942018420a8065082e38ac7308e1919f21cec39b8cf31c8a092c46c4cf987d633de0a585b487d7009c00b856707b5026614c820905020a7404c83eb0ed24a1c11b42cb80c233b41654cf381a203041734ced81a601940308027247200de01b82ce99b733b40308cdb0755197e2a7865e99db002417483ab19da33c62ce8cef8b421cba676c15321d533ae126902899d3054c66842e985d225f22d1c5a32079339e18590f8998f019c03290769983448421491248757184c67282e907563c2c0328f0d0b47093446143ab882a339420d841f00ca009c00b8f291e1a3c8479385a31e0a03941ee8f0b0b9633021d4c189198d0c462f882a7249e49341fc801307560ea493a831106121c1421b886299cb01846f34cdf8eaa1c12174c0610b220ba46f3859119bd106620c8e6099c716ec33885d899bf0ba466f4ce18dc21b5427d4c9d993a38ba498c8a903d224c266fc06119be143c7384cdf80c2336e0a98e4e99b3197432d85c10bc90ba666682e902a6336430b8cdb083e33842ccc70b10da21bc2d48665047716642ca87250ab2019466f80e500ca018c7b79081207a06ec01e820900da08ec3ad837d2432338c1c382a51b51338e032908100c63dbc14c874b194f08dc1818ca699c3336c20f899700ca234c66fd03d049a420266dc50f19b933661748ccd19b2336c0a9842919bb019c8904cdb80ce449266cc41f199a0ba40a98cd7884244e2309c0671e45183e30986d50c1d0ba60338f23083e019478689971e1609341744ccd9e3233340a690e900ce107c86d4cd5932e14aa669c06719a3436c667c41b21ad333620a8065004e005c665841b20be3f8c86b80e507ba172c8148cc1807a3302174c2e911a5332e03390da9993135c2954cc780fe00e404b87690eca49f491886d100da08ac0904cc58eaa4662661c4850e5d3306104824d0ed61d7423382248ff70c2c15287fa997b135c2c64cb9814a124265bc0cf0046458c0be4cb583c60572658c4b109cd) (ReplayFast.packedGroup 6 0xa64074829b0e2606ec07c841500c2015c72d8229016e08c40f78591044908c60308023030a061c41a8dfc845322341638886844b03e466483f4833f018405c80d301a2033c24e849b1cee39cc3e387830bfe17e418c858d09d61b9a05bc7990f2a48c4368809987d2048a006c00301c601d420a829b0e26003466c409581c20252006c06100063984030800300ea038c14d86b71cee00243538159075233b40ee80990c8202dc00683c7118902de0308017010601fc0428e3b1bc239b42418836801b002c0b08057001902660b08003001601d4071800902b20ea403080570be2222c4648e61001b0a9c2f8849d074a011c114884b0d29002603280611c55000e0b08421001600ec00480e300ea056403280990006067c07280b7001a4214112823b00d9089620d806520e603e420a80d3019e1d6c8ed868d044a1d3c442908309ae0f941f484710902161c83f852d08b50036072841b0012015c0068231046e09840ee90be846f00243b5823684c308c402b800d082a00ec00480f90eb6476c3a7888507ca12040ee90c5203a0214208423181ca108420d803b01f2105402b9119193640fc03682090eb61d7444291db09021d3c89983e5010a104a006c1bb01ca03e410e825105321d6c93e91db24321d3c1f683e9001902de0728421007603e4032805704c208c484280b7207d098607280d3019e019475b8eab0ed61d6c8ed82250e9e32f477342318e26039420a803b001203e4118823b00da1d6c8ed8cc90e9d08ee0ee89408463039401d800901f2015c05b8231043a08de0ee901c8463065401d80f90ef902de03f80b6833f105420d8421007603e403280571fda3f447fc819f1d4601fc06f8fc7016f082405b876b07ca201a0cfcfc700ca3f4401d800900ae0824442848103ba3fcc7ed8085074e201c10e40b78412093403f80df0ed61d6c8ed92190822048c1f380b7046d000e005816100ea038c04c841b0076056407c841500ca015c013801700063fb47e88cc707b63a8c7e3847f00fe037c3b5820913923fca001c16101c6002c07c84150006331c0cf82250e9e265c664419f804e005c1ed847101ca00ec03287810c0a49743b086d300da3adc1268eaa8007152c0b084210836038c280807500161054067802322321c4c001856b0ac605f42958fb509ae31240c388a90e1612cc66e412190221332001c0e300ea058420d842122321c4c0329073037603942a5800b007603e420a80d300ae009c001856507fe14ac88984d7010a12541d3874f07ea1e043c48413261608c41fc400381c601d40b0841b08424464389806520e606ec07285010016030402b801701523b6c03f8195113a22a4385886d0b52165424d84e10ff6000c18890f7217e340488d40998836056420a80d3019e009c01180990ac2159c1f585690b3a05f41ff8fed222e3ed488984e10a62312204cc591082a106c210800902b204840cf809903ba446204cc415084200240608065002e07748428ff9013206140ca8ee90f7e029c899828b193640fc04284950ede42ba04cc1bb01ca00ec64d8098833f00ec0608065004e005c7ed90bf20aa03940dd83dd0b964074126876b041202643ae8185032a119c76487850445048609082bf04a22502090c15901f2039c01d806d0eb6476c112800900ca048467790828243089400481c719de16c47fb91090e960c0c67c40e3801601d40b0810d082a0194090841f0836067c20e9081222a0fac5b2823b218e039c10e825105321d6c90c903d01c60824653423b80120772117c195030e3a520cfc16100ea08ec0cf856f09c22094117419f82c208ec20a8121083e106c005803b001203e403a810d019e0304032806300c2265c0af841d210244541c98205033e06140ee8261218d0e4e03290810726431c12888d2833f009c00b819f07b508ee09081610842107c0338063047613dc2b7859900ca168c840423b82c2048420f8065210210841d584e109ca1c14436886f0b52199481e824d0476230a1d5c00b02420584210841f021a018c030895f0e16057c43681e30b520e5e2aa859a824305841d584dd072e04844af8515045e01d21cbc1610756105c0308e61083a002c26e8075082a0fac1cb84350e6616d403280611c56034c0688027002e0f7470c864d0c8645ac3518e45194a39da21ac3eb00c202e4086806700c6259c0af84f70b4a1cba1cbc513075508be1a189668243019c03184f70ade265c287851312f501d603a8ca0812f010403f80f903761b4c07087690eca48c421a86d1045e048203ac161084243b404b80e72166025c06f8061065210540338cd11da6331c03a806719a2025c06f8ed301ca3f8c0308329072d331e0138017090a0f6a1cbc0d10182005c17381f9072e330c054409780ca025c82f876b2051025e3ae8cd3198e002c20a925d0076009c00b83db019e008c23884811da6025c0c2818f02f63e92663c00b02c2018c7ae80f900ca417c3ad803b21ca02141d384112051143687990e70cce427a152c06302c508960e484e10245058603390db02c233ec03382a521861054286800b19f600ec0338027002e331c128821d0eba119c81a820907ba172c1124885804e005c1ed450d82c233ec03381590a191e76162835d07151e2e888842722490a961528159082a019c013801707b6143689084252221)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c2aa8a0e9117153c2ad8bfa8e7f1cfc3f24889896621ca443c3c90f5d221610f915a90bf153c2ad855517ed212e2a78555188520de2888b52906b19d456b48258ace16aa35fc2df0d7d201e2aa89de8ff716e437592a48eff179c2f083d70efd1fb698186c28fd74c54361420f8a42083a3e3c701025e13e23d8c6fd080613d2183c633060d1e6e379861b259916be10185ae8f331cc432686ba8f2b141c2888c228f0b19c43c2454781b2031c2a347898f1219fc33e8aec8f132c243408c088f0b19d43398ae88a8f0b7c252447b812611742a3847a8f0717942f0864f07b51e062ad85550aba28023bec1e90f191dce15f828c8edf19cc3b5c67117051da6339867114051d9e2e086410bc1129625286c08ecb1bf430543f3876e12841f9476188820134224475f96a2452c628475d896616622ecd1830bb11d6e15e86c08e9f16ec3388c1c8e971bdc30a47458c7e189c54e47138c5a18bc5f546d386ca1062368c00312951a76001894887cb1bb41f245bf8a2216fc385469b8c7a1ab2164c3d305911a5697d8708896b19c425a468d87820b222ffc6ef0e0d16fe2b58865102216fa2fec6fd09e916662de86eb03e616622fcc549107117ce8af842e8437086c2f045cb87a623922e4c50708a116962d4859a8b471294350459990ca1c1a285c45910ca1c2a275c8550d59130637b860a844b1304373422384460892274cc51190a2fcc61f83ed0ae244a2272c77309a9120e28884d485170a2c0b2447f87da17ca233c3c7233110d62878503179510760f484198b5a452a209c3d70bc9104632783d30889103e0e680da82c30b640b043f987ae12421fac8650e090fae33b8a2287d3143c288850317990f9e33885bb0f350f96285845083bb008c0ee404380fe010a1d5c55f12f1011612a804484631bb4118419b86b6066a1c7c42108310c1e3388b4e859f1cdc36142cb80be1d9a164c56b19710a8639c8cae852b1be448f41f18cde25d20c9c5550fd5009638f81810062481c06b922f03ae01c2011c02501a209c401180cf239e4844031806105420a5407e8067059a009c38f80d3245e0b3c24a82cb00ca0b2414c8193060e163c26b81c100e20e3c93381f106f5015e2fe805687531ccc48543a58d0223c21cfc11714950e4e0248c3a86eb07f45a543198a3e13da007c61f043e19fc3f64007855a091a000c0070002003c1ba43118cee175a14ec6e30c210a6e35983f10e150a2e3a2816684c312ac0ef858a84770d5c1ad89ea846f08dc11d86790cee302211dc23718e219f460942378cde19cc3388c0a8463141c25884e8845f08bc42f8f8081eb03d418e41ef8c5e07ba114c6ff0b82182a111c2230ebd089673a822399ae330210ec1ef17c218ec53441ef8c7a18e455141ed87920f1c53341c783b2040a0cdc5530335067e2e4803482c31ce436041218c021ec207dccab04a2257205dc731016f0d0c38b40998ad21e5a03ac69b01b21a7202bc6d50db61b848e582ad0485011e02880a68077020407e81c11009002e33e85d68007018c0b0800300160a7420f8f6e8017000c03a800b00c6056479d400b816e018c0308003054201d40b0800b00ca02ec01d8421024211c402b80471e923dcc74481dd0da6332c7aa404780c60184150872d0ac632dc238806500c602647a48e891e6611fc03f86d301f63db40238f4280af048420a8057198e026202bc47101ca108403180610542034c067806500ae02647a48f73090207747b68f55010a12541d38299043a1d6c34686d108b606fc296858b1ee1048620a8027002e0f6c04c40e38ad606d205dc0610006018c6f840b780060a7420a8161000602641f5806300c20a8403a800b01a201940138017004a00ec2108f731e92056479d80e507ba172c7a1824d04121dac3ae8467044609cc0ee8f5504ea09ac7a7409980c60a7420d8f68801b153c25984cc801321942a784b30241000e071800b00ea05840018009016e0032023c765074e1042006c159082a01940308057004e005c0068e2b1c1a011c23883da808f010403f80f90376038404c86d2801b003420a815901f201940308e6d1c5638346f08495074e06ec66380471c8a02ec091878926160fe42f781dd1ce902ee030800d09ae13847398cad198e33ba023c415198e06ec0308e6d092a02140328e2b01f2015c0748299008e1d3426b84e106060c2c7398e5b195a33e439740b780121054013801707b6038c004800300ea056400580f902c20194030805708e2120405b819f1c5638340dd819501c224f404cc76924ba48c404c812301760f9404b419f800601846f040b780c201fc6f04047837603a41fa400d81a2033c94a807080130584001800900c20034722829901c601d40ac83a901d206ec00580f900ae02dc73083a5008e067c0e380990826082470c41c780c2020c04088891c7637f439c8339081e0e7a0cfc0d1019e01841be838306ee396a04cc78101324c1205bc161000601840068e4501c601d4005819f00120a640ac83a901d206ec07c80cf00c2008c05b81c724621e640f68185030e05ec6fe40b780c205641d48e5b067e06ec07c8057111202dc11881ec833f0184001800d02c2391414d80e300ea05641d4837d070607bc24d80b91cb639cc678819e83df0184001800d02c239140718075001605641d483830012) (ReplayFast.packedGroup 6 0x1c2c43287d306ba045c1cf82ff035e0bac0b48d2506a9349e04380510c2e0f04047852b022e2de417f81470dca1b644bb83af07a2349c27f4d3986ba0d4c692c36504c62daa137c02704e609bc1788cca9933295c1b28a6489d313a47098c991ffd331685d902f04ea429242fcc3f191612c433a88728903098c645402780a2021c013885f01de0b7c06888e30726009c028885f006f03bc055848105be0ab401b86b922c5089638082248ebb2c6c58a8aff16222b34176875c91c7178437185c30b8a0bfc08a803490bf009c028808711c6217c655c3d11827332c4bbc2f105e600d242fc84d04161b0439b839f1a521d7e5838b1b15c22bbc1ab855505eb2fec22841e185ea078235ac6b5034a1cba2cdc4bd1a4113a669c8d2483c30bdc01a41a98576090a0d2d19f00e104ae4bb8c8a804f1efc013409d8aae166a013c85f051a0b4c02880a518260e4c1ed80330b86090c2f086170d7200dc04c872f034a06a40d585650a96014405283db07660ebc013809d07820e4c0438cab0ade12b406d81e102be081c096812b07d233143af84e907d22fec8838357069a0d942b98fbd0cc62daa655c3c11a5232aa69dc6731701217e02880a507820f6c01985c3076609c42f082b50c2e01c404c80a504be023c42f8d211a4f15bc694839f1a4e2f045c68bab17761c2c2ab867310ca1ca423e4d279a52349c6328c5f180e31a4339855b0dd60d5c2b94d278aaa46746818c8b183625de339835712ed217e6948009073e1d7e42f8d291a4e2194681875f19162fcc60d8c690a6719cc2994d3984ae092c7124d3786ca0d5c20c4c1398260a3435b8d358bc2170c1ed4c13856e304c1384d338c9e1782698ce531a5742dc12890649a5334a46954d2f825e1f1c27b84bf069d13a62748c689a5b0f145f947a596f60f145c641e18a5604b40f087a506e532ae696870b17e6314460d8cab18d134b6432886d102216a4006859518852de608b83008f4b1e942954b7596ea2de42878ba896eb144c2888b749a572fcc2878c689a53144c2888bd89a4f1f4c408800d22862d42004cbc1176e2dec5d08009238934968278c991c81000602f80008f5702943d54d2386ae0d52662cb2517822dec5cc86ef198a1c1a68fcd1f209e0954720448f8ad6123a690c56506d9317654c822d18b9347e129825d1c49214628388509a3b02941484d1b8762179268cc737091315a42444d17802e009c030806707be110a223c017004e018403383df088d34560fd832e88c345e41d6846122fd344e2898507179534461e38cd49a1f12cc2a78cb69a1b20040af4d0b8dde2db2471c00311c519b612f844d0cd9342606280c306f1341e1d7834694db18cc31a862d14d934160fd831c9a072fec3824d01896612c45c7479f8a4a1e7a23fc68508fd12260fd85b4834312cc2a7856902d214dc217856f089a0c740d08488996f32dc22b44d1821a1342291c6f70a4521f61e3862f10f9148e3998523239133ee063858e904320848a94cf98782111a678cbb106ba2c32677c675161933b604781b499d31ce48d083a08b8f1bf4373819f8b8e067a442c6ef1109339e31a8a9a910b16ec338888491bb19c446e4a858c6a2a12442c6351109339631a8a4699bb100c2204ca5903a307a071c21f01c61c2a46ec70501c7456446e40a18142038a28ecca518cd102e37c851d08152c2e1638b0a99af147438d4b0b8c621aba533ca670cde19d43388b0a99ab460c5a644eb931e13aa569c5bd0de61a142fac22d0be9247e41086688f13143c48f47858f0a1e2252ecad3043e2972669c0b3023d334615d8c8e999b031c2c64ccb822e0bfa664c33f2575331e2518cba998312fc3734cbd9022133c65cc10d05fd0a6e31d82c3053532de40e8536995f2dec1ae8ae2995b046c17f4cab878a143c8d9800c868b14a41a29174994f0cf438d4c1d983a2e82429c3d50bc512de25b8852994b1a1462f4ca1878a466261dc5c118752f760b48bdc8ecb1d9464dc2bb048131c620184489877100c3b24c2b8dda1722299c4b308aa143c1e284cd08f214cc40a4c23a33a1c2260fc4b322a130762599152982b0074609c03307b5302e60586730cea2b9a605cc010d022c0a1fcc56b01420fe2604cb5b0a1e2cc2093c12709a12f5e16083869793144c59543e987d22f22241c55509052f265eb85070a262f225ebcbd70a0a30aa5fdc6ef0dd62da205ac08901692fde37786ed16412fa606c80c705c509ae155826a95df2bbc339867515e12bbe58a8681182919ee33d86750cde2c62576caed0ce619d43378aee959319d43378ac897bb078c0d74bcd8a5245ca589c4590fc60e2a33dcc890cf62c52576caed18261a045894b6587620f8a576c6790cf62bb25a7cb4f0c5a18e45ee4b4f98e218cc5f44a6794ce19ec33b8b0896971bbc5b54a6798e219fc5894a13a22e448c20d8e72941f15642a68a129393288c33f89d0932f013c07780a692f725ec5c08551173525ee2a6855716fd25e68cd870892eb18d44df495fa2b21c124aec5c10c82177a4a5c6710cea273241ac671106925264a48b810abe27ba4a4c5570ab227a24a0c2c122c920b6338882d169924f633f8458923f0f1c43ecb4d107321f441c490b8962307a446c55d1119025e02e809691e3090430a48c38a8e32ea44ec5c50bc9173e2e7915c911b)) (q (ReplayFast.packedGroup 6 0x327470e405f80be0944126902080bf402c12b905880b7016402d805f1bd9361681a849d208102ae2b0856902f9012602480aa9b070ffc1d880709b030c1c289895e98ef465c25891a290c31bbc4304c6b895635da0cac19518d631da0cac19518ed35fe379822d108935f68a183650eb135ee2ae845899033a0c77c81891e0d31de74e81871d1d31ae0c78f7895532aa463b8aa3156a186455543f187e21aca554cc6b15522a843108a9c9553186c3168aa898d718a431a863b18d531de6408c770c4a31b2640c61f0c6232026bcc63718ed1eee3dd80da80db00f40364d77857a1a826bac0fd024535ce31a89ba9ae339a42988e649adf1c0c32e406d84ae01b26b6c6ef0dda2ca21a9c2ed06a535ae0ec817a8103020c0408e8c9ad3416c18590cc9acf1ccc2da49df93be26d41168a1a8567170432185e08427084c15982409acb12841db811e9ac70ac41fb84fc80af015c2f24317893e165202ec05b00ba0c5a123c2bb048d358615f86b2825f04bc0b247b58ae21ed26afc75519f9146639985189abb15644064cd78df2335a6adc977006a044c17e4d59866e1f626abc71f0aca0f826aac6e50db213e26a9c35b08b134ae199803e8faf1c7c8d845378abe0d7c28544978fae14da034c0691a3e34aa22dc497093e44d218fc5f10bda4382094c66f0ce629d204dc3a7092a017c04281c1063e4c14094925d08b605c404d4d51a3960912275c67709d51ff640887fc8fef1fdc30281229a9f1c044b44d4d8aae16526a3c17125e1350e17683129a6b106c88c49798aaa14444bc43f187e21c1a691c55d0ae5330617584369943157443dc4b110f61c12422c2ed06ca0c4a138c84504e1146637c8518827b15bc09e448f814a123a1bac73b06e92d363388b4c8a8f15842a34c138df6453a009c05b00251d3602d874c838706e40e1477181021dc2604c4030a3e112238ac2d705a2036a28cc5190e2930162ad8ca087b7014c1ed4bc982660bcc17e45ad8b5a1c1a5c3c2b103a51fae3f586ba91130a4c14882d104e11f1e06a80d70d411776098832c844b0784112451586ca0e1a075c12f0f8e1b943d140ab81d602aa10dcd350bcd00de25984d2804f14546044009804e002414982db006e22241eb807b05260b4c148821b0d7202e48b14037804e002444485dd006d0f8e1f18070965717142f0421b843609c20e6c1cd2399241e5958bc08bbb0a4404585dd1a4e4b9a461c5c51a4d222614882930bca0b4c2e2827090bf1c04660482384161b023afc29105260b4c13846b596fa0f145b940098012140468c8d2900110a1e13182868b37141c2898b728a8f15ec3e841ada0563b5c13d90a080131d9c00487371a5a009c0d6917122f20f442a3923922c506b60048737035a34b404c871f1186026436d85e10e6e1ad42cd86c08d3b0fb461f462784ea0e1a2cdc6b91046241a23cc6810cea2e1a004c75f0d3a1d9c6968c69135a06b4013800909220f441eb8c128013155458d8bc106ba002460d8bc90d0211e4226885f08b2166c2b78786806f00dc31347758aaa156c60244798aaa1dd423c4871a11e21c4808475f8ebe22242f0475f9a4606b4013848d1a5a185c3858641035a009c66582ef0ebe350c0f181170369350e43685a91a8e350a69cc5550ab6301a691cd2d0da2190430b870b10da16a443287d3035a009c66582eb0dc60bc417982ef0bca34f41eb80530ebe348c0d981b502d2078c69c8d429a470ec41ed8053195a06cc0da82eb02d2078c6918d429a7b023469e4d4b9a964254765827b203d352e6a5827505023b126a5cead04ee404a6a3c86f0cca21b42d491d9072e2a6a6a1c39717551efe05f80cb05bd189e2f085e70dc632b41ed42ab8c7e189c556426d855609b23aec0d91a8506b62b48d29035a15a42b585650a961efa0d6c72d035a184c396856b035a1b0c30b854b0aca1d720d6c1ad1a5a15ac2b2854b0e5a469c3f686170c821d761cf875c8c271904361400980122f2430941ad835a34b43b38d470ad234a26a3c72d0ad215ac36186170aca152c6a34d4981aa480a0d6c0271a5a352416f80c30359352601380d5035b045c0d64d4780122bbc3df8d4586ae142a0d6c565035a202417f48238e4e208a3bdc20b0ef5184e58d8c1b0c2631426a1c0c705bd34fe0eb91cc9a7b0ec401a4d2d867e2de268dc3e30b86346a3dfc7bf18d1349e00e80330f051afe16c829283571b7c6644027804e1afc0d587a6979334b460d413d892e04f23dfcc8b17e6306c2998c508ebb2bbc5fd875d06b2114235fc7390e5e1b6c2f287bf23ea01c21ffd23900e10ef61de83fe8a2b2f2428a86be97af0d745eb4d25878a11f267dce51216a09448304cc5818633ea655c11702c52cc6253834e8903120458d4b2b86ca2dba3d2c465090d00263d280089217391485f841b2185009e01388898dc6332a013c0270bc92136259890a894b129465d46bf96561444598461386ba1a0444440378b861782013c767004e09cc0438051006e238c06080d101a61a9435f412b97ce18a45384037804e09cc0288393006e1efc09585690e6e1ad4360426f875e25da095cd29004e04ac5e08bb717562eec2aa86eb06b2184a095c08700a21b44013826f1a4e185c6558d2904e60f04047884d01da1c9c1058cc50d821cb46928c69183615540954d259a52) (ReplayFast.packedGroup 6 0xbb41b28848866702fc065895305ca021c0458335073e0ccc4aa88a7068a23d40498ebc86670cd400c808b0c7622e44668333058a098c84743a79a5624321a6c35b06b2223a19cc019069a0ce21d2c6ed10a10e36043808910150e06283851112c10d362b1869114850ce619c896f004224fc31f88c08673006431a88c0866f12c428384ce8667254c45942cb91ea0d141658954859b452c8d591428597021c0458089012605c4746422f845e320214ac55d0ab6155444b8691113d099e4a3863f11a109964aa863b11790926124894f0a9a2532124c5510aae25b20b5c539074a2bc208fc11f118e18ec4c2411f8e920062015c4550ce6247c29a4021811a021c1e9848a803326b401080cd005a00a400c802b0c2e05ac648811f04530d0c66b416b8042033401686170dee08a4192852102d508a629486f70c2e05ae1a1871a817b1b64371860a8073185c210878a804302f401c802100d30bbc19b82fa80430d0c01080c9019a02fc06587bb02d6023401480890c2e08a403487170df20a54099858f0d4a236c12a90631e8a41747c4905b20ce17ac16540698c2e032c05f873105ce01a446d42298dee1f641c0416b8c2e0cec486403b84aa097412d8ffc807302f446b8255133e05ac6958059019a032c0648021017e0234043808b01121eec08e833f20ba3acc7c4905b208a3d1406f8039092a0e9c1338265007505ae46b899f017a095402c80cd0196032401080bf011a021c03e808b011224cc0b587bb122204741b88365208e3e2c75a906b1e8e41a4133826501be00e40e080fd092a239a0b5c39f11ae267c05e825b04ba0954065802b02d609046958953019602fc04582df11ee098c807416d8ab20d6c0f48b1282d722ac801816d02d6022c7fd416d811a40120b5c663017a08a4043808902d63ac4745834d1d6a0e34499855d1b1905ae1d3849504ce099402c807d01be00e40b580891f1d05ae0b5816d100908a602c808d010e01f4045808920ba3acc7c4905b208a037c01c816b02da12541d3826504ce201205ec0cd0196022c0158339017a090c114840b133e26544a988f704c61a941664229817a08a419c87f70c2e148c19d80cd01961a7c01580cb04860924465899112520b1c72242498666092471844c184c625c2199c5ed0bd641da166c2cd0bda17ac82442cda15217bc82642498bde39aa114c0bd0672185c11489ad0df63562114c0cb017e185c173833b0fed02f619c80bd019602fc30b8229049213043b380bc84930924166895301161f6c4cf88d711ee098c71982c112660ccc71a42cd819a032c3504249819a032c30b88690d42148c37f86c30e7224cc166824890d31d9c06580bf0983254c17143398672254c26047f7926e2692260c0cb017e243416f43398672032c064837a86730ce448a84c10e3b254c47c44c186ca268c045826321220b0446d433992720a3e043808b051e08e205ec0bd067213044d6429d8db20a72260c0bf0032185c260873100f614a429dc3430e39130606680cb0192008405f87bb0a76185c1c084c0852b023404486d7052a15841bf453b8dee130219cc0bd0c2e0ce4291c6fb017e006403d8529194d13066d2899a867302f44c4808b11ae187c3188995134a1bfc4cf8249059a24cc434833911ee087c1319010859b032c064837d06ed0926525833505de04dc19540bd849202f41668983132a102c4c886311195102e37d86171ab10b3612486171316187c30c88d70df635644d44249817a0b3420580cb00560924064808b011238846f9837b069a389a205c5ef13350e0606680cb194502f605e80cb01920dec6958376817b0b344d68381023a02f42608df0817b0e0408e8e5b019a00b41ff808b1c76185c37b808d010e00b400c8089069a376c6fd80bd0a460f746fb848b071e102a05ec089011a1fdc06680c9017a163429d852109f51fde06680c90b1614642c744c19cb6022c04484c11bfe0d3471e44c1811a022c04484c11bf60d3471c44c18bd202241658dfc881711cc49d42cb838203f427087f705950e0637b80cd0196185c19b87170e621a8445284c0868b23d4131899c859b0d144d680891bf2022c71b808d1cca0b3406680cb0192185c37b834307010d1630b899b1b4635c46d289090c3e187406580c9005200ac12188bb1c52102c19e8133116a37b41858e57068a0de2484cd71019600ac46382431c5208b419b89089b4b369430f861911a136964c28625118d368e4c4861f11ad368625e834a9ae302246fc808b1c6e023473282cd019a032c06486171b420e0638b872d0e661cc435080bd070239ac6b8866712e1368606680cb00561bec35282491cd617b47144d9f8db20bea6b5c6730abe11621f7c03109860fbc6b5836c92bf257c5a64d818c6636026cec0ef0151283e5078a1d0aa631026cdc66f08a136661b0855908b136561e48b4c9b2721a411c48438eae210a66ac67119a916b637785ac970f2e1c35d4d918726057a2fac6f30be91af612380070d791f6e19b87da8ee70d5c1b29143070e097c3b94d8f86ca36361ab91649b17085417d4d898572323a0e3c3ef038e0db2143c359050d1ebe3d783f486431b9c30a91cb0641361e70c841f20690c8615c83210481350e17882fa844b089401a4b8789562e1a1dec4bd077932761168d4288ff188c23f405f80be))) (q (q (ReplayFast.packedGroup 6 0x22d43e68d7e833712cc0b88d0f1026164c0cd44eb8c5e13aa46bc365238e22d2468c5110cbd233637586290e0d232e3228afc918f25d451348c1922622b44b98365092d22f61b285ac86ef0ddc157875a917719e433b8c0c91732cc467044978aba05c4259849706a5093e06581e1049d22ce45989f8849f1c0490f824e8efb15643be48b586ca0d4a459c36513c922be2ae855513dd22ae2bd8824914f32243388c78913f2ebc3388bb891371b6427d487d8db21b7c372827083830d4c1a881c123f633fa083c10707191e8e3d1837e821304240c048498dde2d2237ac6f516dd1c7633e884887df11941f742878cea0a1a0d3c2d9051902060d3871c80ff01fc04041d583aa479a3c4c67110f90a6e2aa878883771a0414d40138376004a3d2c5630f4905ce2b381728a67153c29948978e6246d23a2c6330e89223e07683b4838307046ba434d911e0d3420f84171cc1223e8909111084a399a1a3c6d50dc61b6c1a348878ace22061e98486904b1cdc41243418e6a0d0213ec27d05151ebe2ab83c90a221eba43bc45724de0d4a438cb2b048521a630d867f0ae51cfe37685110aaa308a007c00f0e7e476242dc6790d59215e17581f290a71cec2b485b490a3154c0b88cb69093156c44348438e4635841d048318b7217d22d8c7370ace16c2414c3c112b9209e315822d20f5208625587ea9017192c5e644958e7212523dccc85191a1a1464542898ce219fc56d409386c2024c2af87b9051120161e987a888172e1c361432d8c4a2b4a195c64d0bc10ae6195832d0572102a401c2af05c6030c3fa4341868219a617d86d90e31165e22a88210cd115e62bc87e108ba20a40cb85968fef0d8c1a947db85da07ca19ec33d0fb3148443c46038ce23442123c603048d1ef61e985e68f770d641ab89c289df0d841af8ad48947128c277426f80ce09ba3d1c17b030207641b641ed83da1e8c53940b381660c923d1c1ed078a29a23c9c4910ac648bc245479186ca2dea3c5c57f06391d3664e88430be91d2634585e483370d6c3c9819a8e3b03b4027c04f01510d1e05983468dff0bac17f46fb94e218d45f146e78f7a0bfa355c97707fe1b9a30cc6ab0c32188c53446ab94d618bc54e46a38a2215ca34fc69f0d4638141268fc88d47095c1258e028d3f3f0c70082511f811a461ad84508cd71cdc8aa405f80be4234821824d1cf1017e02f8e3104b64032331c73905b21b0a305c97705fd181642e85e28a8b170432288528a731bbc5a88535866a00fa291c403192513be1d8922e8983080419742778aba27ea13ac2771d9a3abc13a8ec6897715c461e449585b20e6a08ac2f3022a0bfa23dc3610d0211ea234c4b10792156c266444f86ba24f2218cce718ad0a0615e883084ef09dc84b827b204109de14082772029084e1098290884334ac003440ba396090a0bfc07b100605fa1b3c3af06cd0e9e1ab8d7c80db039c036438d83b604ca016c2bd024212a401680da869f10e43038803069d0e0e03080f301b50e0606280c70d450d9e2188120869b445420d8e70868b061c7d343398a222e8a199c511160106560ca895885cb2edc1b28b6885972d8c1b28bb0852b0d945664267975614445e04265963614445834255948e18a4588424f83c21e8a124c56b090d085e01982171a4e0f7a0bfc01f069d03e607c874c81bf0074054406f81be01ba091c1c10c0a1e44234812302fe05da0cec84f052105ae0b5902b20ca0934729416b82d609541278e1282d73ffc12d8e2481d707dc18e40919a3e34c202fc24f04aa387a01dc05f01d600ec048805f01d600ec708411d96920d945cc40eb80be096412d824f1c4502461298e0e811b0d5c5bd407d8df6215a026c04d00f5008600e803307b9006605f80cb074e1c7413982df0c2e006408e8091033a01f429680c906b2008449689290cea25741e083770a9e05ac16784b310e60cd40754021817e032c1d3871d04e60b7c00c811d0122067403e88db0c7e0b044d1808d0116098c84984550ece25140108950833b006431488da81d7140406680c90b1603ac1c0416b91f60bb443b8750823f15a40fd879e823b006408f807d12a605ac238811d0596229c08b839f09de0d1208ec07d12a6216c0b58551033a115c25d811d019602fc17180190c76092413188b2849301f422a808d011619ac3559092833b006431d8953069a045c2778357117105ae0ce89550492172c0b5424984ce00620cec19d0c2e006431c86210bce2bf41e98944833b099400c416b8032249c46886291321047600c899d0c76233203ec95300f9024600c88db0c6a262a03ec0bf01960e9c00c833902d602441a682df00f9024608b839f12560e34482824911d6258c413892480fb0e9c49c88f9115e01f414a83a7067205ac06580c9011a022422e8545012215841bb837f0dca256c04988ff010e022c75f8ebb070632e40ce4091852a115c9378087011613048a18091120901f61d38339019202fc043808b040a01f43968a43129a23ac44d84c112da249404981e91d35024619a887080fb01f430b86c280fb0ce400c80cb019202fc4a983a705ca0ccc1b8811d068a18ec46688b91166098c046808700fa022c04482c501222204848409184c6424c7c88f4b1d76424422781c101fa02441b383650e990d164aa892f121e267447a855b06ae) (ReplayFast.packedGroup 6 0x344067811f12fa144408b82ff06e21b8c69980030c92011446288cd1301011637789350a221c24437866510ca1f4c2aa8045058201bc3b988ee80df1bbc46640458dde24d4384886f0cca21943e988c906ae21a401dc7731161000e37789350e1221943e9800300ce0194030803b053a2314464835706ca186c45a84191cbe1d8c78f4023814a0a4a007c5cf122600044d5827d00ce018c03086ef001e078c0ac81fb12fa155428889790e1215bc43283191022110c1e0919712d1003e3778935022e018c030815f0a021c2443786650eaa1452000c913001e005c011806f115a018403380d30a0224d4377835f00020e2c3f288670e8e1c1a000c5010dde0344060806700ca018c03082e700021c1c30b803b119e22fc3108ce105d22322000c0d101820b9c49a81e503ce0d7c001806510d621bc3a98665070e0da482a806700c601841858de91ea63cf4000824d041200f424e88cf008a1ac2069c93506be1bbc06880c100ca018c8a5869510de07a4332897d070e1494173905706163d5a037c023002e003c489806f0a0e25f42aa86ef19e6308c03380630ade10e47aa406f802e244c2838023001e149467980d1019e019403190571eae0c2c1bc90ba8047003c46c8935058e269a00bc5cf1355003e2e789ab1226003c01180170a2225f433580d2802f01bc377806700c2005c30b864f0c92260422183c112be2632037c06f1159005e03380610891003e48988ad001e005c037c9350aba1404292914b12fa21b40f485a4802f008c06780c100ce018c030889108860f0400b820502bd005e011810d118219ac4be400f915a173c00b891304fa000c49a80230182019c032806112ae10444c388d3045a063c224844307ca19ac4be81e9001e380c34f806f03ba131474c43e58046033c06082058cd608120c7c27d126a0194292815912fa07a47e84017926a0d5c23880d322de25f4489827d00c6018400b83e502be04341a18475088e264c288818e888f19243b3844688eb019c03088a9114623043248cf887cb140429489ab115a063e8a588651ad62682069c5251121005e2ad891304fa0d0c48085010a4a147c0a9815912fa034c46c89352296219440886f3002e030423880a90ab601941168629031e07a445088990c9e465c75c847707c9063e49d914a81a725f400b80c108e202a406980cf00ce01940318967126222a4469822d1e6a3f3474c8efd09c220340c78fd308ea3dd42c3853f1f9d24062388890918314444cc8482914324d40f4893111421ebe33e87ae9123019c03084490c9e345a374c5071abe18ae2ae892c8b9f0d0c13e43278b9e21ca152c357116909f613e89ab0c5625f449a86d100ca018c0308525054a0594086811703c60c9c460850719fa1ba47af906110ca0c2c4088937112123063688525054a045c03180670eaa230418c8968918324d44b4856f0af623023aac35712691d1e30b8448864f018403186d10c5625f4292816503c60a94086893500ca0c9c64a83631a9e1ba62838cfd10ca21bc4088665237e0cda315c9350da2018c03085550a2218ac0f181e9128e05744a2810d0ea918ae31585110b221b443a3839f192a1ba44bc806722de3f7c0318f3709c2253a315c511126a1b4449f894d0e8e18ac480870910de19941ab895186ca0e224a7c93500ce0194031806122de226479b8fdf1f96381c1af8cf70d291d1e288855500ce018c28f8319054a15bc0868746929b24fc49a86d103c607a44a2894780c6018428f8164928b018c0308899022e057249fc5110aaa018c0308cfd0962219440884cf021a32d42aa851119fa24ee2d2886c8eab33f43aa8336926f157419b427d92ca09f23bbc937204909f636880d104fa194c06082e7126a033c032806306f2269c48988d9058e1dda13ec6d119ae033c060806300c214a4655827c927335a47b149378be240b2499c7370d8124563378914925f154c6a9492d8a0e465a494c2571c59249e26d8f648c571bb437789008c3b18743158c6d0c6e2f92315c62b0c3e2f8230eca6f1546187455546119cea34d489240bd8dc61b6436f86e50c22334405e42a580c20a9215ac2b510f9249606c837a91eb16e431b88f4923f0cb425b86ae8d0f1a1c35649158d0a1ab2488cb2b048923361b28c9d14222332487c5110a0e2bca42fc04b00f51c4e28d80ea8bab2d3c6398713190d103e044840e893f14ac143c3e921e108762ea828683df07bc536821d17be18fc55041ef83de2fbc6bc8ab483df07bc10e863114dd126624f849922611b762838c34844b1c0427d8ce10dba1b94112484985820b1c58b44dd8dda2122112c85f0449136e26e84e109b643ea26ed0fd09ba44320cdc35b033524260fd8569035d14f629e853f035d2416283851114f523fe19f839891f72ad452282c514c523e6255858e91eb138c29785410bb610b412685f6898b12141da4439a1921384861434f8ca2335a085c4c5021505fe21c834f0c0e00cc0bf80c5048523ae0eb8284917322e48bb48e78aba156c503401581aa030c0ed81cf002a3522084c2850212033c2b183ef12ed1e961e687a48107020c14b924e91b729342888a548ffb193c2f38b2b1285136626c84db1ec5165e36c86e30c19011e2468047090d12e625c81710b2d10ae28291990ffa10aa3e6c0b30c2918be33b8d528b27)) (q (ReplayFast.packedGroup 6 0x16d431c863f156d22663e3837a912331845d38b59101a2c12434c36106be28ea433c55d0aaa28823d1c5610f45201e2ae88068b6b1d9c2da485386b60d644d74839976231d4586880d84c60b323fec73907360e740fa838a8fef05340a9839c8eff213c3bf47918f2218ec3148bb482531fdc314862102522aba3fbc7f718fa19cc60844458a0e3092124c4451aca334c124848b018e029a3fbc66f0cf2303a3f7c5550ab62ffa3e6c7bb0c42141c53e47bb8a0e2a023d7c7af0f7618842888a928f77144454b47af8c7618a42888c5a8f3718a46414791956e1884530477f84860ab414647638ec618ec314855518b51d8e3ab86210aaa2a4a3abc555152d1d564df86291459145e28b8c708437179c2f0821b0dc6014c17f47498eba1faa3a3cc5f0c522a6a3a2c5110a0e2e4238ac51118151bee08082fe8823179c1e884108da3185c33142ab8b8622e2095c2ab025502b6056804908951ac61ac8ad88d570d6c3dd461b86b22c422e7c5cf154a18a463745cf8c3618d455642058e8a08143a285cf14d11a5e0618ccc8d2b053c224468b8782465a2d7c0190c2e1cdc29284c10d7603ac2d7463399ca2c32313ca650c6a2ec2305c6ed0bf32a1461945b58df618fc3198aa48b671cdc00c8617104a102c0f945af8d32036a200c6970802183a193c55d09620c9a000c1310001024e340809288d30434525441d8ac216d2085c1790215106e2aa855d14310da61af8d7a86a70f2441641fd97e6070659985af03fa364c0d8869513fe2f8c37787390aba070469487090d22219433e8811178e1f5c5e9827d896609f20e0c9ff17c607042808507179e080c0f983d9178e0f241b4820301a20cfc3c5841b03ae3e820e0c1c106c603420e0c9ff0dde0d4c43281c10e090d4e3e9881106a605c41b48bd3179e1c7c234866b178d10669438cfe83e71cdc0f941fd966607f40d8808d17c627fc5bd8d290a0e15745e78369116a182422f867117d90da60b481710a8e2f4a0fec1b1011a17442d78b3303fa27fc5bd841d17b107f659985d10e6e1bbc0468be313fe2dec2ae84190d220da40f1867d179e2f1c28d81f38ace16d20e0c63514e106c62d781b103822ccc3778be31a522f642aa870910ca07cc57182d914e218d40058023178d07ce1ac893c838306c42d78b330dde2f8c17681fd0e7229c45f686350b761c141748865178e07cc25987d717a506c659985d10b5e1bbc5f18b7b06ae07046948bd922961b4c2aa886503c611443e9893d0cfa0d4c5718bc702d202942b581b083831cdc1ab8bed0ce216cc10e879b08be18d43ab8609038116ce2a7855b17a62f1c38f916284ff1cec13f45af97e607bc30586ab0bf2189c2808d290a0e15842d985af179d189e5f18b3317e227fc37786771a45182e0f785f90aca189c280860b03f2045c19f81b50726059a305c6270d5617e42d9cb3316f634a4283860b179e21942a387d30b65189e2fc86ab0c4e2f8c5f886770e3e2ccc37782e90ae62f1c2aa8bd90e7646c2313c6ab0ba22f8c5f88b3316f61bbc176914b05d221944378bc70fa619941a8838704be0afc162896b15c516be39d857b0b5d07f628081fc8bf32fcc0f786ab0d1617e4313827717c62ccc5f88bd31a5227fc33b817108ae49bc3fb80d08c4f2ccc377862717c51aae345869586b627fa345cd2d0bf1189e5f88bd30e0a19dc2a792ca83fb07f4429460b8e0e1bbc59945f98cba07bc2e88373221517462e887911639174e2b481fb072a06bc1c981d502bd17461b28b328b9f18a45ed45cd9bba38d413d8e128b8f3b4c872847321ad16ce0b488b48b4b098c1d342258dc21b943e64001800208922c3c0010ff9093e000824e8817000420545798002182a270c0010e91067e000819e89b700042e3449d80021aaa016c00100590a06000828088ff0004345447780021c5223ac0011ab5111e00088e2887f000469e4439800225da0f0c00103c1106e0008ce8882300043bf440f8002250a1fac001197d074e00081d287cb00042d9438b800246821bcc00122f9036e00080da806b000401a43718ce60e921b4c6ed09620bb41b48327864e17342e9843e86d31bb425885730e0a219440887db0ba2465a18cc8730d8e1142188c1170ff1002e2ad83c90f5e1b14363883900150ba638e83f485a7149c0fd8d66853b011c053801f22fd09de2a78276832315c40c8865f0fde203c0c58ca4832306442bc8c1e84130824671427d8fb6174400641c186ae0bb41b286ef108a30ac0e08314843b1bbc9664209843a20ea102c6350c3629aa0e6c001014a008c16982db0ad61fe40d9840f0f56118c3af802f0399079e39b86ba83cb14a41a041dd883641ca0c7c5bd08fd034e258881281a30cfc39d89028003000446c40cf8e5a0e82060c6e511350186176835b14910006000833f00c1025636c881e80cb12c43ed406180c2393c032902900df093482f404180820252033c24b1c89018e2588788808b0f1c2dc84670bf20c4201dc1690549005e88790710bde4402007c35d06ca189c8a1400184fa0cd400086d08007136c7b340019226000400780170006019c031811705fe1b9436c803b0a02141c27d892080771bbc384886f0cca21943e98935008a22dc01d404590de199443287d3126a0b1c160877311e5000e48980170dde003c15f8001126a) (q (ReplayFast.packedGroup 6 0x145638f8883097a136a272c55518c9125e2aa8c5688a309bc26d44458aba153c4ee44418aaa2d4a129c2c50a2904ae6bd8a32825335ec4f5411b89ba4b3206fc11b01be185c19f88948217094c85a40df8236042c06f812b0032185c57e87910bce0d7c1ea81290b5d100639284e48237110408d43f986b20d6c4e643a5943e0d7c5d3421394320d7c5d1410b8426110408542418a46326c61d4213821618ec31085c9155904a65958115081e1382085c0df021615f406f810b0b920902085c1290216037c45386ef042618d444d4129874a1bbc095853502520fe42a286d119950fe608580df0ec61ebc22843a582160e9422285cf074b042c200812901be16bc085861b0ab2116443286ef0f5e1c22193c08f08f9042e08580df025614d430b8703064e0e945548403017a332a1d2c0df0b920e92193c32701be0e963cd8ab68217042c08dc0df092e2ada085c53501be342c095861702520fe408b811b15fa07ec095852501be006430b8695074a18a41e985df110e1fe48b4810a87f3037c094832707f216bc384855d2595046e1ea811b0c0918a653a86291821186e54b862918b504a606f812b0c2e2bf43de8128864f172419384418c7618b4552432781be0c9c2ae861a82030594080838c864f100409585350c2e11041934747817a0bea220c4030a4a110236ec14305f90c9e29a80df1a161b7419384508dbb037c45346d393c228bc4e9823313e91b4600c86170d61100620085c98c2e2bf2200c4010a6a111431d862d15222a7c52785110b91111620080df0afa1bbc31a844508a118d6288821384263152222c12b0a6a185c22284030a3e1102222c0df0afa18d462a8401185230c48a5886510da20442d48193021a11143d3889e8d6302f41fe84388c6b037c31a8671155d16be2d786210c7626da34acc350c522a020b9c73b040605ca313c51118c219cc601461b9ae62892200c0df02561e0430d84010b9618b420d461b880218842aa855d143517e62ae855b140917263778d9a8b5f26ec3148a2a848314d41208a528afb14d45b0863514a50c9e3dd8635064d125e31a8c78888b315466d8a24880315542ae8a1e87f31f3431486dc864f141c61842418c522d9a109c635152d04462018b2b0b821d94291410182ce04040b240df8256084c2e780df022204ac29a80190c2e332c17880bd0ebe0ff404f843880cb16f403240df8256037c088861705b60b3c33182130c35037e09580df0426173a06fc12b0222185c19386630426037c974866b0c35037e09580df042700642c340df8a6a044430b812b064e173c06c84010482037c1094327825600642c38535088a1374088812b0032185c3688695059e0fe41f285af0afa17242b788c7117e17e4313835f05da125c2838327188d1a5608886d10c37231c313835f0da511160958019088a161e2c3824902260bfa222c12b0a6a173c28f86170806110605e82ff0d2a0bea1fcc7370fd50dd61ab86b086db228422842f58aaa2e8a12ac511088906ae37588a8822306ac30b825506da04445778d39035614d43e882f50c3618a41ac8a4686db1cdc0f382cf0fd612ac1ba877a84931b8c17882f3081e1ea2088c36d04aa06ac09580190c2e15ac1e9880507f2220436d810b8dc61b5423f81112576092422584410286042c8ca42498a3e056c12442558c2e04ac0d582550e6e1b0c0f3877b0e6e080c197882103cd095612a81ab0fa109560d5812b0c2e173c3aa87470ab21ef412a48ef91c6273c1ae89f091c70d7c1b08ad8914714445aa42558eaa228c1b0825491472bbc29a82f49143228c450483990722d8a3e8c5110e8d0db60d585ce869312f43e8836d06920fcc27b48d391d6075c081c10305f906ae3b381aa916f156c58f41ab825616cc08f81aa916b15542ad8b38886315545d541ab835615542184751802a0e740ef84fe835716cc0d5811f02551b261ac8ae08c6714445ae45b585f60c0408d8438835706ac3b386c883571d440d587670f0a17242da86ef0c6611420edc1df03b613da319c3590c651d4669685b28d931444218460b86ae0d6455d41ab835604ac2e5860b06ae0d6445b460b835604ac2e585c90b6a189c30584308b6b16d445a875106b21b24469460b8a22182a0d5c5b30e7206ac8b148db8aba156c50448d98aba156c4f445b38ece16cc2ae88c68da71b4c46348cd8aba156c50145b38ece16ca307c35f0c1d22c620e858e8c1f0d744ea460b8dde11448a588651072113c3388b1485130a2441a8bac8b9314d416586350c4e0d9452b45b3918e16cc46686ab0c2e0b3c36945b3919a22c43558d490eba04ac292860f0b66182c2fc87850b9122c646686ab0da714d4313843103d2144436988b08c1f006430b8403181203cc1c18cf50d32183a469c5350e0616d445a867516c6114431a88da919f252c4e448cd82560cfc29a80190c2e0bec18080bd07fa232608c8438918b007c05348bf8a6a22c245cc55d0ab62762291c6fd0a4522de56b8635147522d629a8ac50c6a28e2458ca570c6a2d8a2dac53516be18d4528412b8b6a04aa456cb2d0cea2af2454c6ed0dde2d0a451c6810ce62c3a450cc0f167a2bac4068b8482eb05d4146489b8aaa11421c7cbb30cea2b6201cc039071e399a31ccae90aae2c022dac5b50c722fc431d8a708c7f0d5c1ac8adc8c73) (ReplayFast.packedGroup 6 0x2e621b6c3c109c106ee1b6805d0dde06ec06f88af22821c1443288110aea0bfc371868b0bc915d645791410e0a219440885748b431ba4299c33709df0f0408686e683770db402e86ef01be1c1c43585410e8a14cc0dd8b9714b6232c49041bb915e1bbc383886d0b5221ac2a088651022161c4028811115e161c3a184ef03261c4c19688ef0b96186c0dd809d032e270a2c3c9530aea0bfc37182f310b515d608683368a6722bc37780df080214cc29fc6ab259914ce32787bd110110064a9858686db017437780df0e0e2194457836d08b219c45d8436d84762ec445787450dde1c1c432862910c508c64f389eb046227c20d0c4591ad61daa032c9b313ea0cb44f8405d80ba15a40fd86ef01be1c0c0d08065022e24ac0d7880103b200241b687f90142226c966854f174205e6004817908220bfc66c837187a210e21b6c0df0dde017403281170ad207ec0d7880103b21c0c00481a10fa22e342ad92cc860f1c7c2b4800905fe1cbc04f85790f22336437285a1076234820ecc1170ad207ec0d781b50a4a245c0af8049110e0cbc29f81d92491019637780df00ca166c3828865106607041838bb080cb01740d081170ad207ec0d781690dde037c3838865106601943fc832f051215bc6878bb1169a338c52e83c10a7e121a032c0df0dde1c1c431886500ca156c3d78b82834301742b481fb0dde037c392870710ca20443f0884706da06842cd8117036a06bc400839302be0dc4364438f99b2179a1b8c569022a0bfc04f84e10dca1b7c17883c1087e1cbc26685a11a4234020d0c56903f61e7c2928117036a06bc400815f122e01241e988870b9611345df832f034207c429f8b9e86db0db42838b9886db1bbc06f870710ca218c3928bb10c522e62032c0df10661bbc0328507172636545be406580ca18a45d840658e3a2e4a02ecbab00ca18d406f86ef0e8a1c0c02e85550d46366c1b6837100122e5a1b8c703096224b4004889a86db1bbc351870300121f4202ec0650c6a037c37787450e0a21b42d488630f9221ac3a981850e061c8c1b68009048202942df86cf096201744918b970d0e0dc435642418e46037c382886d0b5221ac3a9818510421a1c35686b312020e5c34480e90586237c470824086db037c37787450e0a21b42d4863500ca1c94391886510221ca41b6810d071e2dcc5be809d0a660f140f18b8f08fa1594676438f8e0a21b42d4886b0ea6219440881850e061cfc2ba8009062e301448e891b14b22e2434d83718d661a241cb80e904810db60c986b50801019631a80df0dde1d14382886500ca2e44258836d1702172c5d285bd0fb50db61b880df0dde1c1443288110e4a0cdc086891705930d6456a40658c6a037c37787450e0a21941b685cb12321a8c1648675071e019456849198c6a0db416486c886db18d406f86ef06da045c351891711010db631a86ef0e8a045c48b8919122e037c392870510ca20448cb84b10782037c17f860505d619142cc836c922f254c08a82ff0dc6216e178840f0bc918d631a80df0dde1d14382886517222e8c41ac4b10b761f6a31ac0df0dde216c31a891717261a8c2588835125b02942df491781be245a31ac0df0e8a1c1443188650e4a18d4678862912330d6456846358e461c1443288470c6a02945c984b10b7d216e37780df10b6245c5c186730d45245e33886a290b7037c3a2872517621bbc382886510c618a438ec71d16f90c5e48b891916ee2dc404e885b1a9a1acc0df83170d12483a490c32d17291e5e38f85610f2d244e1b28bd681c719d4071490388720bea120c555072e308c0df920c842b19142918241042a332a480ca5f14760d6435148218c7e2082088c645022123a6382886510662d341e085bb0ce2211c474848f15b923ce17a87cc91d30ba45c446558caa43c2389c9b314be1c4c51d47ef8cea0da21b6c3750fde0db2463c64f001122fe06282db10fb21f414648a98dde452c4318671086e0d5c10e48a7914e087c1748ace8c3b187415248a785d2296244fc8b90fae111244dc6750cde2b72448c73d0fad220633a8673159d21c61198b069043037c56e88910cea1a8a402d2cd1b3619d456e47d18cde19cc5c447cd81be33c496647bb86b22b3a3d7c2ed086d1ea61748d8116e108c625886ef04611e6e25781268f23254c2f086e3088d1d963398b3e8ec722e422c87558cea19cc55f46358b76257c184c3c1091d04a631a8128846316f42cc83ed0bee0c241184447995a111a3a6c35f06ba2702389c6751b3118760c38d368557170415541c18e0607022c9c3570b25002e288800a840b081430e46f58dda1bd2291c6450a450b4e2b482d287df160438943238ac60fba083c323020d0c6e149831b052116fe2aa85be8de71bcc3a6470980b223a223dc55f08f51a8e2aa86a2824703f4091466d855a21c210bc01d042d00ae2a8802a838f158c0e3429b8ce20a6a270c95309c1063e378818e891f3474336848e8d2b0d6434a46d186b6270234ac35b13a118ee4eb8361157513be27789ee8c6b2b441b089ea8c5316ec314462d86b627ba314c4b1198232f2310c35706b22b6a30dc61b13d20d84567461b86ba0d7c4e245cf8b9e2b6c1b089f28b9f0d741af89d08b930ba42d7c35706b627a2263c70510ca1c94391897e886f16ec41684c7086d15f62898507179d))))) (q (q (q (ReplayFast.packedGroup 6 0xec02086ef01be17fc02a81c11b022ec202ac117121205a443287e100aa30745c640558af63452020c08f00821bbc06f809d00ba1c1c43287d30a2201541198ae680bb023c06f8041013a1bbc02e409d8a220d5c164408f8082037c047809d0f020874338866f0ce6189c2888bfd0802144c5e1409d811e010401d86ef01be02741af870710ca21ac41985410a2228042898d9513fa084c4da840102220e941968a1a813b1c0c3778b750e0e219443588330a8214445c08d9514be0ce42008111074a0cb45d2408f8dde037c2ba8041022e1c0c5ba891706721bbc06f851106a62e0202ec70710ca144469d805c80831bbc06f808f00821aac3c08aef0ae5010602080df06ae186c06f8041011e00ec056835700aa452c43187c909ae19d46058aed147a0bb46bf809d114220a4460409da29621943e98365054a34dc1668a2909663122047c04109a2452a02ac6730ab60872020c6ef01be0104440805512921aac2b940558082220437780df0e0a219402e80df0dde010401d888100aa2404382886b0a82219439487030e4a1eec047863f065a0dd410a8caf04820f1456a847d05060fc2047c0090a3e08543278375045a244484340418362252437780df008215cc032c673171901060d8894900aa1bbc06f870510ca21b42d4886b0ea62044394803b04e61c8c03285af011e1c8c4a4862d011a010404e83c5032e1352047c8c30e4625243af808d011e3492032c6ef0e0a21ac2a0840102221a4403241b180aa1bbc06f8703030a045c17f89170dc60bc438285e510ca21ac43683c10ea616a40d08811046219cc4bd872903621162118c00d16fd06c64bd827301be1c8c0068b7f17360104193875e8343045c17f86df122e159439780090e79017622c86a30ab62e02020c041062d015637780df00aa0a2402e8ba31706155c678857280bb1bbc06f88a711b9015637780df00aa252402e805501be2ec437785c880ab1bbc06f81a100aa0bd45c186730ae501560d086710076045c37780df0ae6257c2a583c1016a01543d441a18dde00ec0d88bb080ab147c08b8b791996015437286d90dc606842bc41b181be1c1443288330e46045c38185bb0bae0f045bc8ccb0dca1b6437184c70362147c0d0805512a615e202ac09f00f201520d0c3fb09f613d41df813f0a7a331a020c09d1a9a0f1423e81bf0082120a02ec7050ae621940d0876880771bbc06f805d0e0e219443787d30cca1304280823104aa159c01d877303b206642be41d983f6045c1ca81af100207646c8403b80ba130437780df0e0e2194314803b0d16141c2648a0b0fde2bd2264c671105a1324966403b81be0174260823104aa159c377870710ca1f4c0fd81170075110e0fd831084ab1bbc06f870710d6150443287d30886095434344438f2a18a433042318982166c11886750ce6141c572423180ba13042cd85010d12110c118868b86be0d7428389c68d13166c26086ef00ba037c38388650fa61a1e119890e888707ec2b48117072a110c0d74661921e221448242558e060fa420088cb1852241419682548c73037c38388650fa616fa30ec3572599130630e859b098201742ae880d13a918762cd84c10dde017406f870710ca20443e986ab043a19d431c8afb066f187419b44c180ba1bbc06f870710ca1f4c26085bf83f6045c2b4803b807606ba183c009022a0bfc04f83070f2215e423f86d905e21384404865b075e03543e388f089831bbc02e80df0e0e21943e984c10c521aac2df880d054a34dc0c68555139516fe377870710ca4b3431c83830cea16fc57946398cea16fc4e346298dde15d22dfc4b1059b1bbc16644c1898215ac08b80b50b7e0f5e66586e305e60bc42f283d107ae00d22dfc62900ba13042df883901be1bbc3838863199618d617584368c53037c02e84c10b7e1bbc31492cd0ce220e2314c0df0e4635122dfc1170ff2078c69b45338a66465a260c05d01be166c26085bf0c3734e410e45bf8dde037c38388650cea19cc57284b1059b0b3433087da815b1e1437780df0b7e02b43e645bf822e0bfc17588a88b3701742ccc6ef0b0f037c2bac70709a321bc33288650fa61dca260c35700b9110e0248d0c847708ec33a894b16020e0e0f48d36847720341b28b010efa2732118c0df11b608720ddc1fb03e5066629285cb07a6221c8b88d6523fa110a094c393047a0a4a056c80d0c710176377805d037615d426080df0e0e2194056889b13f20d6c6bd40ad815a166c3778707025206642e085e5078215743748b970476366a0ccc86b0a820e0c2df412992a6166c377870710c62064435854110ca20444f5823113ce301425885c113d2179420983d1078213442bc40ad8dde1c1c435854110ca204429285990b0e226c094861b0b96191446c80ad259a141c19b81991dd5186e44d8d7b0e8621a419688e28b0f232c2ae85870b7f2e5c4908a5a8b43254c64b82fb079e0f5421c459991960192260c6ef037615d416f859b01be1c14432805d098225741e08b99102218ac4fc44c181be27e4377859b0e0a219440887971a020e0c5ca855d099e166408686fe87072194408855d0b410b7e39b85250c9e100416783830fda0b7c420841d8982107466243838e6e149432782cf0fda35243df875d234e0e0c145457597622e6437780df0e0e20d443241bb8376) (ReplayFast.packedGroup 6 0xec06f808d0081048e3a6863a811b003c02ac35716490106319850a807719c43398b3a801f00ec00781230dde037c38388650e421c94095400f80aa00ec37780df00821c1c43786650332003c2e78b1504a63222007c00f030a02340d1c5670169066600781850dde010406f870710de19940468055007606c40d181991a26070c51989130dde037c383886510221f4c19b8a7e83871bbc06f870710ca20443e989d1066e2bda0c2c05515de015401d823b02471bbc02080df0e0e21943e985bf011b00ec046812302ef15542ae8a1c8247015401d808d0b9e1bbc06f80410e0e219443787d30cca08740918b0306ca05dc8a141238a220e0c519408d8076003c04681b10429023602a803b0c42003c04681b10dde037c383886f0cca21b42d488630f9221943e98185043a302c1768365054a450c4228389070e0c5414b820d03d609e413487b302461c542ca408d80aa00ec310800f0dde037c56d92cd036211e2007c05500761bbc06f80410e0e219443787d30cca003c2e7808d14462c242ae83652286354c0bbc279070d023602a803b001e08cc046855d0421023601d80550476003e04686ef0082037c383886f0cca015401d8231001e288c5848c5303d2476454f400f8b9e1bbc06f870710de199443187c910ca1f4c100823b141e14b41768365054a450c4228389062a070c0c680fd13a205dc0078bd70f1e1fec20c420181be19fc4678201160508ee2e78212846719fc58a42318dde010406f870710de199443287d300aa00ec08b835704622c241b282a5228620ac1c3816904f2078c966854b035d08c602a803b00820d5c08b86ef01be1c1c437866510ca1f4c118856b04661c8411d8365054a2f74415423b81be1a8c58142338076015402086ef01be1c1c432844f162908c61ab86ef01be1e1496682158ab61554600421381be0872108c03b146508060f488bc83ab204413e41bb8a2600320dcc507024f337c29940ff906620442eb86cb09a5023602086ef0c710196283853280ab1664020cbbb00771bbc06f803b00ca1c1c432886f0cca023402080ff0a36015433783690c1e275410e879d0a9e078c18e857b142d01560328055011a010437780df0e0e219451a867b06d103fe020808d00aa1bbc03280df0e0e21bc33288650fa61aac0dc80ff0cde0da435189ca81ff1aac36981bb1609010602081b1011a0154377806501be1c1c431886514ce049c30780fe824f010401d856b022e049c03286ef01be1c1c4328055011a299c3e983570d4621c20e6c117022903fe96687af06d2289a02ac06501be010401d84d7011a015435580ad03720a542d68b070dde1c1c43187c910ca144435181e901fd06ee0f4895083731bbc38388650fa608ca02ac0410362015207fc7d306ca0a9469b81b90fa61bbc17682a5059a0c5407f84b30f850156032804100761bbc06f808d00aa02b435581bb259a19c433a8333047506ee377870710c61ebc20d4055811a06ec08b803b00820154032808d0dde037c38388650fa6075467886a303990756377870710c60bfc17584370c3907361198b00837719c4677408d81be18a4032c065011a06ec44d86ab0dde037c966855d13f106ee06f86ef00760104032808d034622bc35592cd0cea2b82046c08d008206c62b580b5822e02d41eb408d80ca023435582890dde037c38392cd10c61ebc5d841a38ace146c0f98737115620941b982010e5e15fc23088c507fd0236020803b0ad6045c046812783f6027e0d7809f07de2024665408d80ca0a2437780df011a24044428ae0811b0a2447940658076010437780df0e0601940468953022a043408c8113082211fc27083c107a210e417d83d30296054c0d1878b03e6159c32d83730e0e1bf428a8865093a2044257812709a6144c13b41a38dde1c0c4578b750e0a21944088196822b0bfc08a86e309bd065e086811902260db426a411592a60bfc2bc86e30825003632f84ef0019040e1428102811b00ec020808d01be2ec4377870710ca16ec0cb8d8103820fbc3ed80a3010e12cc5d085470f4a068c2bc408d81be01040468bb10dde1c0c03288af0e7a1f5c5d084b304ce0452046c0df00760104032808c822b1c140d88864811b037c5d886ef0e0e2194381882d1b020f0413388af0ce2116404681b1096604520d8c5bb10ae32f208acd5313d9023642385630fae220c191808d0a3e124424380a3089a15e421c84b505f6097c0a7828d0d72112a032c56b022e02d41eb8117039a1bbc381844304e606c433781151122019208ac70710ca211c08a41b1974e2ebc28888e8832f20b41e09170822b16ec184882c80cb2e8c0328b9c815b146c2b381f311562094100829d08c10196259892c80ab146c0dd40418076010402a804900ca236c57686ef01be14fa024c51b03f615a408b8395035e01240af81d5013f146c2bd8d0480cb010401d80550a36019404786ab1116037c577821c80cb1cdc28d848880ab1bbc2c3805480bb047c00440558076010402a8703013a236402e80df00ca087204ec9530a3607ec08a81171a321e446658395122e196c2e986e50dbe027c66c84510af617f202ac05d01be027402a88d8813b1dbc10e405d80ba0d6c4fc408f8ac215ec1a4405d8076010428d81fb1256045c1ca809f00aa045448b857909c2174c1d8821080ab)) (q (ReplayFast.packedGroup 6 0x1b8c1df412394ee1154546409f843e0822027c04f016a027c5f980b502560cfc05a81231b2e03dc4738a37187e0c0408681848257141461f409f809e02d45f9804f0246140405a812b146e140405a833f04fe1cec180810d02a20ca407b88e7023606145fa809f15f10616258866f06b6204a095ca370aba04ac3c48c7a825712c461f4123816a323208dc33f192e010416b872f098a04aa05ac33f0e76149c334404f867e013c295806387d243a2027c3411a560cfc027806311da190c30b8a2113fe283451384b10535018e03a804f067e28d435490ee809f1cd419f811b009e02d419f88ed0c861bdc280873511a6048c0938d770f4e044c08c814d02a20e8419487f50192067c0bc830d0c0e08941a5888d18ce2f64616806318ad02d619f87350236049c6bb8123067e234c47686170dee1cd43d38113023205340a883a106520afc15787f50192067c0bc830d064a0ee41a582710a1a061433780b4830b12ec6274179a2ce0c8204ac33f0129046e3fb8300809f0cfc0278095812a1eda027c33f0cae046c39a833f0742009c1808c9700820b5c027812b982a2222093c0d924d9048e0ef89250379046e0a68300816b02d47f1411198d60c8205acfa5031606343e0409d9f4a062476940559776027402a40ada1c6419c2f790f481431574409409d83ca322a02acbbb00aa0274645409f878a0eaa04ec501068101860308bcb0a062f52037c33f040604040684061886a141461340559916011619f806119122fb444a833f00c223b4022863d0c31011639a833f00c245d43db86d905fa05341d082bf0fee0d8c086852702ee23b403e91af008a01541f54061868201845f6404582ee02346138c59008a314a030cd2b00de185c19f83010a4e1cd419f810d029a1fdc1d08363057e32240bb8a3300ab46bc39a833f011e309c5ab8c53078e119c02a880f0fae49bc0308c40811f46bc39a808d0cee08dc61787d70326311440885710f0d023635988551022064c4c78c2e80df34ac5f6833f06020cfc321852702ee185c8d7806f154e29fc1f6842b0782325a037c735067e05341d08643000e0544814806f1c9d01961ad89b8807700ec629405587b2435a024c35b146500ee22984e3078e175c3658872804f0e84401839c801f009c0078b6a804f003c013804901c5009e007808d004e019401d80df00920274050805502462b2404740558a361c0c4a9811500820434089811905f2052c02a8373082213843c5808f0cb60f046c1866f09b6027c3cd40a1804e027401d8049001e023406f85cb07a62fec8b880a102460612050c1150146044c270409f8a262cba04ec09d001e023404f80df00aa023a04ec00f011a027c032803b01be04445fd81268093009c032803b0e0602740d18048811f142c2898b32811b009c032851b0076003c381805d011a22e44558444811b1c0c013803b00ca017428d800f01be023405681230ec6023c432870717f614e45668b4113ca257422a83c108f502360078065004e00ec28d80df08021e5c3b38bfb01421c1c09388650ce6204404640a183e604540a58040811b2cdc0dd8b2680cb023400780e300c90236032854b0076009c007870303f6045c0ec81af125614942a7808d014205e45a8408d80ca156c06f854b0076009c0ec850103f6149408b81b5035e1c2c43587530e0624ac183808d001e22dc55f9145167d0236032803b004e003c381873705be002444f4065825600ec013800f01be0194091808d1592046a046c0df001e009c01d812b00ca0b7c04680b50cea22b44e08ac10a261ba437684b10e0a0f04431895d22e201cc40c8ac723fa0c341f684e7069a436c2b781590b6102d60918197016a2ca20cbc12318550236091875518562c844ed8b351652144c29b406580ca023408a84dd0226046402a870709c24b3443283c10cde20444f0862b1689023604f808d032e276c59a835f0a6e4b3428981ab119635b20cbc6ed037102365fb808c80cb1cdc0328567022a01040a58d4080cb1d9c0d5870710ca2044093867300ca2cd2093c055259902360468127164104ae01d8027001e037c38181fb0ad2045c0ec81af036a24ac280852500120c1c564860b0a1502d6289850a813f19bc3b2403b801e009c01d80b501c6152c0fd8117013d02d6007803b016a038e2ae89e4816b003c5b1803b01be045c26e870710c618d417f408d8a0e2c8201dc00f007602345b180270a36003c06f867119aa4b341e08b2517f6180c5998a5719ba19240cc8d0a8077003c0468b6301be19c408d402781c6009c2a5803b001e02d440340e3801e18cc06f800f0076009c09584410aaa2b0c0718a4c825718cc3858865108e20cc3908807088216ec1848b4c808304544a98c9705f604641b840278076003c06f87030082065c30581b1004e172c45186eb259a19d409541b1801e037c01d8041032e182c385850b10da19d42d48abb158606c44e081a183d20e5a0cbc703022a0434089811909c20f041e980270e16219440884d48083023400780df032e20dc338804083330b1c3e04197811a003c06f850b0ce22d8a0c2cac9259900ee00788b50076003c319403b81be003c01d808d0e06142c385866f0ce61d544328b3f1022065c17f88c3001a1b8c45f875f166e17940d083b48077003c45a803a82571444561403b801e) (ReplayFast.packedGroup 6 0x1a8205ac06f002a02be19f865d015e024617d816b05e21032037c33f06020054037865b067e0bec37286d91aa20244058c895015f07bc1ec81ed223101be00a833f02320bec178806f051e11d2037c2fb0dc61b9400286fd080e029c1cc806f0641029e0a6813509f501be37e8c6b00de027609d84f4802b34ac39c833f000a005404e839d014e129c1808135029a02ae6aa82fa814f005439c833f013a0e7400280a90b06029a054c0a905fa1b9436c8dd0815304d40a684f6813b005406b809d05aa00e200ac09d067e0b6411c87fd002a027416a82dd05b208e406d800503be075c1f980a8802b027416a82dd05b208e406d833f000a1ff40ef81d7002a02a66d080a78ada1db200ac33f000a1ce416c82d504720b7406d83bd1b3e0052050c05304dd005600a875103a613fa04ecd2b0e720cfc1d0839b03a21d6c1bd409b80ea017a047c2ff0dc61782046c2ad191d01fe2c0857f071501960918ab0804f0194013842908463982037c6fd022213fa032c02700c744642128e7480c31b0c1b386c080b719c43378aa080ab00c41ee4043838229ba002cd2d000900e6695837a804f44547388427227100964dd892f1515004e0098ca91c36094480f4013a0ae24a48044005867e068c002833f004e004c08981191a560bec36c82f1017600940ff833f05f60bc400981191a56364c23a86e30bc21b6405d86df0dca065c10280bd080a1ff46c482810b2d009637185e103fa1b7c372873906fa0a841d0839d03260b7420688eb0a56029c0b5866b07b207b401c830d0f46009410287850b2e1a0c2d98aa3150626f45588a77151a16ec25c40259fde3edc76e82a91cc5004e19f873905fa1b6405d801303ea080c295805480270cfc083839c800b0cfc0d18617067e009c39c80051a560bec18086e50dbe1b640868119002609fc1d0839b07d214ac0ff8d89056a33ec0d380a71a96291451f89af14821bb42ac887a80270cfc6958005002601bc0314013867e0c0417d82f31a561b7c013876d00ca046416e82d9014e09b4178840d05aa1adc6c98475000a1ce41be852b029a1fdc2ce85910ac200941bd8127036e0eb403f8061075e016c021808d19d6004a046c1851565010e02d807f1f96419c759904509320a8c0214055a3860152012c33f0e720e740b280250a5501961c687ca8027004c7068e551bba126402140619da63f8c24590d721ca061404e84731409009601281d701561db2021c0e11965004e14f82a71c7d001619f80270e7202d4323864d1a560bec18083410dca1b7c36c82f305e2364c08681190a0205343fb813b1aa200d415083a1056a23ac16e86b7014e1db42a5806500c22fb402d83a303120f041ec83b108e20c8c002808d09aa203c40c808f1fc6004c6f58e351caa37746fa8e1301fa010a009c24d1e7e3e146c280131d4d023e53f8a95154e2a24258857109cd02367ff8fcb20ce3acc7a28e25208a416c7c480e504f60a8c04d406180ca01845718a71011a33ac2e6408d9ffe3acc13d904480cb049c198406183120ec40c240519c56107c83b4049a1aa3d841859062808b217c1804027867e068c013403b831638aa013c03b004e0cfc022805100ca05dc0308d2b103e1e9c0c986e305e2043408c8239011a065c02485d504de178a046c0270d2a34ac3d3810d0c2e197408d8aed011a28c461c84b1014102365a5857280cb0cfc39d827f01a2080c03782af06de0b8c06388b101e901565e4816280a3009c1be870300a9011619f803b004e0d04695806f008a19742ea849e808b207c17886d90dbe1b9419f8c9700a202a4057819880771404013833f1a56207c3d382f1021a0464032803b047209bc02280498db21edc05e824502d62ac44dc8a5114fe037c3778ca0808b207c3d381191a5600ec11c806504de1b6436f80450a56196c39d80f680770194013804900762fb2024c81f0dc61784024403b903e0bc437186d90dbe1e9c01d80b10a5601443ee40658f4e207c37180270bca012401d8bec80931e9c0a6881f05e21b6419f8d2b0a02009c3db8183020217e411b840d02d62ac403281ed063100ee30b865d067e053439a83a1057e009c2938177021a1404644803b0cee023c629403b82ee0234024803a830714ac2ea873b03064552022c501004e01120aec491197503de19f8113029a1fdc1d082af06f605740bc80c9033d02c62f2846f00a322240288485098a367405880c510f9009e013804f867e068a013c027067e2254027870301be0cfc180802701ee065e101814d050d03de19f830102320bec178803f01be1c0c1be8101081a03dc0b5849f07b236740f680d11fde3b7473188eb05523eda080c33f04fe23fc295810081ef0cfc17d86df01be1c0c07b849e804f0cfc013804f0e06080c1f48301029a43a208dc33f0602046417d82f1007e065a013c33f05f600fc0278d6f035609fc36f873b0236009a0d5c33f007e1c0c295810103320e620c9c10103260e620d1c03f0602012c0a4807b018a030c079837b11fd02a6180811900820a4c14680a9018a09c20ccc30102320bec178803f0516064c0618041015222220cbc38f00820f4411c84748327059400a828a82bb0af444c410785fa041c0ae418d8722009a0c5c1dd20ed00e601c861080a7014c1804189a1b6333c7274185a1de4394333909a8257))) (q (q (ReplayFast.packedGroup 6 0x40f20fdc0f1046907ce2f2823d0d8107be27d84f7097a462a0f6c35d128107ae1fe80bc83c315545ad41dd8ce2335422983c10a86123a0edc4b10fd10766465800483af087c52a41d58c3e16e42fb41d38df21c6a0e8c601105d035606a81d08007136400141d181860b9a0dbc0d907ed015600d805482bb190c38b413187aa0f3c098840e806b1b8436d85c30e0207840ae8034826304c40db824f048506de38081b68003148c11f8645080633743b08001081d015e3368057042e090a015c5bd0055063e311818e839f0d1c68385de838f155463141c38aaa2a620dec5550a9e2a1a0ddc529000906e639886530e2d06de17b85dc836b15545d4418f922a12dc0c741b18792306a067c0cf190906ae0c392f0830b155454d41798aaa2c1a0b0c0d501ae1a92097c00f1a5a010a088d205073904262d187aa81c719fc08840438086003a044d0ff0be241ba021c0df0016001402186c70dde038c0b986330e162194408812f099d010e00581090e0e219404481610ce206ac392804282c3158c521832301db207c46487a681131c1c435854110ca04240448005156628cc5b584e501da18bc64440ed82c2198c341864901da31fa021c0431aa6204450b88d1025f04343d340a786460612044c10901121b143778acd16ba27940978a570cfe1564088408982f2042404480a70357219c96640a78e42029a044c10900160224446870710ca1c0c966893d04ca2b340ea8afe83470cfc24a4109801605cc00240ff8c92198a005c5350016003a076c61f1061022638f80ec81030d6c428405b81120422005c0df1a5a002a021cd531441002e02d81b103561e0469581830f4e04340058b41180e30640408a08801719f40d1800b0792010c3198a9b01fe219443041b183561e04695818316c6289c63c8c5701031bbc45d85110d21016e02d86bf067e1e9c04082a08357001406881a70a4a0abc01c81df01d5069e19f827e80b734ac02d41a380160ba43778b5c80b708e43d3811700b5057609882b881f703ec0ae8e14833f107417141999a0e2d9425641978aae1f020b3c203065d058e08e85d107da0b92099c16702c6073c0994193800a003a0c6c14d05fd060e0c1818d000a0cfc2d0418d8a6a003a0c1c18303170e7c5bc833f001d060e29a818300b6003c00283d3067e325a0c1c239001d016e0c180df02f21e140c5805b11b64b3436286ef0bb2087c566405b8f0a0fe4466805a8317214c3c289bf14f2295c2af8212830b10e440f4183801e001440f833f05e20bcc2078c9682f30d641ad89d482ef413480b824d1c7d05ae32785e6824f049c47d41658c9e0b3a0aec0fb1c52092c721412790922ef44248126829b044c08c803482770d5c46b412f86b21b42095c17106aa199c217412785862b7a091c123142a154450341238abe154c5fc411b8a8a19143584111843e1762083cd430489040633e8677167d03f61f6882681ef05c42c940ed8ac61db2070c35706b627da067c69d17e502d61b28b5a8143157405040b1841624ca057cbeb178a11545e840a986ae116422f87e30c121dca053c70710ca4b3449e8677163102862a78a1681230d64048409da20e43dc20b90f881230d5c56f408d8aaa1474272406f8bda17ac83440638dca04aa030cbab06ca2d7202dc21d16c5013e1918563148600d2021c51118cd00b66348c510ae230fa002c04f000900563d68222800b34b419f80050dbe0bea002c015040600b400a833f000a146c097402d802a0cfc13f8015040600b416c823905ba0b5400a873b067e00141ce851b02ca1e2c103402d802a1cec19f83010086455401683a101020a4a016c0150e76010c8aa833f05f600141d482d1005a02bc64b89530a3602840ed803880870cfc00a827f067e005439d818d005b034400ac33f06520052012c72b0e3e01c46c1815c802b00148d78d2b002a0cfc03780250e72010c03083a10736074402d87c500c6023401686c0811b1ce4361406381da122a02dc0250e720cfc021839b074207441bd86990d81010e19f8301004a0b644cb804300de1f1411c8015067e0bec050848a80870cfc1808025067e0b640378015132e0014203840905b208e417d80a10f2500960378015067e009402183010cb61f14147833f05f61b8c05085df03fa009c243814d019d010e012828f067e02341804025867e0c0400a806f121a023432d87c5067e0bec04886e505e602840e38411111a07bc0218487004e018c396814d013a2acc5fd8d0300b621944358573004a1d4c421408d80de0014203833f11920bea037c015067e001404687390fae01bc1d0839b01521ce413086c080df005404687390fae0cfc16c800506020bec37286d9014e01bc1ce87510161027655a8a9915461ee4275408d921a023432d8015067e001418082fb0dca1b641798d51014e104408c806f08720c8c04e839903be02c6093858a813b0c8c446856f03fa07bc32d816b0fe644f43dc8ab715662fec3e7851c811b0cfc04682fb000a1bf4372809d014e0c0204ec0bd0dc61ce41d0839d0d6e05e2046c015067e0bec05e811b0cb900566958005235e0052037c09d09fd0056037808d002a196c19f80910161023619f8301000a0cfc05a808d080e0f6c64b408d80de001419f80150dfa02d417d86e5011a04646ce82f10b82185444482b117d2) (ReplayFast.packedGroup 6 0x86a015c001002a0c740a8815b060100360008015065d0006000805300a219040b0804d0c9e1ffc00680470ade00aa028c04d0002190432787ff00a600342b7804711f200ae0c18c85187e213401583ed224d00ae6428beb178a00ac5e84001809a000439b80510e6e035c57e87ea80a7193402680010e6e01443b381610f3101466628378809b0004026807f01590136026800100a61cdc006857f0ece1fac3bd818300a2011c461826b0ef6022c02b8ab9090205da028c64f0e6e03cc0f9805d00f5013639b87670afe1fac32780b100a2013403d85e500bb146c02586e30dba0aaa028c7370d82011c66387670afe1a9415d81a501161fac3278183157202d4028859d0b110146327801302421eb407d81fd00a2107c03340538afe160439b83e500a6184c05840538afe16041f2873701b60a3415b86c08003254c0298001000a1cdc3df876701721b02000c64f03ce000428b80b880a70334064858e801b1a0c023873700ba1aec006864100ad0036029857f0d06060c3cc808d001a1cdc35d8641190a01c427684f302de0aac2f24071a0be17c486d40538d061cdc35d8641011a1ffc006818300e21e646428bf3187e0fb4397859d0a0a4372006c68300ba060c03880b70f321cdc35d8641190a02342b7804701322fcc09180eb019630fc6428bf307da014c2828c7710360844408800c81d71cdc35d808d01d6053c42e81f281d7160419a88170a36190407582210272085c17f40eb802a146c19a80470556057c08c82f90f06241c278820a80af0ab402b40b78d06023400240718d0602340238cc70e6e01c40ef800506ed023632781e680bb1cdc34186c0808f00542d8804706860232023c05d002a16c42b387370ece1e5c39786db004e17942518046802b0054195864d0e6e027636a80b6802b080c0fb873701ea03ac2b385610b4e167c00a86bb0c9e060c3b3837717e6434404e813f02960bfc6aa80ef81de0cc2075c0eb02ae0564194812481d71cdc07a87670306080c0fb85ab06ee26b4205864f17e6027425380ea813b02740fd820a81eb060c1018535120d03be68d84ad03320d1c2f240eb966205bc1dd85e481971bc461f40b98196033435240b583062fca056c1650009026e28d831c8117193428c4087849a1dda023c48d008e03bc4114079978231a40f48a3680eb11740a0854911f9017e116905e806b1cc443c4031820e417a017c685058e247a00cc01902d60f3c0c182291a66171437189ad031900661148183157200640008c088033006411480b48033000400c8075005d006600c800105c22fa427e842100bd00be01780311cf2095c821403184ba096470f402fa196392c12d9022803308a40008b2b0bc217043bf818315721ee404d40018452060c01880010116021c1488019010e022c43a827511ed0006000802f07aa0f3c0a78578805f00040a786048003000445285e2800308a40c180010a46321482f8031086601d4017400180f2147c01a8433015a00043a340ad80f200d46c58131048900d62f188e50b8a00d4122403182d634cc21983d508761b8c67080310df611fa018c16b087634cc2198ce1030608a4045808700320a4447b8143035900a619f8028805f0c7c0564029806200a40178474816b060c3dc408d8c9a1e6439884ab02ba1faa011c0b90046139413180eb016a0e9c160808d01ea1d5a046c0b50606023400781c281eb008c05a84e504c60e9c16088671aae06f2075c0b50d4e008c1398303011a003c1b980b9058a0d941d38263038e0b841a190b08173023421840b581720422011c023011b34b443340238172008c046800f0ee9008e2aa808d02f203ac05c812f10ce1c940da81e1016a0bb468e802304be0afc3ac835081d7219c0e68496811b02340bc40b9873e219a046c84b0172219c69c81cd092e06142aa8c6702aa219c69c854b148601a438f91630e421c943188431058e03ac2aa8061258a1f8c3f287e710661d043a980f70d5e16dc36286cd011a0c4c37b87ab044e119407a860c82ab01a4084c55516b903de34685d681eb1c442da40eb80460ac408440b990ce152c1f086df0fbd014e2828cb0804f1b6c2f086db0bca0f4c09480b8802b1cdc2d58015004e014c18791c1000a2dec2b489ff0ac229c45998bd301ee2f9a029c027002a084c5f94027804e0c7402981550d6e0ac44208449089612a418e87370b5615a4412888f01ea03ac1fa829082ab014c10987370d061b0c0b286170ca619240b3833518f6241c64285b916de1bcc55c405385f60bbc39b80530d86091c36c81b9004e084c0a4c4e91571014e01388250d6e112422583af00a622541ef402782920c7200ac737104a0c7400a8149082a0f641068026829305240aa8300802b1054109831d0ece088c10e80150bcd088e078804d02aa325a10ec64d02420d9c10a8217882a00141778373120e082e883820b1cb5085617d814b05fd048620a85e5069a170c0904213904a002a013c41504260f640134213882a0f6432c860106990836013820d069908465fc83c517a1000e0018926841b074409088790df212fc09f84f88417107c87c42078a5a161200fc01f040e02e2104c00506e5081e1c9807b018e474c01241d38a42074a102c3430751057637b815c84031bdc05dc647017502d605a8ba883ff1b948dc41fd9b0e)) (q (ReplayFast.packedGroup 6 0x305a041c00b157102060058bc080ff002c64640718016306a037c00b187d019e0058c68809f002c5b7404380162b2a019c00b146d00b60058a76804b002c645401b80162c6a007c0c70049002e0c185350316006c007819302e6002a00dc00b01be020c62b85110e1621b42d488650fc220440458a27005a0054468810d00ce292c619800f0086147c19f801b1fca06041a2402d8106315c4c58a270e0600b40278bb0805b1f5c39c833f107a00bc019802c80530004014404f90da16a428881a0805b1f5c016873c808714d402780710406010c0374071809e010c62b81e3009e064c28f807f00e20cfc040801b03ea1bbc021851112f215bc046801502fa3e9c0b88a26811b365c0c98703097a1ec400585630eda037c32a408180862d8a03fc04306fa01ba027c1f9073e003a01dc30300763212020c07f014a15ac5e08117073e06cc5b78169027500b600d804e803b26b400e80a700590076051801d063500b60028015096628dc4d68171067e05cc00d802f03ea01041508181079a31ec6468fa10cee01a404084cb005a147c7d3408b8a6a064a001c3730006047403082e50ae2327a044c563002901be0378b6280ff078c188407d878e005a038c043176101be181800e80af05440ab83930329005e02b801700de1ccc1a185270e321bdc5f3406f8a6a00145bd806f002e1bdc05d802300e22f8c5388b3317e20b1c33b8d8e80e301bc159801680df015c5f3406b8cfe07b202bc5e90a6a29c4599822d0a6a02b400bc0b517e614d40e04007800e005a01ec5711a1e034c0c38d5c804f2ae410f8c7a802f2cac04785e10b860532009c0130c9a0252009c64d0e62009c00982b30e91000e0018c3700de005a013c64d0e621b0a009c731000e02742f08007800e004c0138291043200f408a815305f500f60138013113a19040038293047a0a4410c819d039a193c326807d0002060c29a8215120e0dcc6948feb205e3974836824d00e1009e3af80138a6a193c1c98007004e004c35c8cc300fd004e3208013109e0a32009c64d00fa003c00380010c9e004c0a481530229004e0078d2900262ae2003c5350c9a193c00488c300fe001c16d83b50635001e03f807d0c9a015c32081830c9e0024000800705260ed44478d09120e2ae434f803d200201ac828403d990a00f41168b2303d2278a003c84f000e0a3203fc5e50b8622744a9814d0dcd01f6002864f0cc501be0378088804b1c9c012406b84ae389a014c029000901a66348053146d00be41e890280531494035401b803600a200ac02f18a201a45478b51005e314400a8bd30686202c045402f8306311c381809a802b00bc6238015013500be00a818318a1005620a8005174201fc62382b3005e005420a8657011a01f45a8408d988e0cec03f8ba0802b00bc6238c4b151e0234398807d16a2304c19e802318421bc41f6801508cd01f65478c4b045a0c0c056402f98962a3c20a802f189e1cc4326807d041e1af45a88c21039e03f2017ca8f18960284621852718260d045a88ba1005e3132050cc4b014230840c78c4c814316443538c4b151e023420a91af0a422e8416390c701aa06dc2c58d2f16a2001c8db408d811a144c628408d8a1e14146218205184101fe547809b0056023450b835f014201fc628806916a2313410085bb0ce2312c22c861f107e180c2fa8bd30d06225a056c3430061028604d80a105a6008a046c08d0137020c628408d989e2a3c3188677189a023450b80a106be35ec301885517a62c2c34283431016312a046cc4f151e18c462685bb058e023433b837d01361c940118733013e2bfc8aa80f710761994962806906d5026e6278a8f0c6231342dd808d06ae07740718afe811b313c54782c7111619dc0348d8f16a1022e01d8c4a80eb0d6c03a40478e66149c023408583760d02041c535025d01fe29a804280e3298c4de81e915310066322801880db1bd461f4015802a2052035c73b0406069c06882af033d019e0d587b4805f19bc312802e80cb00343c840378a9e00da02fc3b7094248e42fd405d8a9e064202cc35b0255015e21e812880a7153c0cd40518a4e359a026c679032d007e38f801f07c5011e1a18668807b31745ad403b820e017a015c34316f100561e388f480031e5c0c18000801b19344634001809a19340158641001a000400a809b019d00ae00a8001009a00ac18e80470c8200ec006851b01dd00ee006804d0002005404d81d080570004023802b092632ec09e912280570134326864103063214015800d0002011c00a80570d6e014c18e803d010a02bc0328059121601745098189007601440a3815304a20a641168ded01f2378a02ec641118606a202ccc15035203ea01ec0150056013402b86b700a61cdc02384a50306190432680012182399488f805100ba41d412882992066235401e870880af011c02b8d1b2239015e0158e67008e0134326818300ca190439b86c100ae000402c9079049a40da02cc04d008e190439b86c100ae0034326818300ca019c642859100a20162033d07d049a40e202cc64d00ca02bc03580590d1e322a02cc059010a1a9c960830508da11ac2bb869308aa306a02ec059109e429c041927d00da40ca029c0531c1203a4721405381ce03947ec4051802a06fc0e281cb03923df47f38f39020a34fa026c00d008e) (q (ReplayFast.packedGroup 6 0x140098c9905ca001c4498d63005e325c05683af010d001e64c8003020e13a2001c001000a004c64c800700c2000c2d0834f0ca2232c29482e1023a041c281905f021643c2002c2cb001201f486b80010012003441e800b05ca1bdc0018329004201541ec87a107ba0e1421f83b3017a003c02d80050112033a002c0070009003e000811722c61c3c099400d80020024003806101a61484874400b800200242f4800b0cae1cc43ec800905963264003811d0de2018406a85e902c616e406b802300fa12c4266881509c614bc2a085db002e09340ea400b80023264165800901ae074c0b1807d21c2341c86c400980020b2c64c80070012185c325865305ca008c018822d164a2db400583570cee1f02005cb25058e2db2004c00119ae04740038061001214a428190f080130004004880b05c9001e0238000800b081c002853511660474030857102e23ea2001c007000200ac022800100060e4c00280bf018a030c00780f100ee002c29087d90e5a040c008800d002a04dc0554015800214841d486f90a6a07fc17e8c8f09ea10e42038014802300040618103006a0ea437c80f10726001400780c7018a02fc29a805d01a202e4647801103de04dc17e86e30d421d2c00a80191166034c11740198a6a00141b990d0802b14d4002837300c21f544ef905e80230edc21c805e8017000407880c70186002c34b810f01760142005c00b01e214d40028373063a003403090d0801b034c874400b800203c41c98005001e037406180c500061c340a885270d2e002c17e81510a6a05141c9800506e61b941428c8f001a1f5400880491272126c4df905f1f3e3f747ac822b0ee1004629a89e4801b001429a80571165002e00086970a6a0514386850101e603c41c98005001e031c061837302fe0c34059833107860c940e886e5050a190c323848b07460334006800b00c20b2c08e88b3020200f2006c535000a0dcc024801108b614c442c905f0b8e036477880971ef1000e001830080171f5401d89b113ae0b1c4f040038002074c3f880050a6a04dc025811302a201ec29d87790e3645cc06180c70d2e1cb436b8381020e05ec198800300290026165861f1931001e1a180018106001c00c8625015e000431880b10016002400640198012020c003800b00360b0c04a8001000a007400f80190b96046c0388cc9005200cc03383610099007e004804f0106038c000401d801602c4041800700360b0c04f8024801b001411c811b103d002e04180011a56001c000800d03b202c4318800b00e202942ad800101ce0cfc69680750065003607280008017002c041800d0002002c019835b012a007405a800501ce11340b9806708ae207400f8089067e00bc08180c8803f0254000800501ce014c6a3810d00de0cfc01783fb05fa0f34031400d8066000400e80b5004a00041ad8095000e039c22984570a86207493781f1015e0764058863107ce1d3c66a825f078234ac146804f08ee0bb402c80890196121a005cd2d0001001e03f80070106000400280391a5608e417d824901620bac006806d0016007c076400b81ce02bc005861f011e010c05381da803f19240f5400d8002001428f80391a5608e43d3881f01da0fec060812d026a0382004cd2b0001001e19f8001800201fc003803301020d7c07383690fc614d404e92c50105001e1cf8081009e001c004802306ae02740008117121205a415287d30fc60e1c2ad802c80130274032811701ce0d5c43b8bdd0f19001e04e800101ce001c02080a11b19001e01184430002028400d85a500490006006839f001a002400080070162028c07380b508ba1524019817108d2022c0348037089a0f0403980a4801b0024073809d001a02d4051804f01b600ca006c001001a020401180e7015202741ab878d08ae49bc0f18117035e05a4152804e801b0dcc04c8443023e007a004c0010012008c0738535011a0202004c0b70e6e02ec397400181020024048806b0002006c04180270582039c006809b22ad01ae00d80810122008c073808308b207b43f191d901be01e2006c54f004602dc33540098012020c00d803300e2020416080e702da019c00080270125002604180710036156c00480b10102037c0354009812a00240068249088d001e04a800681cf039c05886710049039e012867501ce0254003801a81cf01fc337802481cb013c071c33f0015038639c811080cb02a4070867d00ca02c2070c56b00e102a62a580810152020c00d81ed01bf0e7c04e40a98a960e7c046c0a9009d019634086790036019403f408b8a9e17ca016c08b011a0b1c01640c98192033a06dc17110ed036679785311ec1005e216801681af18dc00b40d58a12005a069c50f002d0346296858a802b0f2c00a40cf86fe0052066c34b0029032e23180148193130c00a40bb8ac2005205cc4bd002902de38f801480bb163443f858a807b153402e803c816b1574019403ba1723e6c29890bc8073001401d80d70346036401c403b81fe0b6439c86c105b205d2005c00b007502c60058c7a8083002c020401d80160072013c00b004d01a6005806880db002c0364079801601e2057c00b1909029e00581d6814b002c0d840a380160382048c00b012102860058126813b002c483409b8016120204ac00b1359023e0058b46811b002c5c5408b8016) (ReplayFast.packedGroup 1 0x8343007e0004001820903ca0dca001d0d10002021429a8001000a0acc00080031c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32983 : (runProg 6 (evenMask 217) (s32983,get4 s32983 0) p32983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h40 h42 h63 h64 h76 h82 h84 h90 h93 h94 h104 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u106 := (R u42 Z2136 42)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s32983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7492 u82 82),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z5005,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1797,(R Z5734 u117 117),Z1797,Z1797⟩,⟨Z2645,(R Z6779 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R (R Z7623 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5162 u84 84),Z1088,Z1088⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨(R u62 Z2792 62),(R (R Z6896 u40 40) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4334,Z7781,(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5292,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z7073,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4674,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1609,Z5601,Z1609,Z1609⟩,⟨Z2434,Z6508,Z2434,Z2434⟩,⟨Z3424,Z7303,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7520 u82 82),(R u65 Z24 65)⟩,⟨(R Z885 u26 26),(R (R Z5041 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1828,(R (R Z5795 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2671,Z6806,Z2671,Z2671⟩⟩,⟨⟨Z291,Z4098,(R Z7650 u28 28),Z291⟩,⟨(R u7 Z1143 7),(R Z5180 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6940,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4434,(R (R Z7823 u40 40) u104 104),(R Z514 u12 12)⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨(R u76 Z2278 76),Z6300,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3191 62),(R (R Z7147 u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,(R (R (R Z4718 u63 63) u117 117) u127 127),Z680,Z680⟩,⟨(R Z1658 u94 94),(R (R Z5631 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2486,Z6580,Z2486,Z2486⟩,⟨Z3491,(R Z7354 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R (R (R Z7560 u40 40) u82 82) u104 104),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5066 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u104 104),(R Z5819 u117 117),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2693,(R Z6829 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),Z7712,(R u71 Z319 71)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z6068,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2928 u104 104) u118 118),Z6974,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z579 76),Z4486,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u90 Z1433 90),(R (R Z5463 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2342,(R Z6372 u82 82),Z2342,Z2342⟩,⟨Z3318,(R Z7209 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4922,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6660,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,(R Z7398 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7593 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5122 u84 84),Z1027,Z1027⟩,⟨Z1898,(R Z5847 u117 117),Z1898,Z1898⟩,⟨Z2726,(R (R Z6858 u40 40) u104 104),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z336 7),Z4203,(R Z7752 u28 28),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R (R Z5246 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨(R u121 Z2961 121),(R (R Z7017 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4596,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 Z1520 62),Z5496,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2377 126),Z6440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z7254 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z754,Z4963,Z754,Z754⟩,⟨(R Z1764 u106 106),Z5696,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z6726 u40 40) u104 104),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3614,(R Z7447 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R Z7497 u82 82),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R Z5011 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5739 u117 117),Z1808,Z1808⟩,⟨Z2658,Z6786,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3923,Z7630,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,(R (R Z5168 u84 84) u117 117),Z1102,Z1102⟩,⟨(R Z1972 u104 104),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2829,(R (R Z6912 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),Z4348,(R (R Z7788 u40 40) u104 104),(R u65 Z430 65)⟩,⟨Z1355,(R Z5299 u117 117),Z1355,Z1355⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7089 u82 82),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨(R (R Z1629 u28 28) u64 64),Z5605,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2450 u127 127),Z6524,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R (R (R (R Z7526 u28 28) u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z919,(R Z5047 u117 117),Z919,Z919⟩,⟨Z1838,Z5799,Z1838,Z1838⟩,⟨Z2675,Z6811,Z2675,Z2675⟩⟩,⟨⟨Z295,Z4114,Z7672,Z295⟩,⟨(R u7 Z1149 7),(R Z5184 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z6012 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2882,(R Z6953 u82 82),Z2882,Z2882⟩⟩,⟨⟨Z519,Z4452,Z7827,Z519⟩,⟨Z1389,Z5445,Z1389,Z1389⟩,⟨(R u76 Z2288 76),Z6316,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3195 126),(R (R Z7164 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z693,(R (R Z4728 u63 63) u127 127),Z693,Z693⟩,⟨(R u1 Z1674 1),Z5636,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2499,Z6600,Z2499,Z2499⟩,⟨Z3503,(R Z7359 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z7571,(R u65 Z62 65)⟩,⟨Z969,(R Z5089 u84 84),Z969,Z969⟩,⟨(R Z1869 u104 104),(R Z5828 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2698,Z6837,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R (R Z7724 u40 40) u104 104),(R u71 Z324 71)⟩,⟨Z1203,Z5219,Z1203,Z1203⟩,⟨(R u42 Z2147 42),Z6092,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2941 57),(R (R Z6987 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4506,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u29 Z1455 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2347,(R Z6392 u82 82),Z2347,Z2347⟩,⟨Z3322,(R (R Z7222 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u42 Z1729 42),Z5673,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2548 121),(R (R Z6676 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7598,Z141⟩,⟨Z1046,(R Z5132 u84 84),Z1046,Z1046⟩,⟨(R Z1920 u117 117),(R (R Z5852 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2740 u61 61),Z6866,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4221,(R (R (R Z7759 u28 28) u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),Z5262,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2213,(R Z6180 u82 82),Z2213,Z2213⟩,⟨Z3018,(R (R Z7029 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R Z4618 u63 63) u127 127),Z599,Z599⟩,⟨Z1558,(R (R Z5502 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u126 Z2390 126),(R Z6456 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R (R Z7267 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4980,Z774,Z774⟩,⟨Z1770,(R Z5702 u117 117),Z1770,Z1770⟩,⟨Z2613,Z6753,Z2613,Z2613⟩,⟨Z3619,Z7455,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R (R Z7502 u28 28) u82 82),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z5031,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1816,Z5744,Z1816,Z1816⟩,⟨Z2663,(R Z6795 u82 82),Z2663,Z2663⟩⟩,⟨⟨Z263,Z4062,Z7634,Z263⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5172 u84 84),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5960,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2848,Z6923,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z467 76),Z4364,(R (R Z7798 u40 40) u104 104),(R u76 Z467 76)⟩,⟨Z1361,(R (R Z5306 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u42 Z2254 42),Z6260,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3115,Z7114,Z3115,Z3115⟩⟩,⟨⟨Z658,Z4700,Z658,Z658⟩,⟨Z1640,Z5618,Z1640,Z1640⟩,⟨Z2454,(R Z6544 u28 28),Z2454,Z2454⟩,⟨Z3446,Z7332,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7540 u82 82),(R u65 Z32 65)⟩,⟨Z930,(R Z5052 u117 117),Z930,Z930⟩,⟨Z1847,Z5804,Z1847,Z1847⟩,⟨Z2679,Z6817,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z305 7),(R Z4122 u84 84),(R Z7688 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6032,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z2903 u40 40) u64 64),Z6960,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨Z535,Z4462,(R (R Z7834 u40 40) u104 104),Z535⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨Z2310,Z6336,Z2310,Z2310⟩,⟨(R u126 Z3301 126),Z7182,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4906 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u104 104),Z6620,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3521,Z7367,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z7579,(R u65 Z68 65)⟩,⟨Z976,(R (R Z5098 u84 84) u117 117),Z976,Z976⟩,⟨Z1876,(R (R Z5837 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2706,(R Z6844 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z328 71),(R Z4180 u84 84),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u71 Z328 71)⟩,⟨Z1210,Z5238,Z1210,Z1210⟩,⟨(R (R u42 Z2160 42) u58 58),Z6112,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6995 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4536,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z5487 u63 63) u127 127),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u62 Z2356 62),Z6408,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,(R Z7238 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),(R Z4933 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨Z2566,Z6692,Z2566,Z2566⟩,⟨Z3589,(R (R Z7418 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z7604,Z164⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2777 62),(R (R Z6874 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4240 u117 117),(R Z7764 u28 28),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5267 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2232,(R Z6196 u28 28),Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z7058 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u29 Z609 29),(R Z4636 u117 117),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1600 u93 93),Z5587,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2402,Z6472,Z2402,Z2402⟩,⟨Z3384,(R (R Z7284 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z783 u12 12),Z4986,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,(R (R Z5706 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2632,(R (R Z6759 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3642,(R (R Z7469 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7512 u28 28) u82 82),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R (R Z5751 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2667,(R (R (R Z6801 u40 40) u82 82) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z270,Z4086,(R Z7646 u28 28),Z270⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5976 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,Z6933,Z2858,Z2858⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4423,(R (R Z7810 u40 40) u104 104),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1368,(R (R Z5311 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2274,(R (R Z6276 u40 40) u104 104),Z2274,Z2274⟩,⟨(R Z3120 u122 122),(R (R (R Z7132 u28 28) u40 40) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z669,(R (R Z4707 u63 63) u127 127),Z669,Z669⟩,⟨(R Z1653 u94 94),(R (R Z5624 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6560 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3471,Z7339,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R Z7551 u82 82),(R u1 Z36 1)⟩,⟨Z941,(R Z5058 u84 84),Z941,Z941⟩,⟨Z1854,(R Z5812 u117 117),Z1854,Z1854⟩,⟨Z2683,Z6823,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),(R Z4140 u84 84),Z7699,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z6048 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2922,Z6969,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4468 u63 63) u127 127),(R (R Z7844 u40 40) u104 104),(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),Z5457,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2320 u61 61),(R Z6356 u82 82),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3305 126),Z7195,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4917 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5647 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R (R Z7378 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,Z7586,(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,(R Z5116 u84 84),Z983,Z983⟩,⟨Z1888,(R Z5843 u117 117),Z1888,Z1888⟩,⟨(R Z2716 u84 84),Z6850,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7746 u28 28),(R u71 Z332 71)⟩,⟨Z1223,Z5242,Z1223,Z1223⟩,⟨Z2194,Z6136,Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7010,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4548,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5491,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 Z2364 62),Z6424,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,(R Z7248 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4955,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u106 106),(R (R Z5692 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2582 u58 58),Z6712,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3875,Z7615,(R u76 Z182 76)⟩,⟨Z1080,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1080,Z1080⟩,⟨(R Z1945 u40 40),(R (R Z5861 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2786 62),Z6883,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4252 u63 63) u127 127),(R (R Z7777 u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),Z5283,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,Z6212,Z2238,Z2238⟩,⟨(R u121 Z3047 121),Z7064,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,(R Z4660 u117 117),Z632,Z632⟩,⟨(R Z1604 u127 127),Z5596,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2427 u63 63),Z6488,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4990 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨Z2640,Z6772,Z2640,Z2640⟩,⟨Z3649,(R (R Z7481 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7494 u82 82),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),Z5006,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1799,Z5735,Z1799,Z1799⟩,⟨Z2646,Z6780,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R (R Z7624 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1090,(R Z5163 u84 84),Z1090,Z1090⟩,⟨Z1959,(R (R Z5867 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2825,Z6897,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4336,(R (R Z7782 u40 40) u104 104),(R u65 Z418 65)⟩,⟨Z1341,(R Z5294 u117 117),Z1341,Z1341⟩,⟨(R u42 Z2243 42),Z6232,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3071,Z7076,Z3071,Z3071⟩⟩,⟨⟨(R Z651 u93 93),Z4676,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1614,Z5602,Z1614,Z1614⟩,⟨Z2438,Z6512,Z2438,Z2438⟩,⟨Z3425,Z7306,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7521 u82 82),(R u65 Z25 65)⟩,⟨Z887,(R Z5043 u117 117),Z887,Z887⟩,⟨Z1832,Z5796,Z1832,Z1832⟩,⟨Z2672,Z6807,Z2672,Z2672⟩⟩,⟨⟨Z292,Z4102,Z7654,Z292⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u127 127),(R (R Z6941 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4435,(R (R Z7824 u40 40) u104 104),(R Z515 u12 12)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨Z2285,Z6304,Z2285,Z2285⟩,⟨(R u62 Z3192 62),(R (R Z7153 u40 40) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z683,(R (R (R Z4720 u63 63) u117 117) u127 127),Z683,Z683⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨Z2487,(R (R Z6584 u40 40) u104 104),Z2487,Z2487⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R Z7566 u82 82),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5069 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u104 104),(R (R Z5822 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2694,Z6832,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R (R Z7713 u40 40) u104 104),(R u71 Z320 71)⟩,⟨Z1195,Z5215,Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2930 u104 104) u118 118),Z6976,(R (R Z2930 u104 104) u118 118),(R (R Z2930 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z580 76),Z4488,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5476,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2344,(R Z6376 u82 82),Z2344,Z2344⟩,⟨Z3319,(R (R (R Z7210 u40 40) u82 82) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u42 Z1717 42),Z5656,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,(R Z7400 u82 82),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R Z7594 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u29 Z1032 29),(R Z5125 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1899,(R Z5848 u117 117),Z1899,Z1899⟩,⟨Z2729,Z6861,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z337 7),Z4206,(R Z7753 u28 28),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R Z5257 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2208,Z6168,Z2208,Z2208⟩,⟨(R u121 Z2962 121),(R (R Z7022 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4603,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R (R Z5498 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6444,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨Z1765,(R (R Z5697 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R Z2610 u82 82) u122 122),Z6741,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3615,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7499 u82 82),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5023,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,Z5740,Z1813,Z1813⟩,⟨Z2660,Z6787,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5169 u84 84),Z1105,Z1105⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2831,Z6919,Z2831,Z2831⟩⟩,⟨⟨Z436,Z4352,(R (R Z7789 u40 40) u104 104),Z436⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7090 u40 40) u82 82) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z655,(R (R Z4692 u63 63) u127 127),Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),Z5606,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2451 u127 127),Z6528,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z7323,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R (R Z7529 u28 28) u82 82),(R u65 Z29 65)⟩,⟨Z922,Z5048,Z922,Z922⟩,⟨(R Z1839 u40 40),Z5800,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2676,(R (R Z6813 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z296,Z4116,(R (R Z7673 u40 40) u104 104),Z296⟩,⟨(R u71 Z1158 71),(R Z5185 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R (R (R Z6954 u40 40) u82 82) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z525 76),(R Z4453 u117 117),Z7830,(R u76 Z525 76)⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R Z2289 u106 106),Z6324,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3198 126),(R (R Z7165 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z696,(R (R Z4730 u63 63) u127 127),Z696,Z696⟩,⟨(R u1 Z1675 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u104 104),Z6608,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3505,(R Z7361 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7572,(R u65 Z63 65)⟩,⟨Z971,(R Z5093 u84 84),Z971,Z971⟩,⟨(R Z1870 u104 104),(R (R Z5831 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2700,Z6838,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),Z7732,(R u71 Z325 71)⟩,⟨Z1205,Z5220,Z1205,Z1205⟩,⟨(R u42 Z2151 42),Z6100,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2945 57),Z6988,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4510 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u29 Z1459 29),Z5483,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2348,(R Z6396 u82 82),Z2348,Z2348⟩,⟨Z3323,Z7227,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z4930,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5676 u117 117),Z1735,Z1735⟩,⟨Z2560,(R (R Z6680 u40 40) u104 104),Z2560,Z2560⟩,⟨Z3574,(R Z7413 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z7599,Z160⟩,⟨(R Z1072 u117 117),(R Z5133 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z5854,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2743 u61 61),Z6868,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4224,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u71 Z361 71)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨Z2216,Z6184,Z2216,Z2216⟩,⟨(R u57 Z3020 57),Z7032,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u29 Z602 29),(R (R Z4620 u63 63) u127 127),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u29 Z1564 29),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 Z2394 126),Z6460,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,(R (R Z7273 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z778,Z4982,Z778,Z778⟩,⟨Z1771,(R Z5703 u117 117),Z1771,Z1771⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩,⟨Z3620,Z7457,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R Z7508 u82 82),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5032 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5747 u117 117),Z1817,Z1817⟩,⟨Z2664,(R (R Z6796 u28 28) u82 82),Z2664,Z2664⟩⟩,⟨⟨Z267,Z4064,Z7637,Z267⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5173 u84 84),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨(R Z2849 u63 63),Z6926,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4366 u63 63) u127 127),(R (R Z7803 u40 40) u104 104),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1363 u28 28),(R Z5307 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2256 42),Z6264,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3117,(R (R Z7123 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z660,Z4702,Z660,Z660⟩,⟨Z1649,Z5619,Z1649,Z1649⟩,⟨Z2461,(R Z6548 u28 28),Z2461,Z2461⟩,⟨Z3456,(R Z7333 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7546 u82 82),(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z5053 u63 63) u117 117) u127 127),Z935,Z935⟩,⟨Z1848,(R (R Z5806 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2680,Z6818,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R Z4124 u84 84),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6036,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6961 u28 28),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z545,Z4464,(R (R Z7835 u40 40) u104 104),Z545⟩,⟨(R u90 Z1421 90),(R (R Z5453 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2313,Z6340,Z2313,Z2313⟩,⟨(R u126 Z3302 126),(R (R Z7183 u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4908 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5643 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u104 104),Z6628,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3522,Z7369,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7581,(R u65 Z70 65)⟩,⟨Z977,(R Z5099 u84 84),Z977,Z977⟩,⟨Z1877,(R Z5839 u117 117),Z1877,Z1877⟩,⟨Z2709,(R Z6846 u28 28),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R Z7737 u28 28),(R u71 Z329 71)⟩,⟨Z1212,Z5239,Z1212,Z1212⟩,⟨(R (R u42 Z2161 42) u58 58),Z6120,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2954 121),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4540 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5488,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u62 Z2358 62),(R Z6412 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3335,Z7241,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),Z4934,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R (R Z5686 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2572,Z6700,Z2572,Z2572⟩,⟨Z3591,Z7420,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3868,(R (R Z7607 u40 40) u104 104),(R Z165 u12 12)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨Z1931,(R Z5858 u117 117),Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R (R Z6875 u40 40) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4242,(R Z7767 u28 28),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5278,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z7059,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4646 u63 63) u127 127),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5589,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2403,(R (R Z6476 u40 40) u104 104),Z2403,Z2403⟩,⟨Z3385,(R (R Z7285 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z785 76),(R Z4987 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,(R (R Z5707 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2634,Z6766,Z2634,Z2634⟩,⟨Z3644,(R (R Z7474 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7515 u82 82),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R Z5752 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2668,(R Z6802 u82 82),Z2668,Z2668⟩⟩,⟨⟨Z271,Z4092,(R (R (R Z7647 u28 28) u40 40) u104 104),Z271⟩,⟨(R u7 Z1137 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6934,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4425,(R (R Z7811 u40 40) u104 104),(R u90 Z483 90)⟩,⟨Z1372,(R (R Z5312 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u76 Z2275 76),Z6284,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3121 u122 122),(R Z7133 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z675,(R (R Z4708 u63 63) u127 127),Z675,Z675⟩,⟨(R Z1654 u94 94),Z5625,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6568 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3472,Z7344,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R (R (R Z7552 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z942,(R Z5060 u84 84),Z942,Z942⟩,⟨Z1859,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1859,Z1859⟩,⟨Z2684,(R (R Z6824 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z316 7),(R Z4144 u84 84),Z7701,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5209,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z6052,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2925 u104 104) u118 118),Z6971,(R (R Z2925 u104 104) u118 118),(R (R Z2925 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z576 76),Z4472,(R (R Z7845 u40 40) u104 104),(R u76 Z576 76)⟩,⟨Z1427,Z5458,Z1427,Z1427⟩,⟨Z2322,(R Z6360 u82 82),Z2322,Z2322⟩,⟨(R u126 Z3306 126),(R (R Z7197 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4918 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6648,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z7383 u40 40) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R Z5118 u84 84),Z986,Z986⟩,⟨Z1893,Z5844,Z1893,Z1893⟩,⟨(R Z2717 u84 84),(R (R Z6851 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z333 71)⟩,⟨Z1224,(R Z5243 u117 117),Z1224,Z1224⟩,⟨Z2196,Z6144,Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R (R Z7011 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4552 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5492,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6428,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3351,(R Z7251 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4957,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u106 106),Z5693,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2584 u58 58),Z6715,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3609,(R (R Z7439 u40 40) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3876,Z7616,(R Z190 u84 84)⟩,⟨Z1082,(R Z5158 u84 84),Z1082,Z1082⟩,⟨Z1949,(R (R Z5862 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u62 Z2787 62),(R Z6891 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4320,Z7778,(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5284 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2239,(R (R Z6216 u40 40) u104 104),Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z7067,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5597 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2428,Z6492,Z2428,Z2428⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z797 76),Z4994,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1793,(R (R Z5731 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2642,Z6773,Z2642,Z2642⟩,⟨Z3651,(R Z7489 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R Z7495 u82 82),(R u1 Z6 1)⟩,⟨Z808,(R Z5008 u117 117),Z808,Z808⟩,⟨Z1803,Z5736,Z1803,Z1803⟩,⟨Z2647,Z6782,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3899,(R (R Z7625 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1092,Z1092⟩,⟨Z1968,(R (R Z5868 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2826,Z6901,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4340,Z7783,(R u65 Z424 65)⟩,⟨Z1352,Z5295,Z1352,Z1352⟩,⟨(R u42 Z2244 42),Z6236,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7077 u40 40) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4684,Z652,Z652⟩,⟨Z1620,Z5603,Z1620,Z1620⟩,⟨(R Z2448 u127 127),(R (R Z6516 u40 40) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,(R (R Z7310 u28 28) u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R (R Z7524 u28 28) u82 82),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),Z5044,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1833,Z5797,Z1833,Z1833⟩,⟨Z2673,(R Z6808 u28 28),Z2673,Z2673⟩⟩,⟨⟨Z293,(R Z4108 u117 117),Z7656,Z293⟩,⟨(R u7 Z1146 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6004,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6942,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),Z4440,(R (R Z7825 u40 40) u104 104),(R Z517 u12 12)⟩,⟨Z1384,(R (R Z5442 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2286 76),Z6308,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3193 62),(R (R Z7158 u40 40) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z687,Z4724,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z6592,Z2490,Z2490⟩,⟨Z3500,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5071 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u104 104),(R Z5824 u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2695,(R (R Z6834 u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),(R (R Z7718 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4496,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),Z5478,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,(R Z6380 u82 82),Z2345,Z2345⟩,⟨Z3320,(R Z7217 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z720 7),Z4926,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u42 Z1723 42),Z5661,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 Z2542 121),Z6668,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R Z7405 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7595 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1038 29),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1902,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z339 7),Z4208,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u7 Z339 7)⟩,⟨Z1232,Z5259,Z1232,Z1232⟩,⟨Z2209,Z6172,Z2209,Z2209⟩,⟨(R u121 Z2963 121),Z7023,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4610,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u29 Z1554 29),(R Z5499 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨Z761,(R (R Z4965 u63 63) u127 127),Z761,Z761⟩,⟨Z1767,Z5700,Z1767,Z1767⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z6742,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3616,(R Z7449 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z7500 u82 82),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z5028 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R (R Z5742 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2661,(R (R Z6788 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3963,Z7632,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z5170 u84 84),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5872 u63 63) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2837,Z6920,Z2837,Z2837⟩⟩,⟨⟨Z440,(R Z4356 u117 117),Z7791,Z440⟩,⟨Z1359,(R (R Z5302 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨Z3105,(R (R Z7102 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z656,(R Z4694 u117 117),Z656,Z656⟩,⟨Z1637,(R (R Z5607 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2452 u127 127),Z6532,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,Z7326,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7530 u28 28) u82 82),(R u65 Z30 65)⟩,⟨Z926,(R (R Z5050 u63 63) u127 127),Z926,Z926⟩,⟨Z1842,(R (R Z5801 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2677,Z6814,Z2677,Z2677⟩⟩,⟨⟨Z298,(R (R Z4118 u63 63) u127 127),Z7674,Z298⟩,⟨(R u71 Z1161 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z6024,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z6955 u82 82),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4456 u117 117),Z7831,(R u76 Z526 76)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R (R Z7166 u40 40) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4732 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1680,(R Z5639 u117 117),Z1680,Z1680⟩,⟨(R Z2502 u104 104),(R (R Z6612 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3517,Z7364,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7577,(R u65 Z65 65)⟩,⟨Z973,(R Z5095 u84 84),Z973,Z973⟩,⟨Z1871,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨Z2703,(R Z6842 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4176 u84 84) u117 117),(R Z7734 u28 28),(R u71 Z326 71)⟩,⟨Z1206,(R (R Z5221 u63 63) u127 127),Z1206,Z1206⟩,⟨(R (R u42 Z2157 42) u58 58),Z6104,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z2946 57),Z6990,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4524,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u29 Z1461 29),(R Z5484 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2351 62),(R Z6400 u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3324,Z7232,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z733 71),Z4931,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,Z5678,Z1739,Z1739⟩,⟨Z2561,(R (R Z6684 u40 40) u104 104),Z2561,Z2561⟩,⟨Z3575,Z7416,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,Z7601,(R Z162 u12 12)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5135 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1922 u117 117),Z5855,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2744 u61 61),(R (R Z6869 u40 40) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4228,(R (R (R Z7761 u28 28) u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5264 u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2220,Z6188,Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R (R Z7048 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u29 Z605 29),Z4624,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R Z1578 u63 63),(R (R Z5507 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2396 u106 106),Z6464,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3378,(R (R Z7278 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),Z4983,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1773,Z1773⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3627,(R (R Z7463 u40 40) u104 104),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7510 u82 82),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5034,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1818,Z1818⟩,⟨Z2665,(R Z6799 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z268,Z4072,Z7639,Z268⟩,⟨Z1129,(R (R Z5174 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),Z6928,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4368 u63 63) u127 127),(R (R Z7808 u40 40) u104 104),(R u90 Z472 90)⟩,⟨(R Z1364 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6268,Z2259,Z2259⟩,⟨(R Z3118 u122 122),(R Z7128 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨Z1650,Z5620,Z1650,Z1650⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3469,Z7334,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R (R (R Z7547 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5055 u63 63) u127 127),Z938,Z938⟩,⟨Z1852,Z5808,Z1852,Z1852⟩,⟨Z2681,(R Z6819 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),(R Z4132 u84 84),(R Z7693 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5190 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6040,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2909,Z6962,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4466 u63 63) u127 127),(R (R Z7836 u40 40) u104 104),(R u76 Z573 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5455,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2316 u61 61),Z6348,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3303 126),Z7189,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4914 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1695 65),Z5644,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u104 104),Z6632,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3524,(R (R Z7372 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3827,(R (R Z7583 u40 40) u104 104),(R Z87 u82 82)⟩,⟨Z980,(R Z5100 u84 84),Z980,Z980⟩,⟨Z1879,Z5840,Z1879,Z1879⟩,⟨(R Z2714 u84 84),(R Z6847 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4183 u84 84),(R Z7738 u28 28),(R u71 Z330 71)⟩,⟨Z1217,Z5240,Z1217,Z1217⟩,⟨(R (R u42 Z2162 42) u58 58),Z6124,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2955 121),(R Z6997 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4544,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5489,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6416,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3337,(R (R Z7243 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4936 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,(R Z5689 u117 117),Z1754,Z1754⟩,⟨Z2576,Z6704,Z2576,Z2576⟩,⟨Z3593,(R Z7424 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3873,Z7612,(R Z166 u12 12)⟩,⟨Z1077,(R Z5145 u84 84),Z1077,Z1077⟩,⟨Z1934,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1934,Z1934⟩,⟨(R u62 Z2781 62),(R (R Z6876 u40 40) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4244,(R Z7768 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5279,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6204,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z7062,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4648 u63 63) u127 127),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5591,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2406,Z6480,Z2406,Z2406⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z790 76),Z4988,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1789,Z5723,Z1789,Z1789⟩,⟨Z2635,(R Z6769 u28 28),Z2635,Z2635⟩,⟨Z3645,(R (R Z7479 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R (R Z7517 u40 40) u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R Z859 u82 82),(R Z5038 u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1826,(R Z5792 u117 117),Z1826,Z1826⟩,⟨Z2669,(R Z6804 u82 82),Z2669,Z2669⟩⟩,⟨⟨Z287,Z4094,(R Z7648 u28 28),Z287⟩,⟨(R u7 Z1139 7),(R Z5178 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6936 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z493,Z4427,(R (R Z7818 u40 40) u104 104),Z493⟩,⟨Z1373,Z5431,Z1373,Z1373⟩,⟨Z2276,Z6292,Z2276,Z2276⟩,⟨(R Z3123 u122 122),Z7139,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z678,(R Z4712 u117 117),Z678,Z678⟩,⟨(R Z1655 u94 94),Z5626,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2481,Z6572,Z2481,Z2481⟩,⟨Z3488,Z7347,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R (R (R Z7557 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨Z943,(R Z5062 u84 84),Z943,Z943⟩,⟨Z1860,(R (R Z5815 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2685,Z6826,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z317 7),(R Z4148 u84 84),Z7702,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5210,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z6056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2926 u118 118),(R Z6972 u28 28),(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R u76 Z577 76),Z4478,(R (R Z7848 u40 40) u104 104),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),Z5459,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2323,(R (R Z6364 u28 28) u82 82),Z2323,Z2323⟩,⟨(R Z3315 u127 127),(R Z7204 u82 82),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4919 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5650,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z7384,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R Z5119 u84 84),Z989,Z989⟩,⟨Z1895,Z5845,Z1895,Z1895⟩,⟨(R Z2718 u84 84),Z6852,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z334,Z4196,(R Z7750 u28 28),Z334⟩,⟨Z1228,Z5244,Z1228,Z1228⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R u121 Z2959 121),Z7014,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4590,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 Z1515 62),(R (R Z5493 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 (R u42 Z2367 42) 62),(R (R Z6432 u40 40) u104 104),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3352,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4958,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u106 106),(R Z5694 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2589,(R Z6721 u28 28),Z2589,Z2589⟩,⟨Z3610,(R Z7444 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z7617,Z194⟩,⟨Z1084,(R Z5160 u84 84),Z1084,Z1084⟩,⟨(R Z1950 u40 40),(R Z5863 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2789 62),Z6892,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4324,Z7779,(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2240,Z6220,Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z7069,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z647,(R (R Z4670 u63 63) u127 127),Z647,Z647⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨Z2431,Z6500,Z2431,Z2431⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩,⟨⟨Z800,Z4995,Z800,Z800⟩,⟨Z1794,Z5732,Z1794,Z1794⟩,⟨Z2643,(R (R Z6774 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3653,(R Z7490 u82 82),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R (R (R Z7496 u40 40) u82 82) u104 104),(R u1 Z7 1)⟩,⟨Z811,Z5010,Z811,Z811⟩,⟨Z1805,(R (R Z5737 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2649,(R Z6783 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),Z7628,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,(R Z5165 u84 84),Z1098,Z1098⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5869 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2828,Z6911,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),Z4344,(R (R Z7787 u40 40) u104 104),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5297 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u42 Z2245 42),(R Z6240 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7078,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4686,Z653,Z653⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5604 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2449,Z6520,Z2449,Z2449⟩,⟨Z3428,(R Z7314 u82 82),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7525 u28 28) u82 82),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5046 u63 63) u127 127),Z917,Z917⟩,⟨Z1834,(R Z5798 u117 117),Z1834,Z1834⟩,⟨Z2674,Z6809,Z2674,Z2674⟩⟩,⟨⟨Z294,Z4112,Z7667,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6008,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R (R Z6949 u28 28) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R Z518 u12 12),Z4444,(R (R Z7826 u40 40) u104 104),(R Z518 u12 12)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z6312 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),(R (R Z7163 u40 40) u104 104),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4726 u63 63) u127 127),Z689,Z689⟩,⟨(R u1 Z1672 1),Z5635,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,Z6596,Z2493,Z2493⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,Z7569,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1868,(R (R Z5827 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2697,Z6835,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R (R Z7723 u40 40) u104 104),(R u71 Z322 71)⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨(R u42 Z2141 42),(R (R Z6084 u40 40) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2940 57),Z6980,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4504,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u29 Z1450 29),Z5479,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2346,(R (R (R Z6384 u40 40) u82 82) u104 104),Z2346,Z2346⟩,⟨Z3321,Z7218,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4928,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u42 Z1726 42),(R (R Z5662 u63 63) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,(R (R (R Z7406 u40 40) u82 82) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7596 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u29 Z1041 29),(R Z5127 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1919,(R (R Z5851 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2735,(R (R Z6864 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4212,(R Z7756 u28 28),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5261,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2210,Z6176,Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7028 u40 40) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z598 76),Z4614,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u29 Z1555 29),Z5500,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨Z772,Z4979,Z772,Z772⟩,⟨Z1768,(R (R Z5701 u63 63) u127 127),Z1768,Z1768⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z6743 u40 40) u104 104),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3617,Z7454,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7501 u82 82),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z5029,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1815,(R Z5743 u117 117),Z1815,Z1815⟩,⟨Z2662,(R Z6793 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z247,Z4056,(R Z7633 u28 28),Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1975 u118 118),Z5956,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2838,(R Z6922 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4360,Z7796,(R (R Z461 u12 12) u26 26)⟩,⟨Z1360,(R Z5303 u117 117),Z1360,Z1360⟩,⟨(R u42 Z2253 42),(R Z6256 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3114,Z7112,Z3114,Z3114⟩⟩,⟨⟨Z657,(R Z4696 u117 117),Z657,Z657⟩,⟨Z1638,Z5617,Z1638,Z1638⟩,⟨(R Z2453 u127 127),(R Z6536 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3445,(R (R Z7327 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7535 u82 82),(R u65 Z31 65)⟩,⟨Z928,(R Z5051 u117 117),Z928,Z928⟩,⟨Z1846,(R Z5803 u117 117),Z1846,Z1846⟩,⟨Z2678,Z6816,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4120 u63 63) u127 127),(R (R Z7680 u40 40) u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5187 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R Z2900 u64 64),(R Z6957 u82 82),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4460,(R (R Z7833 u40 40) u104 104),(R u76 Z529 76)⟩,⟨Z1392,Z5451,Z1392,Z1392⟩,⟨Z2304,(R (R Z6332 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z7178 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4904 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1689 65),Z5640,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2503,Z6616,Z2503,Z2503⟩,⟨Z3519,Z7366,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨Z974,(R Z5096 u84 84),Z974,Z974⟩,⟨Z1874,(R (R Z5836 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2704,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z327 71),(R Z4178 u84 84),(R Z7735 u28 28),(R u71 Z327 71)⟩,⟨Z1207,Z5236,Z1207,Z1207⟩,⟨(R (R u42 Z2159 42) u58 58),Z6108,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z2947 57),(R Z6992 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4528,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u29 Z1464 29),Z5485,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6404,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3326,(R (R Z7233 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4932,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,(R (R Z5679 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2563,(R (R Z6688 u40 40) u104 104),Z2563,Z2563⟩,⟨Z3579,Z7417,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,Z7603,(R Z163 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5136 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R (R Z5856 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2774 62),Z6873,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4234,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5265,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2222,Z6192,Z2222,Z2222⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z606,Z4628,Z606,Z606⟩,⟨Z1585,(R (R Z5508 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,⟨Z3382,(R (R Z7283 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z780 u12 12),Z4984,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1777,Z5705,Z1777,Z1777⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3632,Z7466,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7511 u82 82),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z5035 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5750,Z1820,Z1820⟩,⟨Z2666,(R Z6800 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z269,Z4080,Z7641,Z269⟩,⟨(R u7 Z1132 7),(R Z5175 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5972,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2857,Z6931,Z2857,Z2857⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4421,(R (R Z7809 u40 40) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1365 u28 28),Z5310,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2273,Z6272,Z2273,Z2273⟩,⟨(R Z3119 u122 122),(R Z7131 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z664,(R (R Z4706 u63 63) u127 127),Z664,Z664⟩,⟨Z1652,Z5622,Z1652,Z1652⟩,⟨(R Z2477 u64 64),(R Z6556 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7549 u82 82),Z35⟩,⟨Z940,(R (R Z5056 u63 63) u127 127),Z940,Z940⟩,⟨Z1853,(R (R Z5810 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2682,Z6822,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z314 7),(R Z4138 u84 84),(R Z7695 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6044,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2911,(R (R Z6966 u40 40) u104 104),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4467 u63 63) u127 127),(R (R Z7843 u40 40) u104 104),(R u76 Z574 76)⟩,⟨(R u90 Z1424 90),Z5456,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),(R Z6352 u82 82),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3304 126),(R Z7192 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z705,(R Z4916 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R (R Z6636 u40 40) u104 104),Z2507,Z2507⟩,⟨Z3525,Z7375,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7584,Z88⟩,⟨Z982,(R (R (R Z5101 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨Z1885,(R (R Z5842 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2715 u84 84),Z6849,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4184 u84 84),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z331 71)⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z6999 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4546,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5490 u117 117),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 Z2362 62),Z6420,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4953,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R Z2581 u58 58),Z6708,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3595,Z7428,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3874,(R (R Z7613 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1079,(R Z5146 u84 84),Z1079,Z1079⟩,⟨Z1943,Z5860,Z1943,Z1943⟩,⟨(R u62 Z2783 62),(R (R Z6877 u40 40) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z387,Z4248,(R (R Z7771 u40 40) u104 104),Z387⟩,⟨(R u121 Z1277 121),(R Z5281 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6208,Z2237,Z2237⟩,⟨(R u121 Z3046 121),(R (R Z7063 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4656,Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),Z5595,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2425 u63 63),Z6484,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3388,Z7295,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z791 76),Z4989,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,Z5725,Z1790,Z1790⟩,⟨Z2637,Z6771,Z2637,Z2637⟩,⟨Z3647,(R (R Z7480 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7518 u82 82),(R u65 Z23 65)⟩,⟨Z877,Z5039,Z877,Z877⟩,⟨Z1827,Z5794,Z1827,Z1827⟩,⟨Z2670,(R Z6805 u82 82),Z2670,Z2670⟩⟩,⟨⟨Z290,Z4096,(R Z7649 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u117 117),Z6937,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z509,Z4428,Z7820,Z509⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨(R u76 Z2277 76),(R Z6296 u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7143,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z679,(R Z4716 u117 117),Z679,Z679⟩,⟨(R Z1656 u94 94),Z5627,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2484,Z6576,Z2484,Z2484⟩,⟨Z3489,(R Z7353 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R (R (R Z7559 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨Z958,(R Z5064 u84 84),Z958,Z958⟩,⟨Z1864,(R (R Z5816 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2686,Z6828,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z318 71),(R Z4154 u84 84),(R (R Z7707 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1182,Z5211,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6060,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2927 u104 104) u118 118),Z6973,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z578 76),Z4484,Z7852,(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5461,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2336,(R Z6368 u82 82),Z2336,Z2336⟩,⟨Z3317,(R (R Z7205 u28 28) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R (R Z5651 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2521 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z7394,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5120 u84 84),Z1023,Z1023⟩,⟨Z1897,(R (R Z5846 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2722,Z6854,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z335 7),Z4201,(R Z7751 u28 28),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5245,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2202,(R (R Z6152 u40 40) u104 104),Z2202,Z2202⟩,⟨(R u121 Z2960 121),Z7016,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4594,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 Z1516 62),(R Z5495 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2368 62),Z6436,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3353,(R Z7253 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4959,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),Z5695,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6725,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3613,(R Z7446 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R (R Z7618 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R (R Z5161 u84 84) u117 117),Z1086,Z1086⟩,⟨Z1955,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1955,Z1955⟩,⟨(R u62 Z2790 62),Z6895,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4328,Z7780,(R u1 Z405 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5291 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨(R u121 Z3059 121),(R Z7072 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4672 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1608,Z5600,Z1608,Z1608⟩,⟨Z2432,Z6504,Z2432,Z2432⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5001 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1796,Z5733,Z1796,Z1796⟩,⟨Z2644,Z6776,Z2644,Z2644⟩,⟨Z3656,(R (R Z7491 u28 28) u82 82),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32983 ok32983)
