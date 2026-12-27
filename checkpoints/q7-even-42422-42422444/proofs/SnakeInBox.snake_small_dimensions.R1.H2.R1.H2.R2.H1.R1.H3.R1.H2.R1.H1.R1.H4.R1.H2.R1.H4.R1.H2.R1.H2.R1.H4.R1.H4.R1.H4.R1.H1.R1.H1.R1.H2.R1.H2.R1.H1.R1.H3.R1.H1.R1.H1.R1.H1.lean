import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31531 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064618512438) (lf 7305793446681575456800) (lf 155653)) (node (lf 15369281669) (lf 7896071240443822080028) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147495) (lf 5903651732698609958920) (lf 8121147495) (lf 8121147495))) (node (node (lf 109960357789828) (lf 1053965467167572064) (lf 909835988728627270) (lf 109960357789828)) (node (lf 62126769446953) (lf 837769590141796392) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167513) (lf 1026926274868314176) (lf 5839167513) (lf 5839167513)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 10182981044251920580612) (lf 837769590141796376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 1053965465221333032) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 9150666034429723279432) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 6272613642368306118676) (lf 3277145) (lf 3277145))) (node (node (lf 121506840682637) (lf 1035945568885194776) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151012419) (lf 1117012565899018330) (lf 56630151012419) (lf 56630151012419)) (node (lf 1117024664621449416) (lf 9150639022727563657306) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 11543830552) (lf 909828289865531414) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 1204363) (lf 918839886160166976) (lf 7305703376888051138596) (lf 1204363)) (node (lf 26940786647049) (lf 9150485866255372320796) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 8043699252721969889338) (lf 53331750412365) (lf 53331750412365)) (node (lf 892989) (lf 6125057697579801018376) (lf 892989) (lf 892989))) (node (node (lf 112711552835717) (lf 1080992562758418538) (lf 1044949476047454278) (lf 112711552835717)) (node (lf 1466531) (lf 1008908577555300392) (lf 1466531) (lf 1466531)) (node (lf 8120770585) (lf 8855473088855513284672) (lf 8120770585) (lf 8120770585)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411))) (node (node (lf 118209782145171) (lf 963872580610506776) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288670369) (lf 1053942379906416694) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 8855446073854818779212) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 7453250299084138692628) (lf 3539301) (lf 3539301))) (node (node (lf 1319071) (lf 1080989262411497496) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 8264979114614571089974) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 9150666050922397696102) (lf 7315693645) (lf 7315693645)) (node (lf 125353386082328) (lf 828750302701420570) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 4630814725) (lf 981894679258415176) (lf 7305703377987562766374) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1116978477548601372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353737) (lf 8634058113476532584506) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211529) (lf 7453250292487068925960) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 1035913683047514136) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 981894675969933352) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 1026930672914825288) (lf 6241869901) (lf 6241869901)) (node (lf 3506491) (lf 7453277316283856453644) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 1053947873035026456) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1035933478955040832) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 1080981565829988436) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3482023) (lf 5903651740395191353366) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 1026906483658653724) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 918834385179476022) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 1116978478823964700) (lf 909811792090742810) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 131950455947348) (lf 909828291207708714) (lf 581639)) (node (lf 3288719403) (lf 9150620974244193681436) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 900825484228100160) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7674737322161552801800) (lf 3195157) (lf 3195157))) (node (node (lf 5570256915) (lf 128649974317080) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 125351037141032) (lf 16711688377) (lf 16711688377)) (node (lf 1843419) (lf 8855419050058031251528) (lf 1843419) (lf 1843419)) (node (lf 3211591) (lf 6493929535256949604372) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 1026932871938015256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 1117004869317623884) (lf 125907571876035) (lf 125907571876035)) (node (lf 15503777959) (lf 1117021358502264916) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 1044923084546768918) (lf 3219847) (lf 3219847))) (node (node (lf 15235080355) (lf 819740899725983772) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173263995018) (lf 8412724203990356328502) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132506789224625) (lf 7231790284410349322248) (lf 132506789224625) (lf 132506789224625)) (node (lf 136348502523944) (lf 7231871362397781671968) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 548875) (lf 1026920779927552054) (lf 1044943975939096608) (lf 548875)) (node (lf 88858040197222780681601030) (lf 8486367050803601473564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 9150449853951027707962) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 693629113566707720) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 1117015862219309152) (lf 891820483057057854) (lf 352267)) (node (lf 106114751783085) (lf 981884780365135912) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885321) (lf 8043744292016778559552) (lf 8120885321) (lf 8120885321)) (node (lf 3227941) (lf 5903633720499123699724) (lf 3227941) (lf 3227941))) (node (node (lf 85771907383428) (lf 100061195714584) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211743) (lf 1080989262411497512) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1026932871938080844) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 7231844334202947633172) (lf 3440987) (lf 3440987))) (node (node (lf 990879889489084556) (lf 1008926169741606936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821732469624815622) (lf 1117015864433901664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288167125515646877738) (lf 8855464099248444571744) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 102263641554968) (lf 7453367393773962166294) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 1597587) (lf 1026926277217255488) (lf 909828290805055524) (lf 1597587)) (node (lf 1333091880732491784) (lf 8265060165114212745244) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62128917192783) (lf 9150503897146556252218) (lf 62128917192783) (lf 62128917192783)) (node (lf 1933532) (lf 7305649318299359805448) (lf 1933532) (lf 1933532))) (node (node (lf 918828891447050372) (lf 85764591550488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 1116994970222805032) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 918844280784126024) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 6272613637970259607564) (lf 3309867) (lf 3309867))) (node (node (lf 963870386419851398) (lf 1035930175722176536) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 900822191598796858) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 8855464088253328293964) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457383) (lf 1044931880505704468) (lf 3457383) (lf 3457383))) (node (node (lf 1318945) (lf 1117019159478976536) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 864791189650931766) (lf 5436416069) (lf 5436416069)) (node (lf 15906726061) (lf 909809595953266710) (lf 15906726061) (lf 15906726061)) (node (lf 136348502523928) (lf 7453205266386399789082) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221568645) (lf 1053952273296474184) (lf 909828290939273254) (lf 13221568645)) (node (lf 97318390292621) (lf 8855401011470265925660) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430984) (lf 8486511182484352008250) (lf 131956429430984) (lf 131956429430984)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 11543052312) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1053952271081603112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 1117002666804412488) (lf 6510321693) (lf 6510321693)) (node (lf 3277119) (lf 7305793435686459179020) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 109956800512024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 109962706190408) (lf 1613893) (lf 1613893)) (node (lf 1612353544697692230) (lf 1080983764853276756) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3391859) (lf 693636810148102166) (lf 3391859) (lf 3391859))) (node (node (lf 123158188531870) (lf 837764099160358940) (lf 123158188531870) (lf 123158188531870)) (node (lf 1044945627757707400) (lf 9150503894947532996662) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 6493884492663606050824) (lf 1974385) (lf 1974385)) (node (lf 102263641554984) (lf 7674737332057157451802) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 1630343) (lf 1008923973335646294) (lf 7674737340853250474026) (lf 1630343)) (node (lf 4228243499) (lf 102266124582952) (lf 4228243499) (lf 4228243499)) (node (lf 6241820741) (lf 8412616123096857378880) (lf 6241820741) (lf 6241820741)) (node (lf 3211543) (lf 1044949471886704648) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 102266124582936) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 136347495596072) (lf 33539064422427) (lf 33539064422427)) (node (lf 14698602655) (lf 8634085142770878251080) (lf 14698602655) (lf 14698602655)) (node (lf 3342663) (lf 1044917586854330388) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 1117004865827602456) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 125355869110356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 8855446079352376918102) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441021) (lf 6494001593950499291158) (lf 3441021) (lf 3441021))) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 8486529194683838267446) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 1044916486537379848) (lf 1007715) (lf 1007715)) (node (lf 105564660129856) (lf 1044926383752790048) (lf 105564660129856) (lf 105564660129856))))) (node (node (node (node (lf 1106053) (lf 1116992772206690358) (lf 7231871364596804927524) (lf 1106053)) (node (lf 127005875364007) (lf 900805693018800156) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 8043681238323460374586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040040) (lf 6125039683181291503624) (lf 2040040) (lf 2040040))) (node (node (lf 1400971) (lf 1080989264223535204) (lf 936857579513495614) (lf 1400971)) (node (lf 131953275027628) (lf 1080963973643681832) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120967253) (lf 9150566950839874437184) (lf 8120967253) (lf 8120967253)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 47832447000599) (lf 1035927976698888216) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732417495893667069982) (lf 1117024657037197352) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 1117004865827668044) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 1044923084412551188) (lf 3408225) (lf 3408225))) (node (node (lf 2214846491) (lf 1117012562409111576) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1080990365949755494) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772246187) (lf 9150639026026098540640) (lf 15772246187) (lf 15772246187)) (node (lf 109960223064088) (lf 1044943975268007958) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 7453367401470543560740) (lf 872488965)) (node (lf 10994736881380318601226) (lf 8855355975473992138780) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 62128917192777) (lf 1026922976333430842) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 864776894657298456) (lf 253969) (lf 253969)) (node (lf 12416606357) (lf 1008911876090232872) (lf 12416606357) (lf 12416606357)) (node (lf 104576584816600607743361050) (lf 8412634141893413404744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359031) (lf 7305631306099873546252) (lf 3359031) (lf 3359031))) (node (node (lf 1677910037) (lf 900825483422728216) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 1035930180420157498) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681061) (lf 8855491109851092566092) (lf 130307497681061) (lf 130307497681061)) (node (lf 3441003) (lf 7453367392674450538516) (lf 3441003) (lf 3441003))) (node (node (lf 35736342700049) (lf 94568469299228) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455614661) (lf 9150449851752004452406) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 909818392448942118) (lf 15906676941) (lf 15906676941)) (node (lf 837755301926486044) (lf 7453223280784909303834) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074183301) (lf 1026932874555457612) (lf 7674728331454972461094) (lf 11074183301)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 8855464078357723643962) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 891813890416492552) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 109955994943512) (lf 5435957257) (lf 5435957257)) (node (lf 101167352135846) (lf 1008918473160097832) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101305051) (lf 8486466154184659615816) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 1044943974596919308) (lf 3408193) (lf 3408193))) (node (node (lf 102815008792731) (lf 1026930672914726936) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042021443) (lf 1053952275511066696) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257891) (lf 1053965465221333076) (lf 15638257891) (lf 15638257891)) (node (lf 3252619) (lf 6051252714582900473878) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 1035922482765021212) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1053942375477051446) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792527724592) (lf 5534689829625983565832) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 112159246352424) (lf 6125057710773940551712) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 79790579942186610048679940) (lf 1080981567642140758) (lf 127555698294832) (lf 79790579942186610048679940)) (node (lf 1450159) (lf 11543412776) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 918839882737614912) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 6051198665889813790732) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 11543412760) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 1053959967663112232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8634103157169387765832) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 6272586620770541846548) (lf 3178833) (lf 3178833))) (node (node (lf 85837127663781805736230924) (lf 125351037141016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649892996) (lf 136350985551956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803301) (lf 9150621006130030886998) (lf 136905372803301) (lf 136905372803301)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707))) (node (node (lf 10773348921001831055364) (lf 8043618171436002656284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 9150620988537844842550) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 6124994647185017716744) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 123156846141536) (lf 7305703374689027883040) (lf 123156846141536) (lf 123156846141536))))) (node (node (node (node (lf 1597573) (lf 1053944576715079738) (lf 1044926384021225508) (lf 1597573)) (node (lf 1035927981531652230) (lf 8412616103305648078876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 8633977048683239768122) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 7305631303900850290696) (lf 1007707) (lf 1007707))) (node (node (lf 81000833945388945089052676) (lf 1080990363735162982) (lf 127557308121150) (lf 81000833945388945089052676)) (node (lf 3959840803) (lf 918836583665713192) (lf 3959840803) (lf 3959840803)) (node (lf 8120868889) (lf 9150593972437638709312) (lf 8120868889) (lf 8120868889)) (node (lf 3408169) (lf 6272586616372495335436) (lf 3408169) (lf 3408169))) (node (node (lf 84023517546408279848181766) (lf 864793387331960856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356162593) (lf 100067101540406) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 9150566957436944203852) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 6494001592850987663380) (lf 3391845) (lf 3391845))) (node (node (lf 4228112411) (lf 1080987063388209176) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575395639430) (lf 1117024660526923888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742821) (lf 8855491123045232099428) (lf 7315742821) (lf 7315742821)) (node (lf 117656804573208) (lf 6051252716781923729434) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 1409392645) (lf 918844284475113544) (lf 1044946175230820388) (lf 1409392645)) (node (lf 129204227498147) (lf 1008892084881096732) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901350691461164236816) (lf 9150548933142830039098) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 963856087935844376) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 1080969471201902632) (lf 12349489300) (lf 12349489300)) (node (lf 990912328639266970) (lf 9150503904843137646664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359035) (lf 7305658327697637818380) (lf 3359035) (lf 3359035))) (node (node (lf 18143619751945) (lf 981890277923356696) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 900825490133680192) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1008923970718318676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375473) (lf 1044943975133790228) (lf 3375473) (lf 3375473))) (node (node (lf 87046201075363972919820304) (lf 900805692213231644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175161575) (lf 127555160989744) (lf 16175161575) (lf 16175161575)) (node (lf 85770967351324) (lf 1044926383350136858) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 1105927) (lf 117656804573268) (lf 7674755353052736733222) (lf 1105927)) (node (lf 1062946280693907596) (lf 9150593952646429409308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 8855491099955487916090) (lf 14698602707) (lf 14698602707)) (node (lf 3260687) (lf 7305793433487435923464) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 119852807553048) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 1117004865827602472) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101304989) (lf 8265123239698251857992) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1117002666804314136) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 963882481986748492) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 1117018059967332436) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 7231844335302459260950) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 6863008536317934354460) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 8486466144289054965814) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174948529) (lf 6124985639985762959368) (lf 16174948529) (lf 16174948529)) (node (lf 123154362794024) (lf 7453223284083444187168) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 79791760605869320014209030) (lf 1117012563415990362) (lf 7453376415266868084784) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 125355869110312) (lf 1450033) (lf 1450033)) (node (lf 118211594469526) (lf 9150503900445091135552) (lf 118211594469526) (lf 118211594469526)) (node (lf 3277083) (lf 828743704692031500) (lf 3277083) (lf 3277083))) (node (node (lf 15944596496403) (lf 126455380754456) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550750362) (lf 1080983764853276712) (lf 12550750362) (lf 12550750362)) (node (lf 15101304993) (lf 8855473093253559795784) (lf 15101304993) (lf 15101304993)) (node (lf 3375445) (lf 7453178241490100633620) (lf 3375445) (lf 3375445))) (node (node (lf 121506572230805) (lf 136347495596056) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 1080981569856733270) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063176) (lf 9150593986731289870426) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 85770966892568) (lf 7305703369191469744150) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 15369281699) (lf 9150422815860589019164) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323595) (lf 7527136375461634375738) (lf 130306155323595) (lf 130306155323595)) (node (lf 15168323762) (lf 7305586267904576503816) (lf 15168323762) (lf 15168323762)) (node (lf 136350985707640) (lf 909828290536620064) (lf 136350985707640) (lf 136350985707640)))))) (node (node (node (node (node (lf 286725) (lf 100064886947894) (lf 7674728328156437577760) (lf 286725)) (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 8412580091001303466042) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 6051225685288554807304) (lf 8121147479) (lf 8121147479))) (node (node (lf 13422895238) (lf 1053965467436007520) (lf 936857586492899398) (lf 13422895238)) (node (lf 62125695639569) (lf 918834384642424872) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510272585) (lf 1035933474257272896) (lf 6510272585) (lf 6510272585)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 10182981046451145187332) (lf 864791188308672536) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362575901) (lf 1080987063388209192) (lf 4362575901) (lf 4362575901)) (node (lf 6913040483) (lf 963882476215369804) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 6493974571253223391252) (lf 3342681) (lf 3342681))) (node (node (lf 121506572181645) (lf 1053959967663112216) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 1035951071141085280) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 9150666044325327929434) (lf 1925227) (lf 1925227)) (node (lf 11543863320) (lf 127555698081814) (lf 11543863320) (lf 11543863320)))) (node (node (node (lf 1335435) (lf 105562176651328) (lf 7453277329477995986980) (lf 1335435)) (node (lf 1333091880732508196) (lf 918820091528314908) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62127843434573) (lf 8265060181606887161914) (lf 62127843434573) (lf 62127843434573)) (node (lf 761917) (lf 6493992579054663139336) (lf 761917) (lf 761917))) (node (node (lf 112711552966797) (lf 1117021359777448042) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466515) (lf 1035930175722176552) (lf 1466515) (lf 1466515)) (node (lf 12691792315561036808216) (lf 9150620994035402981440) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195179) (lf 7674539165976971395084) (lf 3195179) (lf 3195179))) (node (node (lf 819742003734659206) (lf 981886979388424216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953518256) (lf 1080963977670688822) (lf 12953518256) (lf 12953518256)) (node (lf 13134604257418382426180) (lf 9150593979034708475980) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359079) (lf 7305703368091958116372) (lf 3359079) (lf 3359079))) (node (node (lf 10671579287) (lf 1117018059967332376) (lf 10671579287) (lf 10671579287)) (node (lf 5436416071) (lf 8855274924974350483510) (lf 5436416071) (lf 5436416071)) (node (lf 16175177963) (lf 9150666053121420951658) (lf 16175177963) (lf 16175177963)) (node (lf 126452897726488) (lf 720660606935629850) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 9463472261) (lf 1008916276754251848) (lf 7453277330577507614758) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 8043744272225569259548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123159329734856) (lf 8855419042361449857082) (lf 123159329734856) (lf 123159329734856)) (node (lf 3227913) (lf 828759097586614280) (lf 3227913) (lf 3227913))) (node (node (lf 95668115947654) (lf 1053928081825431576) (lf 95668115947654) (lf 95668115947654)) (node (lf 11437260579116744491030) (lf 1008916274136809512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241869853) (lf 1035937872303784008) (lf 6241869853) (lf 6241869853)) (node (lf 3522875) (lf 7674638245168773726220) (lf 3522875) (lf 3522875))) (node (node (lf 32437673631771) (lf 1080969471201902616) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 1080969475228827712) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 1117010363385823316) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506545) (lf 6051225692985136201750) (lf 3506545) (lf 3506545))) (node (node (lf 105563922088092) (lf 1080949679992406044) (lf 105563922088092) (lf 105563922088092)) (node (lf 128107132035209) (lf 8265060179407863906358) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925295) (lf 5682227753418909384712) (lf 1925295) (lf 1925295)) (node (lf 11543830568) (lf 936833390257618970) (lf 11543830568) (lf 11543830568)))) (node (node (node (lf 1122439) (lf 131950724382804) (lf 909820588183765034) (lf 1122439)) (node (lf 3288719399) (lf 9150638988642703196188) (lf 3288719399) (lf 3288719399)) (node (lf 981902380672499858) (lf 7896107289032050409536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227925) (lf 1044943974328483848) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 131948911853592) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 126450682986536) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843415) (lf 9150566955237920948296) (lf 1843415) (lf 1843415)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539877081226) (lf 1035940071326973976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 117659287601236) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 1117024657037197396) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375485) (lf 6125057705276382412822) (lf 3375485) (lf 3375485))) (node (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 8486511180285328752694) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1085497268139327664) (lf 7305577260705321746440) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 136348770959400) (lf 7305658338692754096160) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 286739) (lf 1035927979182309430) (lf 7674755349754201849888) (lf 286739)) (node (lf 88859811084653856798556166) (lf 8855301932278463594524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 7527172404258653405242) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 7305604282303086018568) (lf 7986667575) (lf 7986667575))) (node (node (lf 614411) (lf 1035953267949748324) (lf 909834881834975294) (lf 614411)) (node (lf 132503030849709) (lf 1008906378532012072) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839069209) (lf 9150548936441364922432) (lf 5839069209) (lf 5839069209)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 963870381587218456) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 1117018059967332392) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024067) (lf 1035940071327039564) (lf 6913024067) (lf 6913024067)) (node (lf 3473755) (lf 7305631310497920057364) (lf 3473755) (lf 3473755))) (node (node (lf 990878240020267148) (lf 1026940568519524376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118210990497987) (lf 1053967668673855588) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906726059) (lf 9150612004428334268512) (lf 15906726059) (lf 15906726059)) (node (lf 102263909990424) (lf 7674728322658879438870) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 127555698196516) (lf 1597603)) (node (lf 1400875) (lf 8412634117704157593628) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 963872580610719802) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 7453223270889304653832) (lf 3162371) (lf 3162371))) (node (node (lf 918828892453707914) (lf 94568469200920) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12550824099) (lf 918839882200645672) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374922) (lf 7896125307828606435400) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178801) (lf 6493974566855176880140) (lf 3178801) (lf 3178801))) (node (node (lf 7896026205551422750854) (lf 1053944574500093976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 102266124795962) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132963) (lf 9150611993433217990732) (lf 130307766132963) (lf 130307766132963)) (node (lf 3539303) (lf 909828289731313684) (lf 3539303) (lf 3539303))) (node (node (lf 35736342732825) (lf 1080992560946429976) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 747685507328426016) (lf 16175177957) (lf 16175177957)) (node (lf 136348770959384) (lf 7674566195271317061658) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 10000375941) (lf 1080973870792310856) (lf 127555698212902) (lf 10000375941)) (node (lf 130303739125925) (lf 9150548916650155622428) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653896) (lf 8634085135074296856634) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3195149) (lf 7453277314084833198088) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 100059182333976) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 1117002666804314152) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820749) (lf 8043744296414825070664) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 7453367388276404027404) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 963880277192015896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 963880282963492936) (lf 42336097181763) (lf 42336097181763)) (node (lf 1612353544697692198) (lf 1117012562409111636) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3424627) (lf 7305604289999667413014) (lf 3424627) (lf 3424627))) (node (node (lf 123158188531868) (lf 864785696924631068) (lf 123158188531868) (lf 123158188531868)) (node (lf 1044949476249747592) (lf 963870381587464246) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202317723697232) (lf 7231754255613330292744) (lf 202317723697232) (lf 202317723697232)) (node (lf 102263909990440) (lf 7674755346455666966554) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1122313) (lf 1026938371845161046) (lf 7674755355251759988778) (lf 1122313)) (node (lf 4228243495) (lf 105564659515432) (lf 4228243495) (lf 4228243495)) (node (lf 6241820693) (lf 8486403099391829803072) (lf 6241820693) (lf 6241820693)) (node (lf 3227927) (lf 5534689831825006821388) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 105564659515416) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 981902372551442472) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794207) (lf 8855446071655795523656) (lf 1794207) (lf 1794207)) (node (lf 3195211) (lf 5903651739295679725588) (lf 3195211) (lf 3195211))) (node (node (lf 15944730714125) (lf 117653516222488) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 126455380754516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 9150593984532266614870) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473789) (lf 7231871356900223533078) (lf 3473789) (lf 3473789))) (node (node (lf 55528088969251) (lf 7527109337371195686940) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921869) (lf 8855464076158700388406) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 5682272789415183171592) (lf 1007699) (lf 1007699)) (node (lf 109962706608200) (lf 7305676353091263610912) (lf 109962706608200) (lf 109962706608200))))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 7305658340891777351716) (lf 1138821)) (node (lf 819750800901554310) (lf 7896107269240841109532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 8265042167208377647162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712007864) (lf 6493974564656153624584) (lf 16712007864) (lf 16712007864))) (node (node (lf 1663115) (lf 1117018060974129252) (lf 127556636950590) (lf 1663115)) (node (lf 131954281685166) (lf 1116992771199516712) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510256153) (lf 8412724209487914467392) (lf 6510256153) (lf 6510256153)) (node (lf 3309863) (lf 7674521151578461880332) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 1053942375476805656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 837769597792239670) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 9150548943038434689100) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 6125057704176870785044) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 1026943867054456856) (lf 2214846487) (lf 2214846487)) (node (lf 963880284776317062) (lf 1117019162968784998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1062978719843958954) (lf 9150666047623862812768) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 112159246352408) (lf 7674755344256643710998) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 7453376408669798318116) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192721) (lf 1080966172667183162) (lf 62128917192721) (lf 62128917192721)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 900805692213133336) (lf 385041) (lf 385041)) (node (lf 12013838485) (lf 1026926274868150312) (lf 12013838485) (lf 12013838485)) (node (lf 14832853147) (lf 8486421118188385828936) (lf 14832853147) (lf 14832853147)) (node (lf 3408183) (lf 7453205258689818394636) (lf 3408183) (lf 3408183))) (node (node (lf 18143619768329) (lf 918839882200645656) (lf 18143619768329) (lf 18143619768329)) (node (lf 97322144410151951708749891) (lf 1053944578929672250) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 125909316706469) (lf 9150639015030982262860) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 7674728321559367811092) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293657) (lf 819740897712603164) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 127554489901094) (lf 15906676909) (lf 15906676909)) (node (lf 900805696441352220) (lf 7305658335394219212826) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221666949) (lf 1053954472319729740) (lf 7453376409769309945894) (lf 13221666949)) (node (lf 130303739076749) (lf 8412724189696705167388) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 9150611983537613340730) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 909828288926007304) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 112155286634520) (lf 3288604689) (lf 3288604689)) (node (lf 101167352135830) (lf 1026932871938015272) (lf 101167352135830) (lf 101167352135830)) (node (lf 14832853197) (lf 8634040106774604464200) (lf 14832853197) (lf 14832853197)) (node (lf 3440961) (lf 7674755338759085572108) (lf 3440961) (lf 3440961))) (node (node (lf 102814874558611) (lf 1035937872303685656) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1080973873275338824) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 1080987063388209236) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375481) (lf 6125039690877872898070) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 1053936881274535964) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1080963973643927606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177961) (lf 5682263782215928414216) (lf 16175177961) (lf 16175177961)) (node (lf 9060384808) (lf 6493992592248802672672) (lf 9060384808) (lf 9060384808)))) (node (node (node (lf 79791760533807327459983364) (lf 1117010364392734806) (lf 891809487940730928) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 117659287601192) (lf 11745452199) (lf 11745452199)) (node (lf 5839052823) (lf 8265060184905422045248) (lf 5839052823) (lf 5839052823)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 117659287601176) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1080981565829988392) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510223393) (lf 8855464086054305038408) (lf 6510223393) (lf 6510223393)) (node (lf 3211601) (lf 693635710636474388) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397525) (lf 126450682986520) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1008923975818674262) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 9150639020528540401750) (lf 132506789388489) (lf 132506789388489)) (node (lf 85770966892555) (lf 7453250300183650320406) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 10773348921001831055364) (lf 8264979100320919928860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114947084) (lf 9150639002936354357302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795)) (node (lf 128654404313194) (lf 7453277327278972731424) (lf 128654404313194) (lf 128654404313194))))) (node (node (node (node (lf 1204359) (lf 1080966174479351866) (lf 7453250307880231714852) (lf 1204359)) (node (lf 26940786663461) (lf 8486403079600620503068) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 8855337977568157040698) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 7453205256490795139080) (lf 1007675) (lf 1007675))) (node (node (lf 9887797105876965343236) (lf 1117019160485757030) (lf 7674737355146901635140) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 102260219002920) (lf 3959840787) (lf 3959840787)) (node (lf 8120967241) (lf 8486529200181396406336) (lf 8120967241) (lf 8120967241)) (node (lf 3424553) (lf 693631312589963276) (lf 3424553) (lf 3424553))) (node (node (lf 84023517546408279781031942) (lf 900822184887795736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 963870387358842934) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15772442819) (lf 8412724216084984234060) (lf 15772442819) (lf 15772442819)) (node (lf 3424613) (lf 7305658332095684329492) (lf 3424613) (lf 3424613))) (node (node (lf 4228112407) (lf 1117015860944044056) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7084387493895012302902) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 9150639028225121796196) (lf 7315742797) (lf 7315742797)) (node (lf 119855827861528) (lf 6125039693076896153626) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 2483134469) (lf 109960223162440) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 129205167038635) (lf 1035913683047972892) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556937) (lf 8265123232001670463546) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 7674593206973476683784) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 981870486713761816) (lf 1433739) (lf 1433739)) (node (lf 11946721428) (lf 1116998268757737512) (lf 11946721428) (lf 11946721428)) (node (lf 1810525) (lf 963880277192114248) (lf 1810525) (lf 1810525)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803))) (node (node (lf 2214797333) (lf 1008911876090232856) (lf 2214797333) (lf 2214797333)) (node (lf 15235326147) (lf 105564659679296) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1026938369496236116) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408241) (lf 7674755343157132083220) (lf 3408241) (lf 3408241))) (node (node (lf 87046201075363972919787536) (lf 918820090991149084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128106595147913) (lf 8412616117599299239990) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974507) (lf 15570763893) (lf 1974507) (lf 1974507)) (node (lf 1026906486276390940) (lf 7453250302382673575962) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 73735) (lf 123154362794068) (lf 1044946175365038118) (lf 73735)) (node (lf 1062944631225090188) (lf 8486529180390187106332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 9150639005135377612858) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 7453367386077380771848) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 123151745089560) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 117653516222504) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 8412697192288196706376) (lf 14832738461) (lf 14832738461)) (node (lf 3457347) (lf 5903633724897170210836) (lf 3457347) (lf 3457347))) (node (node (lf 6862900449933387776138) (lf 112155823800344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505150469) (lf 1008918478260535372) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108608413863) (lf 1080990361923141716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473785) (lf 7305631311597431685142) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 7084369465202851627036) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 8634040096878999814198) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057856721) (lf 6493920521460625080328) (lf 132507057856721) (lf 132507057856721)) (node (lf 125353654517800) (lf 1044925284241145888) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 9195012228) (lf 1117012563684425818) (lf 7674737344151785357360) (lf 9195012228)) (node (lf 35737416622121) (lf 126455380754472) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 963875879145603136) (lf 6510272597) (lf 6510272597)) (node (lf 3293467) (lf 666609714825691148) (lf 3293467) (lf 3293467))) (node (node (lf 46731190542357) (lf 128654404042776) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 1117012562409111592) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101206689) (lf 9150620998433449492552) (lf 15101206689) (lf 15101206689)) (node (lf 3391829) (lf 7674539170375017906196) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230797) (lf 981902372551442456) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 1117010366875762774) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117024664621465828) (lf 9150612001129799385178) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 85771235328024) (lf 7453277321781414592534) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 11611185285) (lf 7379562406379015110684) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 864793388674187322) (lf 121509793849541) (lf 121509793849541)) (node (lf 991349) (lf 7453160220494521352200) (lf 991349) (lf 991349)) (node (lf 837769595577647158) (lf 127555698163744) (lf 837769595577647158) (lf 837769595577647158)))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 7453376406470775062560) (lf 548869)) (node (lf 30239321546787) (lf 8265006121918684200988) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301325) (lf 8486367067296275890234) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 6125012661583527231496) (lf 8121147447) (lf 8121147447))) (node (node (lf 106507) (lf 1080987064931844192) (lf 127556637884486) (lf 106507)) (node (lf 11215908654132681310224) (lf 100061195714600) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967255) (lf 1080969471202066496) (lf 8120967255) (lf 8120967255)) (node (lf 3277089) (lf 1044916486805815308) (lf 3277089) (lf 3277089))) (node (node (lf 10537312403) (lf 900819985864507416) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 1117015860944044072) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 981896874993287244) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 828750302298767380) (lf 3359067) (lf 3359067))) (node (node (lf 720662262378037388) (lf 1080981565829988376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 1053965469650600032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992207901063921738) (lf 8486529217773582450784) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 100064618266648) (lf 909809593067487254) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1597579) (lf 963875882433953856) (lf 7674638258362913259556) (lf 1597579)) (node (lf 1333088032240467976) (lf 7896125283639350624284) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750412361) (lf 8412634134196832010298) (lf 53331750412361) (lf 53331750412361)) (node (lf 14020074998952721350716) (lf 828752500516749320) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 774704907278172292) (lf 1117024658043895920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550856883) (lf 1053944574500093992) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449786056728) (lf 9150639008433912496192) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3244331) (lf 6051252709085342334988) (lf 3244331) (lf 3244331))) (node (node (lf 963857191810515078) (lf 1008908577555300376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953518240) (lf 1116992774689718326) (lf 12953518240) (lf 12953518240)) (node (lf 13134604257418382426148) (lf 8486529206778466173004) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408231) (lf 7453277320681902964756) (lf 3408231) (lf 3408231))) (node (node (lf 1302683) (lf 1053968763756265496) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 9150422830154240180278) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 792708309060026376) (lf 15906726117) (lf 15906726117)) (node (lf 128651921014808) (lf 7231844337501482516506) (lf 128651921014808) (lf 128651921014808)))) (node (node (node (lf 10000343173) (lf 1026930675532202056) (lf 7674638259462424887334) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 8265105201110486532124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955422757064) (lf 9150566947541339553850) (lf 131955422757064) (lf 131955422757064)) (node (lf 3260681) (lf 792708305369038856) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 1080949679992307736) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1026930672914726952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 1053952271081701448) (lf 6510321749) (lf 6510321749)) (node (lf 3211583) (lf 909828289194442764) (lf 3211583) (lf 3211583))) (node (node (lf 50031738724379) (lf 1116998268757737496) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1116998272247857216) (lf 15235375299) (lf 15235375299)) (node (lf 1062977070777794724) (lf 1008926169741606996) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539313) (lf 6125012669280108625942) (lf 3539313) (lf 3539313))) (node (node (lf 123156108132508) (lf 1116978477548240924) (lf 123156108132508) (lf 123156108132508)) (node (lf 936859236700815496) (lf 8412634131997808754742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892527) (lf 5903588682303826657288) (lf 1892527) (lf 1892527)) (node (lf 11543863336) (lf 1044942876024799258) (lf 11543863336) (lf 11543863336)))) (node (node (node (lf 1237127) (lf 136348502523988) (lf 1044942877098541098) (lf 1237127)) (node (lf 4228259887) (lf 9150666010240467468316) (lf 4228259887) (lf 4228259887)) (node (lf 5704933445) (lf 8043681241621995257920) (lf 5704933445) (lf 5704933445)) (node (lf 3326229) (lf 7674755336560062316552) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 136347495235608) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 128649974677544) (lf 1531963) (lf 1531963)) (node (lf 1843359) (lf 8412724213885960978504) (lf 1843359) (lf 1843359)) (node (lf 3260743) (lf 7305586274501646270484) (lf 3260743) (lf 3260743))) (node (node (lf 1286173) (lf 1053954470104891416) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 119858310889556) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404901) (lf 9150566962934502342742) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391869) (lf 6493992586751244533782) (lf 3391869) (lf 3391869))) (node (node (lf 15235113123) (lf 8855256896282189807644) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173196812426) (lf 8855446061760190873654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974947) (lf 7453151213295266594824) (lf 974947) (lf 974947)) (node (lf 102266125246522) (lf 7453232291282698944544) (lf 102266125246522) (lf 102266125246522))))) (node (node (node (node (lf 548883) (lf 1080963975187660854) (lf 1044949473497317408) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9150449837458353291292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 900822185693216826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 7453178234893030866952) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 1053967666190827620) (lf 127556502716478) (lf 1155211)) (node (lf 132504104607917) (lf 1026920777309929512) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885273) (lf 8265123235300205346880) (lf 8120885273) (lf 8120885273)) (node (lf 3211559) (lf 7231799293808627335180) (lf 3211559) (lf 3211559))) (node (node (lf 30238247673875) (lf 1008906378532012056) (lf 30238247673875) (lf 30238247673875)) (node (lf 96111964126363120197550110) (lf 1117019159478976552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 1053954470104957004) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 7453205263087864905748) (lf 3490139) (lf 3490139))) (node (node (lf 990879889489035404) (lf 1035947767908483096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007083520195) (lf 1080989266438127716) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442827) (lf 8855473106447699329120) (lf 15772442827) (lf 15772442827)) (node (lf 105562176487448) (lf 7453376400973216923670) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 7158066364012550996100) (lf 1053947874981527616) (lf 909817289648881700) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8486421093999130017820) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843418185) (lf 981886979388637242) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 7674584199774221926408) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980775231620) (lf 819740897712504856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 105558753935400) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 8043699260418551283784) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211569) (lf 720652910354235404) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 1080966172666970136) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 963872586382098490) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 8855473095452583051340) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359083) (lf 909808493555859476) (lf 3359083) (lf 3359083))) (node (node (lf 53328528777241) (lf 1117021358502264856) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 8486367065097252634678) (lf 4899512329) (lf 4899512329)) (node (lf 16175177933) (lf 882793496149786656) (lf 16175177933) (lf 16175177933)) (node (lf 85770966990876) (lf 6125057707475405668378) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 11074117765) (lf 1117002667811340360) (lf 909818389160509478) (lf 11074117765)) (node (lf 97318390243469) (lf 8265123215508996046876) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 102258474024984) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 112155823800360) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 8265105225299742343240) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 981894675969933336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 981894681473007688) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400238163494748198) (lf 1026943867054456916) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473779) (lf 7453178242589612261398) (lf 3473779) (lf 3473779))) (node (node (lf 1335331) (lf 94568469659676) (lf 1335331) (lf 1335331)) (node (lf 1044949476249731208) (lf 1008906378532257846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317723697200) (lf 7453115184498247565320) (lf 202317723697200) (lf 202317723697200)) (node (lf 105562176487464) (lf 1044946174559731738) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 22541666230281) (lf 1053959969609433174) (lf 1044946175633473578) (lf 22541666230281)) (node (lf 11879702699) (lf 109962706092072) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 8633977051981774651456) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 5682263784414951669772) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 109962706092056) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1008923970718318632) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761439) (lf 9150593976835685220424) (lf 1761439) (lf 1761439)) (node (lf 3391821) (lf 6051225691885624573972) (lf 3391821) (lf 3391821))) (node (node (lf 18143888187405) (lf 119852807913496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 128654404042836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 9150611998930776129622) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506557) (lf 7305658333195195957270) (lf 3506557) (lf 3506557))) (node (node (lf 55528088969221) (lf 837755298235498524) (lf 55528088969221) (lf 55528088969221)) (node (lf 42336231399437) (lf 9150611981338590085174) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 5903633718300100444168) (lf 811091) (lf 811091)) (node (lf 109962706640968) (lf 7453250305681208459296) (lf 109962706640968) (lf 109962706640968))))) (node (node (node (node (lf 1204357) (lf 1008908580172857402) (lf 7453232293481722200100) (lf 1204357)) (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 8412616119798322495546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039992) (lf 828750301493461000) (lf 2039992) (lf 2039992))) (node (node (lf 1155085) (lf 1117018061242564708) (lf 936859778536783934) (lf 1155085)) (node (lf 131954281685164) (lf 864793387331960872) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120868937) (lf 8486511185782886891584) (lf 8120868937) (lf 8120868937)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 1080963973643681816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 900819992575541302) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 8265123241897275113548) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 1035951066443415576) (lf 4228128799) (lf 4228128799)) (node (lf 1035937878814244998) (lf 1080992564973011050) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8855473108646722584676) (lf 1941613) (lf 1941613)) (node (lf 9060384792) (lf 1044946174291296278) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 2483101701) (lf 918844280247222279) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 102816082665643) (lf 963856087936303132) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 1116994970223018042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 7231871349203642138632) (lf 3326211) (lf 3326211))) (node (node (lf 647185) (lf 918820090991050776) (lf 647185) (lf 647185)) (node (lf 12416491669) (lf 1035933474257109032) (lf 12416491669) (lf 12416491669)) (node (lf 14698569883) (lf 8633995070778330677320) (lf 14698569883) (lf 14698569883)) (node (lf 3424567) (lf 7674566187574735667212) (lf 3424567) (lf 3424567))) (node (node (lf 2214797335) (lf 105558753935384) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 1080966176693944378) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 9150666036628746534988) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506539) (lf 7453376399873705295892) (lf 3506539) (lf 3506539))) (node (node (lf 87045020344130017658339344) (lf 837755296490520604) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 110514274869385) (lf 900819986669961270) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 936845487368699952) (lf 15906480301) (lf 15906480301)) (node (lf 900805696709787676) (lf 7453232287984164061210) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13221798021) (lf 1080976070084001868) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 792728653582860428) (lf 8486511165991677591580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 127555697967112) (lf 3211535) (lf 3211535))) (node (node (lf 5436088337) (lf 5637472280) (lf 5436088337) (lf 5436088337)) (node (lf 828762948696850582) (lf 1053954470104891432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 8855401035659521736776) (lf 14832853149) (lf 14832853149)) (node (lf 3473729) (lf 1044946173620207628) (lf 3473729) (lf 3473729))) (node (node (lf 120407060603027) (lf 1053952271081603096) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 1117002670294368328) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 1117015860944044116) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408249) (lf 6493974572352735019030) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 1080958479038808092) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1116992771199762486) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145169) (lf 5903624711100845686792) (lf 16175145169) (lf 16175145169)) (node (lf 9328820264) (lf 7231862355198526914592) (lf 9328820264) (lf 9328820264)))) (node (node (node (lf 79791760605864921497911300) (lf 1117010364661170262) (lf 909823886718648368) (lf 79791760605864921497911300)) (node (lf 1433771) (lf 119858310889512) (lf 1433771) (lf 1433771)) (node (lf 14430134423) (lf 8412634137495366893632) (lf 14430134423) (lf 14430134423)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 123156845821976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550815914) (lf 1117010363385823272) (lf 12550815914) (lf 12550815914)) (node (lf 1585320401323032608) (lf 9150611991234194735176) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244369) (lf 7231817312605183361044) (lf 3244369) (lf 3244369))) (node (node (lf 121506840682651) (lf 128649974677528) (lf 121506840682651) (lf 121506840682651)) (node (lf 43435608825923) (lf 1035945573582946390) (lf 43435608825923) (lf 43435608825923)) (node (lf 136904835899593) (lf 9150666042126304673878) (lf 136904835899593) (lf 136904835899593)) (node (lf 9060024331) (lf 792716001950433302) (lf 9060024331) (lf 9060024331))) (node (node (lf 11611185315) (lf 8412553052910864777244) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114897932) (lf 9150666024534118629430) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763)) (node (lf 131952939163760) (lf 7674638256163890004000) (lf 131952939163760) (lf 131952939163760))))) (node (node (node (node (lf 1335431) (lf 1116994971498381370) (lf 828759099465662500) (lf 1335431)) (node (lf 22542605918217) (lf 8633977032190565351452) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 9150485882748046737466) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 7674566185375712411656) (lf 1007725) (lf 1007725))) (node (node (lf 95118293049477) (lf 1117019160754192486) (lf 1044943978355015748) (lf 95118293049477)) (node (lf 1499315) (lf 963872580610506792) (lf 1499315) (lf 1499315)) (node (lf 6510157849) (lf 8855464081656258527296) (lf 6510157849) (lf 6510157849)) (node (lf 3457321) (lf 7231817308207136849932) (lf 3457321) (lf 3457321))) (node (node (lf 100615985488019) (lf 918836583665713176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702560) (lf 981884785868357686) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15772442787) (lf 8486511192379956658252) (lf 15772442787) (lf 15772442787)) (node (lf 3457381) (lf 7453232284685629177876) (lf 3457381) (lf 3457381))) (node (node (lf 10805829787) (lf 1035953265466703896) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 837769591886659638) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194661) (lf 9150666049822886068324) (lf 7584194661) (lf 7584194661)) (node (lf 123154362794008) (lf 6272613645666841002010) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 4630618117) (lf 109960491597896) (lf 828759099599880230) (lf 4630618117)) (node (lf 129205167022243) (lf 1053928081825890332) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178579145) (lf 8412697184591615311930) (lf 132505178579145) (lf 132505178579145)) (node (lf 3383707) (lf 1044926382142177288) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 1008892084880637976) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 918844280247222312) (lf 12349374612) (lf 12349374612)) (node (lf 6510321755) (lf 981894675970031688) (lf 6510321755) (lf 6510321755)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 1677893641) (lf 1026926274868150296) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 963875884916981824) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 1035945568885194836) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3441009) (lf 1044946174157078548) (lf 3441009) (lf 3441009))) (node (node (lf 106113677910173) (lf 85767544438812) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107132035269) (lf 8486403093894271664182) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974503) (lf 111058526748734) (lf 1974503) (lf 1974503)) (node (lf 1053928084040663068) (lf 7453277323980437848090) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 188423) (lf 123154631229524) (lf 1044949473899970598) (lf 188423)) (node (lf 1062946280693858444) (lf 9150611967044938924060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 9150666026733141884986) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 7674728314962298044424) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 125351036780568) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 119852807913512) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197264028) (lf 8486484168583169130568) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195205) (lf 6051207677487115059220) (lf 3195205) (lf 3195205))) (node (node (lf 8043492070650799079562) (lf 963882476215304216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 1026932876770050124) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007335) (lf 1117019159478976596) (lf 15504007335) (lf 15504007335)) (node (lf 3539321) (lf 7453205264187376533526) (lf 3539321) (lf 3539321))) (node (node (lf 11476983971) (lf 7379517370382741323804) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 9150548930943806783542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507057856689) (lf 828743704423596040) (lf 132507057856689) (lf 132507057856689)) (node (lf 126452897726504) (lf 6494001599448057430048) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 109960357789828) (lf 1026943869403299936) (lf 1044943977012838448) (lf 109960357789828)) (node (lf 62125695688745) (lf 131952938975272) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167561) (lf 981890277923520576) (lf 5839167561) (lf 5839167561)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389))) (node (node (lf 10182728842672787832836) (lf 131952938975256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816283967642) (lf 1026943867054456872) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890896033) (lf 8855491107652069310536) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 6051252713483388846100) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 1008923970718318616) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 1008926174841929818) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992019110461640) (lf 8855473103149164445786) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 2684551175) (lf 7674638250666331865110) (lf 2684551175) (lf 2684551175))) (node (node (lf 15369347237) (lf 7527136358968959959068) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 7896071256936496496698) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 7674521149379438624776) (lf 958565) (lf 958565)) (node (lf 864791193073483830) (lf 891800691847708704) (lf 864791193073483830) (lf 864791193073483830)))))) (node (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 7674737335355692335136) (lf 155659)) (node (lf 56628540153895) (lf 8412580074508629049372) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 8855301948771138011194) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 6493947543058389352456) (lf 7986798679) (lf 7986798679))) (node (node (lf 221195) (lf 1117015861950873696) (lf 936859785516154954) (lf 221195)) (node (lf 11216124826914795094032) (lf 963870381587218472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510272537) (lf 1116998268757901376) (lf 6510272537) (lf 6510272537)) (node (lf 3195173) (lf 5682272791614206427148) (lf 3195173) (lf 3195173))) (node (node (lf 10537312389) (lf 918834384642424856) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211759) (lf 1035953265466703912) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 1008918473160163404) (lf 6778806339) (lf 6778806339)) (node (lf 3391835) (lf 720657308400746516) (lf 3391835) (lf 3391835))) (node (node (lf 990879889489084564) (lf 1117010363385823256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 1080987067414872160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207901063921706) (lf 8634103170363527299168) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 100064886702104) (lf 7305793441184017317910) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1335443) (lf 1008911878707740736) (lf 1044931881579446308) (lf 1335443)) (node (lf 1333091880732508168) (lf 8043699236229295472668) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62127843434569) (lf 8855355991966666555450) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941725) (lf 7231862342004387381256) (lf 1941725) (lf 1941725))) (node (node (lf 918820095354028164) (lf 1117024658312331376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388643) (lf 1080966172666970152) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449651839000) (lf 9150666030031676768320) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3260715) (lf 6125039685380314759180) (lf 3260715) (lf 3260715))) (node (node (lf 963870385950048390) (lf 1026922976333217816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953452704) (lf 864793394579767354) (lf 12953452704) (lf 12953452704)) (node (lf 13134604253569890156580) (lf 8634103159368411021388) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424615) (lf 7674638249566820237332) (lf 3424615) (lf 3424615))) (node (node (lf 1302679) (lf 1080990361923141656) (lf 1302679) (lf 1302679)) (node (lf 4899528713) (lf 7379562420672666271798) (lf 4899528713) (lf 4899528713)) (node (lf 15906726093) (lf 666609718919331852) (lf 15906726093) (lf 15906726093)) (node (lf 131950455947288) (lf 7305631313796454940698) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 11074084997) (lf 1035937874518523976) (lf 1044931881713664038) (lf 11074084997)) (node (lf 97318390292645) (lf 8486466129995403804700) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430988) (lf 8412724206189379584058) (lf 131956429430988) (lf 131956429430988)) (node (lf 3293449) (lf 7231916385199915925512) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 1116978477548142616) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1035937872303685672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 1080973869248577608) (lf 6510321741) (lf 6510321741)) (node (lf 3244351) (lf 909804095509348364) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 918844280247222296) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 918844286689706056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1026940568519524436) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 6493947550754970746902) (lf 3359091) (lf 3359091))) (node (node (lf 1008911880453079196) (lf 819749700650844188) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8560226109437932765320) (lf 8855355989767643299894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957100691630) (lf 6124949611188743929864) (lf 131957100691630) (lf 131957100691630)) (node (lf 100064618266664) (lf 7453376403172240179226) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1368199) (lf 136348770959444) (lf 7453376411968333201450) (lf 1368199)) (node (lf 3154468903) (lf 100067101294632) (lf 3154468903) (lf 3154468903)) (node (lf 5704933397) (lf 8265042170506912530496) (lf 5704933397) (lf 5704933397)) (node (lf 3162391) (lf 1044946173351772168) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 100067101294616) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 131948912214056) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794263) (lf 8486511190180933402696) (lf 1794263) (lf 1794263)) (node (lf 3293511) (lf 7453160227091591118868) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236565) (lf 1080976068271767576) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649893058) (lf 123156845822036) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835916005) (lf 8412724221582542372950) (lf 136904835916005) (lf 136904835916005)) (node (lf 3416479) (lf 7453223278585886048278) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7674512142180183867400) (lf 974899) (lf 974899)) (node (lf 105564660097088) (lf 7674593220167616217120) (lf 105564660097088) (lf 105564660097088))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975456096310) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7527172387765978988572) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 7896107285733515526202) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 206716307161204) (lf 6051252706886319079432) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269899) (lf 1080989263955099748) (lf 909835981346619454) (lf 1269899)) (node (lf 105564995961004) (lf 1035927976698888232) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510256201) (lf 8855419045659984740416) (lf 6510256201) (lf 6510256201)) (node (lf 3227943) (lf 7305586270103599759372) (lf 3227943) (lf 3227943))) (node (node (lf 30238650343447) (lf 1026920777309929496) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732417495893935505438) (lf 1117021358502264872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772459235) (lf 1080976068271833164) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1080983764853276696) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 1117018063457157220) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442795) (lf 9150621011627589025888) (lf 15772442795) (lf 15772442795)) (node (lf 105562444922904) (lf 7674737329858134196246) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1089541) (lf 1080969472745799744) (lf 7305793448880598712356) (lf 1089541)) (node (lf 10994736874783047434250) (lf 8633995046589074866204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 1008908577555513402) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 1044925282630533128) (lf 3227907) (lf 3227907))) (node (node (lf 139275) (lf 837755296490422296) (lf 139275) (lf 139275)) (node (lf 12416606373) (lf 981890277923356712) (lf 12416606373) (lf 12416606373)) (node (lf 12765696388745191309338) (lf 8265060189303468556360) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3309873) (lf 7231844329804901122060) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 1116994970222805016) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 1008908582655885370) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 9150621000632472748108) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391851) (lf 7305793440084505690132) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293661) (lf 1117024657037197336) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 8855301946572114755638) (lf 5436416009) (lf 5436416009)) (node (lf 16175177901) (lf 792724802137096230) (lf 16175177901) (lf 16175177901)) (node (lf 819740903416971292) (lf 6493992588950267789338) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221601413) (lf 1008918475777507404) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 130304007577765) (lf 8412697168098940895260) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 1044931879700398088) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 105557411561496) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 963882476215304232) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 8412679177889687191624) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 7674737324360576057356) (lf 3375425) (lf 3375425))) (node (node (lf 87421711769747) (lf 1008916274136809496) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412128323) (lf 1008916279237279816) (lf 46734412128323) (lf 46734412128323)) (node (lf 1612353544697462822) (lf 1035951066443415636) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3539315) (lf 7674539171474529533974) (lf 3539315) (lf 3539315))) (node (node (lf 2617548835) (lf 1008900885000749084) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1035927976699134006) (lf 1663051) (lf 1663051)) (node (lf 1657386792527724592) (lf 7674476113383164837896) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 109960223064104) (lf 1044949473094664218) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 40134926082057) (lf 1080981567373705302) (lf 909828291610361904) (lf 40134926082057)) (node (lf 11879702695) (lf 112161729380392) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 9150485886046581620800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293463) (lf 5903624713299868942348) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 112161729380376) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 1026938369496236072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159933796510) (lf 8486529204579442917448) (lf 123159933796510) (lf 123159933796510)) (node (lf 3490125) (lf 6125012668180596998164) (lf 3490125) (lf 3490125))) (node (node (lf 85837127663781805736280084) (lf 123151745450008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026932878448541828) (lf 131952938975316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 8855473100950141190230) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539325) (lf 7453232285785140805654) (lf 3539325) (lf 3539325))) (node (node (lf 1315073083908046852) (lf 7896044218846057807900) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132727140421) (lf 8855473083357955145782) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059)) (node (lf 11543863380) (lf 7231916398394055458848) (lf 11543863380) (lf 11543863380))))) (node (node (node (node (lf 1335429) (lf 1026922978950807610) (lf 7674593222366639472676) (lf 1335429)) (node (lf 1035927981061849222) (lf 8265042150715703230492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 8486403096093294919738) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7231844327605877866504) (lf 1007723) (lf 1007723))) (node (node (lf 9887580933094851559428) (lf 1080990363466727526) (lf 127556905418814) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 900822184887795752) (lf 3959873587) (lf 3959873587)) (node (lf 5704851481) (lf 8855446067257749012544) (lf 5704851481) (lf 5704851481)) (node (lf 3375401) (lf 6125012663782550487052) (lf 3375401) (lf 3375401))) (node (node (lf 84023517546404981246148614) (lf 1116992771199516696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356260913) (lf 918834391085056054) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504007363) (lf 8412697194487219961932) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 7453223277486374420500) (lf 3375461) (lf 3375461))) (node (node (lf 2080595991) (lf 1053965465221333016) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575462789254) (lf 1117021361992040554) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194667) (lf 9150621013826612281444) (lf 7584194667) (lf 7584194667)) (node (lf 9328820248) (lf 1044949472826228758) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 4630585349) (lf 918844280247222283) (lf 7674755351953225105444) (lf 4630585349)) (node (lf 129204361732267) (lf 981870486714220572) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298454544) (lf 8265105217603160948794) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 81605370723245044590002182) (lf 85767544340504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489316) (lf 1053947873035026472) (lf 12349489316) (lf 12349489316)) (node (lf 14698504347) (lf 8855355999663247949896) (lf 14698504347) (lf 14698504347)) (node (lf 3522871) (lf 7453223273088327909388) (lf 3522871) (lf 3522871))) (node (node (lf 1677910025) (lf 963875879145439256) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 1116994973712973882) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 981902372551442516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3285391) (lf 7674737328758622568468) (lf 3285391) (lf 3285391))) (node (node (lf 87046200935750735069642768) (lf 864776894657396764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035271) (lf 8043681236124437119030) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855504637150434525356) (lf 936845487771353136) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 918820095219302428) (lf 7674593216869081333786) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 7231862348606289805445) (lf 1117004867103031372) (lf 1044943976341749798) (lf 7231862348606289805445)) (node (lf 1062946280693907620) (lf 8855446047466539712540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 9150620990736868098106) (lf 6107586627) (lf 6107586627)) (node (lf 3244303) (lf 909801896486092808) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 117653515862040) (lf 5436219409) (lf 5436219409)) (node (lf 101167352037526) (lf 1080976068271767592) (lf 101167352037526) (lf 101167352037526)) (node (lf 15101305037) (lf 9150548940839411433544) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 1044949472155140108) (lf 3522881) (lf 3522881))) (node (node (lf 120409073885339) (lf 1080973869248479256) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 112161729445964) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 1080989262411497556) (lf 15638257863) (lf 15638257863)) (node (lf 3424633) (lf 828750302432985110) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 1116987276057837596) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 8265105215404137693238) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145137) (lf 6051198663690790535176) (lf 16175145137) (lf 16175145137)) (node (lf 117656804573224) (lf 7305649331493499338784) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 79791760605869319544422404) (lf 1008926172358901850) (lf 7305793455477668479024) (lf 79791760605869319544422404)) (node (lf 1433767) (lf 123156845821992) (lf 1433767) (lf 1433767)) (node (lf 14430036119) (lf 8855355995265201438784) (lf 14430036119) (lf 14430036119)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 125355869110296) (lf 1220629) (lf 1220629)) (node (lf 12550815898) (lf 1008926169741606952) (lf 12550815898) (lf 12550815898)) (node (lf 15101305041) (lf 8634112164368642523208) (lf 15101305041) (lf 15101305041)) (node (lf 3342673) (lf 7305604288900155785236) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 131948912214040) (lf 86322065875085) (lf 86322065875085)) (node (lf 56629748359235) (lf 1053959972092461142) (lf 56629748359235) (lf 56629748359235)) (node (lf 136905372803273) (lf 8855446081551400173658) (lf 136905372803273) (lf 136905372803273)) (node (lf 123154362793995) (lf 7231916392896497319958) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 125905692565667) (lf 8855274910680699322396) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 7379562422871689527354) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7231799291609604079624) (lf 1728691) (lf 1728691)) (node (lf 131952939196528) (lf 1044931881311010848) (lf 131952939196528) (lf 131952939196528))))) (node (node (node (node (lf 1597575) (lf 900825487650652224) (lf 7231916400593078714404) (lf 1597575)) (node (lf 26940786663433) (lf 8855337961075482624028) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 918836584202731578) (lf 44535523156041) (lf 44535523156041)) (node (lf 893021) (lf 1044923083607244808) (lf 893021) (lf 893021))) (node (node (lf 112710479093893) (lf 1080992562489983082) (lf 1044949475913236548) (lf 112710479093893)) (node (lf 1532083) (lf 981886979388424232) (lf 1532083) (lf 1532083)) (node (lf 8120967193) (lf 9150611986836148224064) (lf 8120967193) (lf 8120967193)) (node (lf 3522857) (lf 7305604284502109274124) (lf 3522857) (lf 3522857))) (node (node (lf 118208171532435) (lf 102260219002904) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187618913386528) (lf 1008906383632629814) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8634112179769926238370) (lf 8634085144969901506636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506533) (lf 1044926382947483668) (lf 3506533) (lf 3506533))) (node (node (lf 10805829783) (lf 1053967664244621336) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 8043618185729653817398) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 9150639029324633423974) (lf 7584194637) (lf 7584194637)) (node (lf 123154631229464) (lf 6493974574551758274586) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 4630683653) (lf 963880280480464968) (lf 7231916401692590342182) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1080949679992766492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353741) (lf 8486484160886587736122) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 6494019600652427411464) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 1026906483658555416) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 109956800512040) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1008916274136907848) (lf 6241869909) (lf 6241869909)) (node (lf 3473723) (lf 7305703363693911605260) (lf 3473723) (lf 3473723))) (node (node (lf 2214797321) (lf 1035933474257109016) (lf 2214797321) (lf 2214797321)) (node (lf 14161600707) (lf 1008911881190768704) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 1053959967663112276) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457393) (lf 1044949472692011028) (lf 3457393) (lf 3457393))) (node (node (lf 123705863954589) (lf 1008892084880736284) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912455598217) (lf 8633977046484216512566) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974447) (lf 111058929401918) (lf 1974447) (lf 1974447)) (node (lf 1080949681804935196) (lf 909828290133966874) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 319495) (lf 126452897726548) (lf 7453277332776530870314) (lf 319495)) (node (lf 1433647) (lf 8855473069064303984668) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7527172407557188288576) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 1044942874816839688) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 126450682626072) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 123151745450024) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101288663) (lf 8634058121173113978952) (lf 15101288663) (lf 15101288663)) (node (lf 3162439) (lf 6124994653782087483412) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539944263818) (lf 1008918473160097816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 1080976072298594380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 1080992560946430036) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 7674566193072293806102) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 7527091322972686172188) (lf 12013854883) (lf 12013854883)) (node (lf 1053954476615417994) (lf 9150566945342316298294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057660081) (lf 666607515802435592) (lf 132507057660081) (lf 132507057660081)) (node (lf 131950724382760) (lf 828753601639006240) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 109960357789828) (lf 1035951068658057312) (lf 111063023042622) (lf 109960357789828)) (node (lf 35737416572945) (lf 136350985551912) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120885333) (lf 1008911876090396736) (lf 8120885333) (lf 8120885333)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 83418980732527781374738436) (lf 136350985551896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575931) (lf 1035951066443415592) (lf 4362575931) (lf 4362575931)) (node (lf 123709823778976) (lf 9150639012831959007304) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490133) (lf 6125039689778361270292) (lf 3490133) (lf 3490133))) (node (node (lf 121506840682645) (lf 1026938369496236056) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990211) (lf 1080983768879988826) (lf 47834057990211) (lf 47834057990211)) (node (lf 1117024664621465800) (lf 9150621008329054142554) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 9060024344) (lf 1044931880639922198) (lf 9060024344) (lf 9060024344))) (node (node (lf 125905692565637) (lf 864776895999770652) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 8043645209526441345082) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 1044917586049024008) (lf 958549) (lf 958549)) (node (lf 918834388870463542) (lf 909815090625626144) (lf 918834388870463542) (lf 918834388870463542)))))))
set_option maxRecDepth 524288 in
private def p31531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19440078075016e0a1c04d834b06ea109c845908f07624252905cfb51c1a3ef47508fbb00be09ac10f808522d5482633c8232a40f033c09b913ea40b16a412c51a5846219e68d28678a4070664043805f04d60b047bd8dfb1ee63a4410f80cf05d6074c01882330d4a1a8c35487510ec21c3c32186550d5a194403a80b7050e026c1cd85c9084e0f9c2228f928d971c3c36551c384d6017c0cc91c3225a1a3c3a886c6a0df41bc10f8e52a40341248ffc2c11f0119ce3af8672a3fb0214064803b012d47ee06d812d022547e6014836ea3ef067c06151f583aa080a8f9c38f08f146068c0823284870244121407f80c6011c03f51f18086439232cc659016d47be02390e4a37f017c8df51ed877601fa8f5c4552179458e8b1809aa3cf479c09151e980ca04948f3c01500f5479604491768dbf1b7c31f463780b6022c31b91cea3c71d1436c86d7063d469e8d381baa3c3099c89646eb8ec21baa8efc09104da030a1f0c09307c1454605b915102290f9604983e4a3bb019c13780c2a3b70eac21a51d78332021c8eb51d9858244fa8ebc0df058245da8eac233001605228e9c031013547468bc86a4a39f105c02d8331074a0e1a32bc657016d44d689a80b68caf195c8bc8074a32b016c01a81d1232a08ca32ec65d016d473602d81330229472e18281b4a39345e437a51a9826646a2329c653016d44be897820a8e931d9c3a485f0a38f178414951c580b6087401a8070a3870bac186515d8266033410f8263227f016c8ae870f0d2608240058003227d457602d86470cde4572364c7370d9147062f08290a37f037c0cb808905d60b040a491ad0cef454c33b5145801e02dc8a2862ca37b1c3c35451bb8bae434a374c6cd0dd1458e8b180b6a373195405b46f1816e10d43788652a36f00cc02d80cd02ce01cc8dad18501f946ce8bd81b4a363016c062809700e646be8bc864ca35b037c089422d85d608b2893c067224d46ae044822c8d771d9c35d51a980b603340c981b50226469e8a98682a34b1cdc35351a3856a096a8d0c2db05a5467e117919d812e466e354870f0ca14666126828ea2df0234126916ea32f1d5c36951958d52003c3878630a32709bc10951918c1e18943aa87670ec91a763a0869ca31f02f48ab512784de449a383c7670e0d4636140831a8d9f454c35246b98d721dc436747578eb21d5a8c5c65b016d1bee3b386faa2d7074c8b5912c8c7b0c6c31e86b8a3130704193518784060aea8c2c6610ec21902894c0b92251460e15a8186a30302dc8a286a2a2ff1d7c350517d8ea21a3a8bdc68322f31d44321517180be087c8b8517780ba02dc8a8811aa2eb1dc435c5173808a435a8b8c03300e1192e3b0864aa17717c431290bb0e8d44de2f891370e2d45be02680a4a2db022402f81d322be45ae117868d22d31d84351516780be457a8b2c19102d202dc04c91638ca61d7c32446378dd202dc31b865ca2c3195c05b46e38ea21b8a8afc1d30415457603880010225437e02390dea2b7025c142864b22b31d843565157808a01ea8aac09301851abe35780b6a2a71d4433551518cd61d4432b46af8cb243dc08946338c661aba8a7c08d02fa44a2333c75f0ccd44ae03880b7225618fa8a6c7370cf144f689e868aa297065c08951498ebe1a2a8a3c7610ce91b7e3af86dea28b1d8432a5135a26a196a0afc08f02bd450e0718122a28319b439b8690a27f044c0388667227b1d7c31f513b836a03f434091398ec2198289bc7710e8d44d610491338c661a4a898c04300f51cbe3b3872ea25f1a4c05b86330cb5058e0478162a25b074c104416381d6058a895c75f0ca544a602580a4a24f0754109473f8b9a18e631c873e8d6f023c0b1463b8c761ada0f0c1df03c217e2892c56f0c211b3e367831ca24705140b75121853a0ae2388c62509ea1c443b2511f85ba185288ec2df0c2918f631e86cea2371b3c358c7710d611c463b38710a233134c314511782220b1a3a5c74b0be11b0638687150d8144563b88704a2271c143b88752a22315ac308510f8aee1842886c4ad221717c438487590e95442617b82f905560902883c5f9220b009c014851ea207079413a8240a20309cc12041d983b2075c17d50ff89ae0c8c0e550fd867a0f7287dc3a31cc543e637290f78e6e19b287ac3950aa7154c2fc50f3853e0ada878c59d21df17f429490ed8c4a1c6c3ac876883b707640ed85f8872701a41c950eb833e070a874c0e908c5439e0d084eea1cb018c03d50e381c60422870c4d70829437e03183c300fd43762da8628a1b713ec22450d9852603040e350d780c601fa86ac063078201fa869c32105251bc63af86f087bb024c1ee50d189fa18a2867c4f70c5143360d081c5219713e431443bf81260cdc86543b180d20ec419a839480fb018c1df807ca1970fdc1ee50c987720e4a863c45b08ba17dc86182b6a18b189418d87650ece1b42861c20103f200b2860c5b5217f136c31450bd898218641e8859b0956189438290bb8ee21d8a121c275048542e60ee823ea16f17ec3078525216b1d5438cc7670e3142ce2da90b189ae18a2857c61909820f4425850ad897a12b2855c0f302b942a62f9856304ee084a6b4d0a91aa611fc6b450a9890a12446a050a7a14e0bfc18189f6a14f282c1808c06a14b186c14b830505fe0bba851c2070445) (ReplayFast.packedGroup 6 0x450a6d8c3171b623ef4821905f010e0664175826b03a608cc354870f0cf645c47f9921d245a3c9290ec08701ba059c0a4517180ca067c091801501b248526d8c231062e36c47dd903b1c82066490e8fed063245c49168f20a45f146c016522d81c6489e0329226a4570ad480d5229880611128b8c0cf0272059c8d99170a43b067c81d80650246005490c819f00ca048c0718f2102ca036409e8033019e481e8da91708cc31d8433080fc9b6308c418b921d00ca36c40e992071c1a3ea49148ef901c6048c7df8319032a033c04482652252059491587610d4608ba915c681027e06d2894c04b011a44a405382b5242548a606781d301120994350c13922e218fc3af86a1045d481e0329223240e038c913c1a70245488e132808903a60bac11986a50ea21a3c321862f00be03748ce81671c36033c10f803322be003c03a854706520ddc1cd83952009481e132808903a60bac11986a30ec21b140cc92071e1936c61328fb51fca066417583191b621d84351920aa43b08c418b9223243948960679170a447074c0cf826500ca048c00a802901b2038c90a8ef91c1a00cc10f80cf03a602241328065243e08ba910c40721a1487e0e9805f01121a943a8862f0c861a3c007807522be0ddc1cd8547072a3f1a90ac08d233a059490a521d862e3ed40cf80650246036400a82eb03320224132921902ca46968d28148a43716c43145219811a485605380a521660712118c31700ca08c47de904320be021c0cc82eb04d6074c11986a90e1e19ec8b68ec10d1245647f98169233a037490a8f24a2b301940cf81228d13021c06c80e3029205ac7924231862e099411886891f76021c3498fed01a60c648b68ebd02d2456490bc02f008e406c10d915aa42b463c09152138b6a095a344c26500ca02240e9869322da1a247d4822f0d461d8435691d504363ec4023807a8d13074c13286891d8a3fe4908c0c9241b05a4904468984ca074c90680650d12086c091918f00f645ac023919d01ba3c5a906c0d901c646748b5d16b02d2059c740516b9d6605ac786468983a6099404482eb04661a8c3b086ad0d4a1d4434491d51d6603248b5920981120bac11986a90e1e19448ce8001012d475613291d4a2d73acc0b58f0d056a45ac7ec51e78d461d8435682651ff24756069831905094676044819905d648240a4423184ca40ec7da808903320bac3498fe501a645b475d816904621aa438786510cf6484a33ac0890d0a1a0439b87610d4e19d48ea516d80864566032807aa1934564351469380ca067c8f3468ba33a08c218bc3170d16413483a8fc120c602063498f8480fb422c031808100fa0ed484a8419211d1a4e0e980df032e021c131805f23e23b1c064822f0d461d8432a80b70d2641e68f7902c8d27098c04381d3045e1aa438786510d4a1d4431780c900be086c01d916d012e003c0b583811e5a423c84b83bb22e51a2e3458fbd2086417c7bd808703320bac13581d305824842345c26523e241e49068fbb1ee63af4043819901be0b04211c4230cb747bc80d44238192017c03181cf043600ec10486930d161c3c3af865b0c62194433786ab016e003c04d811b050e0ca41bf842308e2419c864906aa41b099404481d3225a3d3474882eb04661a943a886892419484e04b8001029148360e991ef1ece086c8b5c03b03dd44b616081d30112017c132916b045e1a943a8868f225a086c8d6d0e5008e3ec28b5c2c10336074c044826505d6484283cc26500c640ec7da8f6f1d7602240cc82eb01be08c4354870f0cf605240b591571e3919b60cc805f058246b218bc317209a41d47e090631cae3e14336907e8e0b14e41b5466d826e033c0e9808704c608bc35287510c8645c48e28f2d07630ad48164317876241e4821903b1c723ed47b7826501120bac0cc80df0cda48048b5814d02920c5c7f2831902ce3c7438290e78d461d846d8c6c5061d1c16044826504660744335c2b520290c5e26184a9019e016c1328db1012a06a490586a50d461d443b086430cd61b1409b811508e2115487384ab09f61c1482c830f0ee20ebc18b867d00e600cc0b8520b811208c28b5c2eb011209948d2466d826e066402d82eb011209948d6866d0e6e1a9c1185079876209ac83c82c11e9a3dec7b9808703320bac0e982330d461aa43b0870f0d8a19ec8b58f5d240f0c64187516b833206848b583150386480e043816502fa052406e8ee6a2d709ac187507984d6017c83c8e0d1f7a3eec10f808922d541e613580870332484c0cc826b240e417a1d8c3b120f2480c821903b1c723ed47b78ebb04ca0224175805b019e066401882310d4a1a8c35487510ec21c3c32186c50ca2025c0b281691fca482c18a81cb09f6416409b83af00e5482e132830ea4070b049018f4ca0f30ec490583b1010e066483c904320760994175920f046141e60cc808700be09ac9068e4b20be3dec76082eb03a6037c062803104661a9435187510ec218bc335868f0caa003c08d820d016e0ca41c084710a8e41e41ccc069073148361358199010e4834909c2eb03a64846119920f8d461d843628312a41b09ac0cc92079ee6390410f9206884f073c0f743b1a09a41d47e090631cae3e14763805f04c6021c0e9821f019e065c06f8031045e45b435286a30d52151c3a887610e1e18bc32186550d5a)) (q (ReplayFast.packedGroup 6 0x74c040906f045e1a948be82090436087c7d891ef1c1941be0e98263045e1a94353917d0d92082410d821f20de41e472b506f843e086c0e986a9062a09fc83a8dcd1c5641bc85582b5243941d687590e502ca011c8558eb6810342b40e9826300fa0afc0408fc11e9a44b41178e0d0d4a087c82fd17d0d4102060e98263045e1a94353917d0d92082410f905f0102395a82fc26305d60664189468fa15a01f434782bf1f7b41d47de819920be43d6175826903a643fa347d1f1215a01f487a8fbb20c639040cc868f1fda0c643518f21057e418c10f826320c244041049103839e48aa880c3190d221b24188468f84c6087c0679101033e0afc8818f212252073c80d804d2432059409e868ea25f11249108444a253067c8818f21043e098c10491330c8e04f489451038096440a894c0cf043e48940388f21005e440e0be9218a203418c0cc82bf05ae3dcc89f812f1e42012c0be9129243143d685691f121ea01f2362c23322d21b1287dcfa90632065418850f583a6098c15f90fb1cae087c87a50fb857e074c13190fb043e3834175819921ff483c11950fb83a6098c87ac6a10d1a43268b4822ea17303743b650ad80fa0afc7da904d20760bac1348199241e482a855c2692411410e042915a9fe702148b14ec180be44ba6d8c0c722c91dc603490f48edf02248ca4637883618da3b6c269233908b6044822c8ed703448ed476984d6475a3b3c0dd236d1d9604291b08ec3136c87f475f832647ea3acc06923d91d460c991cc8e9f064c8ae474b810a474a3a0c3af21f501d602d807480e3016c038407780b601da039c05b00e501e602d80788b13185c2c445878c2e161a2c2c6170b0912be30c84ae8957186425545278bfa149a0a4c0870291082602f82088137021404d422f811208ba0a5c08702950536043814c871301841c4438780c20e1a04bc085012d0f4e04583d2870b01841c2420d80be0832105c05f0415046e02e811a822b017408a411780ba045a08cc05d0231044e02e81128133021404c446f8bfe11ba119c0890465183e2fd860e85df186c17744b18c3212c2256c61909591cde30c90ac85e3186c17845298bfa14a2291c5fd0a4514962fe85248e6701948ab47278eb21d2a38dc7590e4d1ad63ac86b48d371d6434d47158eb21c6a376c7670e9d1b663b386ec8c5f1d4431746638ea2198a329c75f0ca518ae3af862a8daf1b6436b46c38db21b0a34fc6d90d3d1c4e38a87128e1b1c5438646ff8e2a1bfa377c7150ddd19fe38a867e86671d04199472d8e821cca394c7410e511c763a0871c8c6b1dc431a47238ee21cb2381c7710e451b3636687028def1b3437b47018e6e1c02342c7370d0918b63b0862c8dbb1d8436e46878ec21a1a312c76f0c491d8e3b686248e9f1d94312474d8ec618923a3c76b0c491c3e3b486248be31d3c2f846db8e9a17c231ac7470be10cce36d8332801f18d400746318c62003a317c62f001d18b6316800e8c5718ac00746ad819a016c35646a985d60664134830c8d47016c0c880cf0272087c01981670d591a8602f91e08d17037c02e914a8d13019c8c946558122440a321c091220102b604680ac81530234054421380ce084a1efc09307bd0f8e04983e2842f019c10b421580ce085210cc067043109160488244847f024411f4241812209021cbc09121710e56034839482470194091412980ca04a2095c0650255020e0318082814f023405340a5811a0292055c08d0155049e0328126824b01940924317811e42aa0aec08f02b9056e047815a82c3023c0b040f980d20e5a05bc33d072501f618b80f9209a41d47e0906300be098c04381d30c863ffc0c880d30d123b1c0b4822f0d461aa43b0870f0caa194405b8097005e00c401e807d1cad1a2683a86431ffe3f04831916d1cae1a249168f2c8d13034c0e9808704c61a82321d06303a63f04043907504c6450c79686431d8e032401c816b233d190e8a18f2d1f8245b472b803320ea033c06e819f00ca048c00a921902ca04f49034231897e42ea07cc317046236c407c8fbd1c96410c82f8ec1010e066413582eb03a6031411986a90e1e19ec3449159241a3fca07cc26501f2190c7da8e0d1d423eec7d4821f010a074c11790c923a9190e13280870d16190c7208ebd1fda033c10f8031063205a48ad46ada36601c2321c05f0332021c132806505d6074c91182330d4a1a8c35487510ec21c3c32186550d5a194479a80cf043e02dc8f3915f234a46740008071241248428d2c21f019e017c04391a5242200c40b4807523a60a1c1cd83e7083e1724222900aa42304fc75951a580be47140388031056a3ada8afd1d51e193cd61328e1b24223732345c08704ca40ec71c8fe51d760bac067816900621a2a07cc0f91f763af472091431e4204f40b5903b1c821a3e067803301ba481a07cd143033e099403280890d1e3be47da8e0d1d4200cc0e980cf043e08bc35286a90ea21c3c3218651244a025c07c81230052487a347d143033e0994032819905d64694091826501120bac0e982330d461d8432a86a50ea21a3c321862f00be066401480d9233a4874067821f016e457c2a38f3502d600cc007807507020e6c1ca8ecc9e6b151c7408031001e01d41c0839b072a3cd290ecde502d637328d2c0891d763c7406e816b2349450e0cf8f2580ca) (ReplayFast.packedGroup 6 0x1ec910924d24a641e48558e56a0f3099c32d907904ce196c0e98081237e495439991ef1e2d49568f78f66a4a7025413381d302d245ac70d8fff05d608cc35291530cda1ccc7ae524d84ce074c925924d1cae0bac0cc8081237e08cc6f28dfb0d4e450c3649251857e0c4a926c2670cb6493483c524f84e2175c148524d83a602048f780c91e2d492e04a826703a605940b592471cae487417582330d4a1a9c8a986c90cda1dbc8758dfaa48f491c0648f2ca48f099c0e982eb04661a9435391530d9219b492390eb06421dbc795524781923b9a910c67500f648849238e571b9a46fc0468dfb00ca069c924c2710185491e33a81d323e23b1c3b691bf01ba3a443998e80a47f41fc0e992398eda037479552218cea099c0e99239247e488472b8dcd05d6023411986a522a619b46fd8065248b069c0615243880a18a2910c26703a647c49108ec6a4830bac187523fa47219d413381d3247e395c6e682eb011a08cc35291530cda37ec8fbc06523ed48fe33a826703a6018c8f88ec705d608cc35291530cda3a440cf80c305f21e2a91ec199032e3e1291cc27100f548de0cc81911ffd48868b582eb0e6608cc74886a52417454c33650678182070a829c5df0c5119d69108e390cea3aec062803120763ed48269053246e192404b505b888611142ef90d0a0a73ed4826819920760bac13492211c7219d475d80c50062016c043807b02ca05a47f2905300e60e6c82d901504e2419c147824f241645a48de91b90ca21d2c1f3841f20b2488e8688442a0cf3ed475d807b02d23f941909048a0b7031402d81d1209208cc82d832122d246f40e191b90ca203043a590d3083e488a829d04d05d609a431f917f24151dbe18a83210d520afc8a192008ceb1dbc81d8fb5209a48e47da903b20ce3f9482682690ede488471c80cd05d6064433a81b7246e18fc824807b010e414c0398f1d0cd60e6c278805b03a208cc82d91692372109482c90d98bc21122833c76f244238e481d8fb521b205f478e8033209a414e06e923720cd1dbe03d81651f6a43647f281671e3a012c9108e39019a06448b7901520b600d481d81d100b6021c826826905d608b4352916922f246e4039876f01b204223b7c39b20761dbc194837520a648c62ab8394a1b3488471c807b20b6412481d8fb5064213f482c80d1209a45bc80a81d104d20bac11986a522f248c227ec5e121b20a5427e82510c5148c68b79015006a01cc91883af20b148ee91b863f00e248e600080030ed948de17582690ce645fc919800b046548d62d68628a4670bac0cc8148a4630e6c190905b0bc2436427e91b0a4433ed48f89220a447178482c522181923c7475d903b23de40540e8921f8102413290cc28f0526485e2d7825aa42316b485f520f8212039c15b520d8a2a164a904c4f30869481e2d4825aa3f7151c1ca51ed836e0264340c64b0d01479e142836ca3c300c40b486ac86670ccc36d51db8a1e164a8bdd17b036d198e0b486308cbf05ac31840fd8cbe03f2213d1790cc6454c21380728c6300c40628630a3af05ac06e8031018a01f28e9c0c91df1473609d8f20a36f059432d51b5827a3c828d9c4f3036d46c689791a58bb618a28cfc2530c5146760c18405014d465619a83688cbb194c32e863f0dd246528cdc1db0405465603a80050709197e333865ea3271b0c2f8518b827a3a02347c0310d1d459675b82b51d89458e2388547073119e60a486790465457e31f917f045d456e09e915aa2bb45e403a515b826e3b9a8abc3350729452e729912d856a38aa82fd05f0d4944a620380a8a2071b5c31251018882178a87dc43d0bc542b62d38628a0eb16c485f468b8d424504345506f8a720db2833c65f01f9410e88a84aa9f7b025c001822e9e6b06440b380330d591aae31d85f08d47074401a868f845e4744038465b80760744318c097233608ba213c0ff08fa0452211c1c30783072426c818a8677189436b831c838f135c0e3428586760ce42fc407da36a01c203dc07d057e42b403d8fbc81930114872408182d642e203dc68f215a0204142906320c23af47f683191f7605a41e0901b00f63904351863080f73af47f683191f7605a4064808704c6018c90b807a8783098c10d80c90076410a142c081215a098c03e82bf03a608bc35386c9050a43ec7e04285a15a01f415f81d304c61a3c11786a522fa082410f821b237a194435386c90102108c1e08ff9050a41fa211cf351cad0f0621180c9084e3ffc816909702d2011c04b90d7007a0f04845442781921aa4855831922d60ad47ec44239d663b1c142c3190d5102068568081050a086c10f901b23de3902142c07d215a02047dd868f1d7a108c83182bf050a3904830803101920664043826300be1aac34691330c96191c8c580750736109c80d865b01320f9c20f906b09f6110a213c0310d1a1a1c21346ab84c60afc104800b039e406c32d8631006203243558641227204f407e46ab827a01c232dc16b0c630ad479042858cb60324131803b039e082434691490c961aac04b828502ca0c548754423a0c6066404382bf05ae3dcc06f84231c82087c15f80c904c6066404380df0846390489f812f1e4200c4881837980be0824348913321ee191c8c5811b08e201d4318839b06f20ca41c990668847098c2114081a15a098c347807d057e))) (q (q (ReplayFast.packedGroup 6 0x600090610002418c33a838300f601f410e901b20da0ad480d83811d7a3eec0cc826b00be3c8406e816b01fa19b47b98fbb20360e0475e8f2102d6021c2118fed00621d9404b839b0c92193c3298685028606dc83584f121b1108e190819f084503f601880fc80fb3eec831819904d647647b9807d1d7a00c403886410c96025c0f7c16502d20ccc7f6407da0c609ac7dd819903de109403e8f21119e0be446683052456073c8e2913d041101f60f780dd006601f2212c31506423fb43568f35006a48ac79041ef82ca45bc80d81cf006a4714320868703dd0ec614e82b6870701ec0008e410cea418c7dd80c923e23c8475e80dd007205ac138866100c619a43368f7321ca004c922437f8b52168c14a437587660e520a1c425083e47b2085c5d71da900061c1867504ce074c03d80011f82042c0a1818f032a3ea48af8ea1006201cc7df832106ea0c2e27d81c882870e0c000807b0cea042c185814286eb0ebc7e5414382863efc10e8fb1056a3ea4750826703a63be40b6863086173f040a18fbf043a3ec4750803104ce074c15a830b22be01ca185cfbf06423a840188ef906163d340cf867286170e6c13381d30112017c16080db022619a433790f70c5a44cc32c832906ea08348fd8fc68287099c0e983b1045d042e7e0810b032a3ea40a1821d1f620dfc7df4143832a3ea40a1863f238a01c47d8803322de05f477c414384ce074c8a4917f0d420c2c119410b9f82042c7d48143043a3ec48e18fbe82873efc13381d30286114c31f8645229245fc34286a1239608ca229d1c500e23ec401982b51df1050e133816522de1a8c7d8410b9f7e042c10e837f1f61042e1908fc104ce47647a6819f066607240be8ef9006601c431f91490d420afc271812880030e0c33a826703a601ec085821d0002066491b923d205a41fc199837f02ca18c47634001870619d4085821d04ce074c03d8143000240b483f8ec70cbe474a000c07b0cea0e0c085821d0286099c0e9808900be0bac11986a50d4e45a48de9179229a1a148dc86510d1e36f46df9233000201cc1cd8453056a3b147fc8099036e0f9c21584f10886421a6dfcdbf056a3ef47624dbf9d6e05a47ec4dbda2d648cc00080dd00e63a04786839b013206dc1f3842b09e2110c79d468f8cea099c0e982eb04661a948a9866d0d4e1b2403d8383021608740a1868f1b7a49448a14dbd843a3d9c15a8f808d1f10840cf862b064219ce1e083328c57422c7624333833e0cca22bceb701023c5a210ce9101023b9a0a1c143205a41fc1c0d16f049a013405484db23060dfe8b7804d049a02a426d8321246a0a520a1c26703a6022402f82eb04661a94353916922f2454c8a686850d9246e4336814307020dfc919800101ba01cc210804b24820c54229916f049a060c847445387363f6481c81b709e2109486c903688433c3478b8f3d036a06dc1268315084a0a542f08f3a86ff05948b78fd902ce3c5c071834f80960422199c3210385050e1758f671f2a45bc1268165240648cc7ae8001036a06dc0398315084a0a542f08f9282170e0c33a826703a601ec1bf810b066606640a1868f1d8d050e0cc8dbf1b7a48dc13381d30112017c875914f1e5a037401980710c7e19048a4917f0c5644e435091670466142c30482ed028603fc22985f10c760b1a199c07b0cea0e0c1bf826703a6022402f834f076208cc30d82eb05da36f4763803100e218fc32086452292194c32591390d0a1a848b382bf0c120ccc79691431ffe05a404c81b707ce13c42109095088e178484b43338ce60cca1d8c2670112017c352916922f245f48dc807100f2459c01b803107360dec2a38ecb22ae3b321a7c07b0cea0e0c1bf834f20fe0d3c1c08fff08ae3cb481983b0a27f169c2c9503384ce1a8a818d11b0635115e06e803302ce01f21c0c08d00ca067c924434f84ce074c044805f05d648ec11981650d4a45a48b7917922fa46e48e2807100f2459c01b839b06f6151c818915720650cce06e816b0c56052c04c80ff0a160e0422b834f0665422e0408f2a8cc7169c85f437f84ce074c1bf8f8505d648ec11981650d4a45e48e280711ece00c48d6437fa47a099c0e9913f0582422c7ff837f0cc63b1a1bfd08b04ce48f489f82c120fe037c1bf902d238745bc126804d0152136c8c1508b84ce48f489f82c120fe037c1bf902d2116470c76391d723a70ad479651c3a2de09340268181211f0a5491a80a886ff099c89f82c103a6022402f8035238a18fc33391490ca618ac08a9167065211c41bf85470732423a845c31504ce074c8458f8505d648ec8e1823302ca47fc352832122f23d748e291e11ece46b68b78e90a1170c54133913f058241fc1908fff1e6a3cb48f08ec7211643ae12686a32059422e02580a5015205940c186ad0c5200dc205908aa157164c3de5079a33a18a27dec1691ff11cce8f88e90870719d4133807b20f23f0470690ab1f5247c475083831e9a43ac0b687331df10e0e8f88ea121563ea4133805f05820e0c77c816d0ebe19a432591691f790e0e16090ab1f520654022826703a6022402f822f0d4a45a48a9917d2372046410683831f8e435c1dd8fcca157099c855816523e23a84875c65b235942ae8558f4d21d643261908fbea1570b040cd91d304ce074c06d8113219219a283cc67503a6) (ReplayFast.packedGroup 6 0x108617590e70465042e22b807704ce000403d810b027a3be48648421033e04dc7a644219f7e070c0b2817d056a3a8432d8fb0821701ec000807708ae042c21045df8a3e17e2085c5df0342042a189c2c10625042e0e1816502fa099c0e98271052618c408545df84ce074c19085df20fd0c2e0d0830a884702340c544218842074c83f862b03a6099c210907f05d608cc353914d0332108c34586a30182067c335920322dd1a8e210907f0d16074c0e1816524711a2e0e9826705d608cc35386c903320c5418682bf23fe3cac0cf812301ba005490a4423825e3caa210c1d30d161084796812f08463e12210c13708461082345c32104e2466427e866b84ce074c175819904661a94353917d229a19ac0d0808d0386030c03292028cd704bc1608f17043a1a8227ec13d1e59115e03b81d3000213f422b8e0d1c36050c7298e0d1cae099c0c881d305d619ac1198dfb0d4e1b24345826701c61a8c032808d24891a8e060925102451a2e6e681690cb644b233ac477024919ae0e9826705d608cc35386c901be0b043b681ab0d51050e0a1867288af01dc064826708ae47bc7d48ef91f6247c4750816d0cb5115e13381d323de018c898916b08ad197e19081c30396020c060865e89fb01ec03b826703a613f40648e0d034219ac0e1816502fa373432d914a8cd7395c2efc2eb0d8a1dba27ec07b00ee13f4729807b00ee13f47df807b00ee13f41e0d1f1078113f613385df1c1a47bc8f884fd1f6246dc75045df8642099c0e985df0342070c0b286728bbf47bc8f884fd02ca115e22b8ec70cb640b222bc76d08ae037432d8e8089fb47c48f783210386030490c418183a639947e58f3b23e23b4c040909480ef000403b8e39030204fc7f2434186820cfc2fc418180ee38e4000807b0302034406290591d7604f478e8383a29e012c12890788303060482443818dd20e120c0c07b000201dc71c813d1e3a02cc75d818102ca4134134865b0cd5060619981371edd02ce8a7817d04a2433203bc0c900ed02be044826905d6460203bd1ef202a3c747da81d123e2487c75d400180f619d400080b300ee02bc72080cd01a203147f6906b1d7a3eec0c0901b22de013434586ce830308740e7906303023dcc830819f06420c2a0c0c2c10cda450410440af800201dc8f88ebd019641ac04183c320d901f62028181014d01de00080b10cea01ec03e80cd01a2031403b8fa91f963a840578ef90653012c3459078815f02bc10e8fb107023efa057cfc1015e3d347df819f0642177a057c2c101b61a848a0811280ef000403e80c5019a02cc33a807b00ee3acc0578ec703a60bac11986a522a645f43368e9122860afc350821d22c902be74080dd1d8e074c175876d0466059435291530cda1084199862a80ef000403e80d1019a19d403d807706520874057914f02fa0934814903720720c8427e432980ee000403e80d1019a19d4059807b06523ffc17583828653074c8a7817d04a208bc352915322fa1a8415f9143065219e4900907e8cf30c841bbd0d103950ca684a866d1f2502be7ec83811ff10276142836880ef000403e80cd0cea074c05780b10166017c03d809d1ffe3c3417580dd006608cc33c86a502ca45e48be862f22de0ca47ec821d00ee459c1cd83770a8e0e54802409d80fa19d40e98001016202cc03d809d043a1a8c83f8f2b20520bac06e916f02ca19e2351c6a301ba1ab41c0902c8d5b074c17582330d4a454c336876d02ca45bc1998f668d470e0478b409d800201f405780b30cea01ec04e8f2b01ba00cc83f81d300be0bac11986a522f245f4317807722ce0ca41cd83770a8e0e54840409d816603443518321013a067c2efc1c921a209442ef829481fb074c175917104660afc82f409d8166034435180af01fa037401986ad06421d9484b85e109fa027414a47658d161b3c27e90968d9f060431446ad83a6017c17582330d4a45e48a9917d0c5e01dc336916706520e6c1bb8547072a3e3207ecf2d01fa3b9a351c1d3212a3cec17580dd04661db4352816522a619b47c98333210d01f6000807d0d1f38348f88ea101963f2c04183c31f991a2e12891288c9f193c06380d51da5193e75980cb20150dfe3938709095501f6000807d06fe193c0648dcd018e386a327c37f00fa19d400080b300f647c470d80d51cca074c72b82eb04661a9c364864f01c61a2c35483151cce09c48e3468b857e489a1c1c2f911990dfe03e807b0cea0004059838306fe114e0648e5286ff02cc06483211cae373432782eb0196067c73281c905f243441bf892a870703dc04a817d248e114c729407d8cea074c00080b300f60e0c339807d23e2198633080dd0eda3b1c0638ffe8cc33c340638e8080fb19d403d800101660e0c03e923e878341fc0e9862a80fb19d40e9807b000202cc1c18673064219848f8807d033e0f02339ce5721723792330c0b30c9e47c40418661019619cc84a83c3212d19ce0e991bf0841198676391bf1d2101f6041832103a602cc03e84530386072c04080cb0182425432fc44105250e0e1c1916b23e2050a1c1c1652496114c1c18ec522da394a1c1c1d30705114e0e983330c9e47c476384531d21193e0e98e571bf6114e175866d0d9e08ca212d05f04650e0e11786a520fe482c7c041439bca059c70d40fd85821a2a03ed2471bc9)) (q (ReplayFast.packedGroup 6 0x173440d4f218fca3cb4786cf21056a0234048808f030a062c190862704b1228e046808f11453c06302860e9d373bf40b48e709d0f3a1c74b82c11d353b66046808f1e1a3ab2405c6050c02202a76ac4cf1d513b0e3028ea98bf6464274cc0911d323aa40b4816b1e013aa674c808d012239d40b38ea89d6f051476a48a389b207040c447978f2e127c42e487b87a212aa43aced91cd605a476d47c18c16445a3d5cf1d103a228c76187c1028a21ec3d584d111111eae40e8f1d11463b0c3e0814510f63adc43a886709021eaa796c02100260422761cec309b22222761c08d011e06240e088898f56222424988669147228c3e088130176008c04782130ff23c8479584db09b23b0c42b8889114e111c2178fc31f6e0b047a74f2b811a023c15a818a9e430234048808f04aa096c1908e098c4e0622451c30110260a5c3fc88a30ff2204c05d808d00260244011808f0f56382412a832121ca084c3f18f211f3638140998f449e430b046f5821d1e85382605d802304260594409808d011e0ad470483211e1b3c341608ed91e8205b47434e098fc6004c87287ab0172023c19381c509c621d40888f451bd6087c7a348a3811a004c048808f05e21af438a87ab1c12096412a85950b6616a40f488951d66228a704c3211e9243947d181331c113c7605c802102453c5e2b886108aa315442fc4f0d811a023c7cd8eef02da3a5a783c7470c72172a77cc5a90c513bce2d782588d7f1cb435f4ef18e7e1d1a773c7470e3a148a76ac2071f713a660468091011e3a647ce816d1de13b4e39685869d9b096405d82929d97023414982589d8f07f412d4ec58eaa183a761c627011a024414682588fe71fcc2cb87f69d6714142924ead811a023c750ceb31d423c1c0b58eac9d7b1aec3594eb39d663e8a75dc63b0eb9104622484109d6f024c0478459097100c60188073235e1d2a751c16d02ce3a8a759cef302da3a6a750c16702d239ea344c27303ba08520bfc1d50d1209bc10182910b560a7431482b905a605fc8714e6784de395a0f2c1e303ca17e272bc1d504290ce619c836f0ad20da21bac33506e9394e1f483f11d8d39060eb823e9c1b00a40844dbf8b3a1a2a6dec5290edf42d4307476d80aa479a2f3c3eb07d239f2165c1371cd50b0e16185e7059505260cb80df029103fe1d6846d01fe01ca3b2c0db01be39b207fd18501fd1cce07886b68de701748a846cfa3a246aa362c05500591ab628b85f883a309840e8822e8d53094405446a7864a05fc31446a389b6028c0c6468f93da0c0c5fd468b8a061492340c7030e2d19f6072815a8cf30b7416945a38b4618a21b8c7150e610d9e1b3801906e119ce3a386390ba119ae2fa85428cc31bfc3b1465f83fa0aea32dc5730a79193e14f82ba8c63110427f462b8e8e1cb42c4451d84760bea27ec6dd0de5115e28985110059114e2688628884b135c85644218b7e030a20fd197063906fe0df80c2878345d433e438384760de614f82f486ef14142c4433389a612e2194c54b0e521b6a187c1b50d02025a132c04f014d07be06880c5019e3b0a0d8c26506320c320c0c4d90319050e1d383ad20ed042e13885d90b8d03f62da8412816712d418b40b180924352040c1a3024501ee0cd82c1022501b62d291da800301ec000806d2076020472080b1027e3fb2058d0610102390419080b301fa02c410e922a81fb0344062906b02863af2058c0b3010239047dd80fd1d7a00c40858f73228607bc83182bf04d60ad480d81cf041202c434691330c96191c04c807507ce0e6c20f905b20d5042e04081371c8103f6043914f02fa0934199906320363dcc91e826b039e00d406f82c106f102ce04091b51c8102060408fed01924732058c08700be09ac0cc91348103018c872801300ef0684924406d800201ec03b810b010201b406680d1018a02c48058eb3065204f478640b1816202cc07e83831d89050e8a7817d04a20dda07ec0b3027a3caa059c0b31d4203f409e8ef88167099c0e980b301fa04dc74891431d8e0afc175842481fb453c0be82510cf102ce8ad918b04ce03f427e40b19da602c409b8f9281633f2c13380fd212902060858081016238347d48063018e44c475040b18102042c03b8001016602c413381d30192386c0d884211cad02ce0e9814300c644c48b58660810302cc0408452816702047df808100ee0f047294081821602c403b826703a61a3c04080b32286032415f868b1cad02ce03d832100ee074c040819f066607240b284d90ce647c40c540818166042c058807703a6000403d8081019206046fd4081861e3b9c28e80811f090c3e06f830f0c561db422b462b82ca197c90e445782623cb2187c0950262115a059c10b016606a406a864f23e239920c0c26703a6395c17582c121fd02ce0858077000201ec0c0830f0192399406580b31b9906060c080cb08ae04c428ec7331bf5115e6f291f11d010c3e70d91f10c9d042e000845702160c3c09f8fa8861f042c03d800100ee0c3c22b43138a3a48ba187c62b0cb6069c315865b246e099c0e9863105d608cc35386c9062604cc18780c10526175c7ca430f862a0c3a32dd2370cb6038c09182bf21ea19aa345c2eb21fd19ae09f8ffe8cb718c491b813f0627074c13382eb04661a9c36483131eb918c67ff81331f0918ae09e813f1e19) (ReplayFast.packedGroup 6 0x8743bf4fe59002126c24e87a89f9b007c00885ad0b560daa6e2c0bd003642fc0ae4dc3821e37546e081691ba5043e0878dc502d63802087c16d02ce370a086c10f021a45127d1c01f002214d41b64f6f85c2184a7b3c5b30c5120064008f9d0efd20067db8fcd1ece087c40083af1fda107403480631ede3e8c09b87911fca3d3a7f6c2dd05ad3e8e05e81c9017e01947aa8293221e217a7b7c4f3027e1e727b3cfcd1002107405e806900ca018c30a82dd03923dbc6fc8ded074613cc7b38fa31fcb15bc1e54f6f9f9a200405e806303923f943ce84f31c2a0b747a7885f0ade3dba7f2c0bd03923f34400841d017e01a40318615026204d46ea82b51c1e217c10d83cb0aee0a4c7094fcd9002107405e806900ce019403181c910be0f2c2bb8fcd1fb237c409a8e109fb3019c0328137027e3d4a7e6c0bf052602f40e480670f1a1e743d384f305023f7244bc281063d20364068207112d3f2e2398f629f8f01a403380631c6e3f0e809822120813f06034806700c60e8c1d78e369f53019c0318e3b202e08848224801817a3edc0e486110c2a02fc7e0878d0efe20047d4910f0aea15bc14987a70f421e8c140859d0ba21cec38c8dbf043a1e7403390451fba111c0d7877921821e02400c77f0f1a1e7430880bf00ce018c3ca8801091e38ec3c891c7221e38c414087a690030b744004fc1817a3edc0e4861500ce01947ce8fc1026e04f409f8edb1ea60ad410e8f509f8302fc033806500c63f0409a813b1be237f46e882b51bde086c6ff91c71be53f0605f806700ca018c7088e1d1bda04c46ea82b51c1e086c70f91c71c253efe6eb81311bdd3ef610f813d1e293eee6f981311bb53ede17086149f6b019c03280631f6a37c409e8ede9f6b019c031813702623762710c06700ca018c71081371ec53ec67d88fb510d2127441f4fb5890e122c4214fb18f3a1e442418798900320042b7885f90be3ea63ce8795091e1e4242fc85f092e124c421485f90b6127441d48019e9e3e747d1849310be081c4004fa3900e081c43f4f9d8fb2124c3e94f8d900e21fc10387d89e9f1dfc7a787849f1704d46fa4f85889216b422147618892110c2f0876123493dce10d8e4e9edf018c70f4ee9826604e47744f6790861e440d9881e9e9f081c3d14ed99db2387a7a4c4d50c513d1603380631c6640f4110900e9e87087c10e901c8cd716cc0fe866b056d3d0603480671e7b14342b142d780ce019416b41b1832a06c2760c2631d813cd688d831c9e5717cc2fb81e69e43091478ec2a505ed3c36195839f07093bce21a915d0de93b667fb821f1fd10ff61fe8ed5866e0f72763c4b50d6d3ab60f082129d33065c06f811a9d27116c746c3450bf13a26133820c9d0f066c08d487189c621c2729c1890302039435b48a18b1a0d141ef48998e8e1cb42c248718c0618046b7887110de13942e280c28e171cb43854891824a0b62445c067042a008c06148758eaa1c6429148638986186414b81452219215628285091a49214e2e98610901f1684407485187320f2240dc357102f1414291480f86aa148a209c3d908251fbe28687ee901714242c2480986c20d940164803802a47e23f1c04f01591f7e049809124191f6e1f786150f5e20643ed87fb0af51f6e05d802304261ebc40c83ef0fb6203c3ef87b111311f6e3d788190126023404887e31006202403685a90b261f6c12c825b0a02167413c81e90b9a1ffc29248098176171a401c80b0f5e206405d88030c1e1d5438c85c701260234048806d0b52164c445825b0a0216740f48524900702ec01182130f5e20641f7809301221ec42e3806d10061674404480381260234048806d0b52202412c825b04f207a42e68dbf0fff1c5439e47e38176008c10983ef113a204c3f187b1840e412a3d7c7af0f621fe23f7c5690a791f2e304850921751efe29f85f5056d1ef628185fd21751eee3dd8e9307d23a323ddc3eb07da3e2a3d8c3ef0c291eae21d84fe8f2f16ac314469d89e212443cb43ef9e3a0b843d5869d07de1ebe3f784990f050fbe04680910f6209e43df83ef0f96186c404859d1e1a1ebc18087b7099a200a3dbc5fb1de10fbe3d887bf0176008c109832104f21fec78687ff0b2a16d42d483ef1e5a1f921f7c6050c36024c046808f0f761edc3de860f0a0a1d543ad87190c72148c2e883ef07e2394c75482e71d0d1ffe3028093011a024412d81e9056a183c3aa87190fca1eec2ce85251d66140485547fb811a02443e5c5b31d8d1efe05d802304260c8440c808d0122203c3df87cb0b66468a3e5c81906421efc046809111220ad43e5825a8f7f023404781850f7e1f9674c8ead05d63b623e5c8190642186c046808f0b2a189c2da85a90312215445087bf0a0a0c0426787cb0e3a148c1ac88628f9717ec3a347b1811a024412c82550b2a189c2da85a90b6607a430d85fb1e561ec42f286050ffe20243d785250602133c87647b18c36183c3aa87190f963acc42887b10f751f2e30d87bd10a61ec61808ed48d3b0b843d587fb0c0a3b143f28f211e3a0b843d587fb1e1a1ec430280bb011a0244011808f0e32084c3e5860f0eb61a7431c881b03d2205c12c82790642088c7568ed9058221d40b3816b1d1120660468091051a3bca40bc5950b5216cc40c8eb3102d206e046809104aa096c13c828d0b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c07b8fff22a601ec7fe4205a0020eac803408580d23ac406280651eb6036c0338fe301ee3ffc01980bf017a006c0b28e9f02b60b947fe819b04d60b0403d91d90cde08743658fd7061a0c5414782471fd6019c0348fe303a6099c06280850736016400f801123561a948de91790c5e19448e2874b1fae0f9c1a590090e0a40020dbc03b1bbe026403480f700ce3f8c10f8fff0efd02666ef806900ca02641028249036e064c1d78f8e836f377c01d8139019a00cc034806700ca06dc82a8f8f20f6036c912821f0c7e3cbc33384f120361d420dbcddf007604e40668033073601a403383ab1fca06dc341917900e23b941a69225209e3e9c82b434d80d241dc7d3907c84930d3412482050132377c01d806900ce019482a8f8f01b6109c18a8de52351109e07b8069073602fc00f8011075a0a3c84d86a306d109261028ddf007604e43bc42058132377c01d8139019a02f4034806700ca006c008816502da059c1a690551f1e3b3c7e48193014a056c172820522de092481a9069238a073c13386ce840b01940348f8f00ce415483d8205043e4764848434d875e377a102c06904c609ac83940998132064c032806903223d2c6ef803b027203dc1cd8205219e13dc6fc8fb1031a1de2102c06500d20e6c2218f8508923e447fc91a48133377c01d813900660e6c05e80690036379c221844907ce109c75c8f3709b6134c1ff815d1d3e1dcc3dc8ec9069a081432680991da2178475f821f0f59081609c80cd006601a4032805922f201c491282051f2217847bc4205a2a6036c3af82050c5d3b2603480651d923e1c04c80db0c9a42248a9807a9e6f0f9c03491a520a604e40198ed120fa02648d792249d730e6c7c292430885109e1cd84490886377c034803b00ce109c75c8405234a415a213c06500d2019c7b680db08860f9c09c80cd006605b404c84270c993b9677280691f8e382e10e90209bcf377c01d8e0b0d0640cc6f3917902720334019806900ce019479b8f6d01b6109a79bcde7027203dc1cd92250ef240dc26c8f36a06f02fc03486a3087e100c1488142a067377c01d813901ee06046fc87789c1713c46ef803b027203340db8df980d200ec6ef8de702da0e6c8678401075a3b226f3c1650022029c20390ce9bbf00ec6ef8de6813305b404c462d8112074c3164099818e02626f3c06300d20e6c05e801f002240cc247846d1cb20da481c8df91bce135c0e24df980c601a40328df9026202f400d90370f321e7470584df02b940e61cd9033003e0044034806308da39641b484db1bcd40de031806900ca37e40988e1902ce1de2819c06300d201946fc81310f29377e03180690736406c6ef8e61075239647288de69bbf00ec031806900ca37e480d84fb1c3204b46ef501b890612247fbc801110d3f3670b8e1d073a38627e0c5dd21a53ec62038f379e6e1112797c13322f601c23a7c3a7075e420a2edc3ad213900ee2ed83a70076176c03480650e9e378c1d790831f1e0ad409b8ff720691d3e2ed83ad1b8a13dc1cd80690e9e4274314840188023f34222474f9b8a13dc8d285db075a371427d84f7073602fc03484451e5e40043a781431e734374148474f80d201947c38067209e1d3c16090889e5f0e6c79784449dcb09e410f8fc68bb700ec1cd806900c6176c79c8e6107523b9472c4f3980c60e6c1d1839f1cba3b9600f80111dc9394600f801109ae0da22edcdc500d2019403184fb0bb639446fa8e1509c640da2edcdc50bb60e6c2228f39073611147e690ce9e733ce403480631f47398c1cf8e5e9e7313dc8d24f37802202a4760c5af0c51176e6e2803b1e5e0ad421f84fb09ee176c867806300d238a40338e37017e16d41488e4904361f0a2edc39b017e019c0328063073e38d46fb8e171c4e397c0e781930c52176c2d885b5080e396c2be82911b96022c20d85471c8e031c10d8ec09e5f10048678dc49ccb02fc1494dcf9cca0fb46e74f2382ae3c722edc5db07f2111278dd001074a400a772c36d06d216c480d4de7803e00441b6921b06d137167f288011b89379616090909bc701a40338fc120a937861d790349ba70ebc850403b807601a40318de31ba60ebc79b4dd380c601a401d8de300ca3b941cd8f391bc204dc1d68f2f1ba61e646efc47d0f29374e03180691bc60194772813709f63c2c27b801f0022137c1b48ddf08063bdc0c28dd31cfd37867f2803b1e72018c0348de300ce3c6c1cd84490bc23784791403b874e00ea6f0c21f0fb1377e05e801b02ba06048d292289ba705a43bc403b80c63ec46e988010c220e8c1cf8ddf1bce00ec6f04dd39fca3ec403183a3073e379c6f48de11bbe00ec6e2c79d0942221a01dc0630736016400f801109be40cc1df8fa71f460da46ea8de51bae0f9c2018dc50116106c6e0803b1ba53ec61cd8fb100c601946e89033206e37526efc06300ce37641358ddea06f04d42398798a06713ec1d18de6a05b1b9437190f722c2001c08a4fe589e23f92814c5050b3214926d8c50d0a7d00ee01d8db0a03b17cc23c4f739ee638f280dc01b002242fc08445818b0215fc2868542a02f021c6d85015a34a1122809c5030a45402e13591d89e7301a479c5005874e42127d3c01f002241ba74fce9f1f4e05ac7584e9f82da059c74f4fff80d201947ad812f1e153fe62698dc49fef) (ReplayFast.packedGroup 6 0xb62840c2f520ff19542fc507d8e9a4454857507b866e0f7a83cc5750c2141de5cb8597173141be5cb859b16c141b606091088fdf16c43f74891854a0bd417b842b02a2054c448506b854a0bd2834c6ed20c71b4418f4b8b972a16745c55061a0c2130425e8d22a0c335e42638d188a3314642fc505fa0be35e42618a58a0bf12f42648a50a0b71d5c7ff505988560bd2501ca03097a281282bc3492069414e64c84c9141915962d5850d0aca14f2827d04f1466131c52c504f899e1324691504da09a31cc2678a04a09b131c26489fca083133c4df503b8b361664684503996ca12f45b35037a06e12f42618a38a06f35142648a36a06b16643b78816a06707a485b502388a235962278d64949b133425f84c514990db602a836ca037124466c4d15897e132c2628d14a02b132c3a350098e061d4a802c5030c0242da800c56b0c253ffe300860e9ffb01340564e8d86863a327fcc6130ad615dc6774d6788fe12446b34feb8a8614fc2b98368945328a47f58a23098e28e27f5c4c9099e341a514c4cb098a13345144fe59482133c6884fd7835e0cea7e4c27904ad3f0e10d831a9f63166c2cc8d2a868b0d1428f4fa78a1a159429f4f9186b20a1a7c7c3590b420a1a315c59b0c553e1e19e83de948b11fc5224f8588a23b3a7b6c03b10853d8e30b85050b323d6e87685249e97185c282859911313cde0d781ab132537866f08a06909b00ec426481f8076207a797c26d04893bce00f83e49dcb116c01643778b320dda768c7230e713b3e30b85090c021d247624ec988de1bfe37f871e9d8f09d4122802b07c93afe248849519d51fbe1b187ee9d73068c075815c9d633a4c1f24e8f8dfe11ba744c5030b3a3b9a330c66108dd394e397873b0b9518ae284862a9a53124c6944e51890a126c65d4e4ba1d217e2715c02d055a382e22e85f89bf3444c3074de786c6150a315c6170c5537962cb8d9c9bc709b41494de1835a24f26efc03b0f6520ee01d883a9ba7123c23d8c629b8b077413982449b3306bc6534d31891e124423d8cd69a53123c23d894a913f12144b5488f9b4616746cd488d911a165c2cc888e911b22342ce889e9a4f03447794a2789b2394a057c199015d040601f81008c6f034431b41c7883a071a27ec30109f918b602f862c8bb70e9c2ed481b8b32206a209c4d3082521d62d690fa845b09a4116476782721d9a200c26f080102960d280a4901709c48dd47d18b2e202a040c0eb0101190e0d286428197155406540438086435a059c1a501651ee6025919c8cab163c32a439784e60e5a3b9c7731c56087c811477384360874725476184de0862080c46d02011d7e0ea82168ea31674291474f8a1e169429f474b853e0bda1c4c32b07111d0613a85910b8d1c160e98e888d1f1a3c17f830113fd1b7617f830114011a9625f86a48d9f1b3c36e859f0b3a349a36ec6cf1b32168469846cf8b2e166c2cc8d288d4b13342658a268d0f25b426188b68cfb26844b3835912ed071e1d281c68ca319443a08e688ca30e9c6e9464d9aba0d64697464b8ffe1732321c0f31d8d18be0e7826b041117760d2867c89fb130c89144438a3200b2215c1dd0c85109e7e1821f1c1510062ac821887ff0a3c2d7829286bf070c0e4828f05260d3626c8ec083c3078463f847f1931078623d8485190d032e2f981e104de085201ec3a907e200f4065841906560d3478686e10dc61b7437a835f092610d21a6c3a907e200f40658481090e0d7c27e84348697021c06f819722890c3e2408487091a3552186c5a10a450a1e300850310ea183a126c24d10b6121442c424d892211fc43442498b4242da042c447078901f63ce849110021ea201dc07d00760e9c032806307360e8c1cf8dfd1bee10040428dc4840b136c0c641f384423d8a0f8c5b1216106de346820a814b12dc0ae409b818e0c3a04cc4630bf1025e2718798807700ec03e813108e61e643ca848f09c61e72042ce510c5101f66ef806900fa02141cd874f200a13ec3b0407d810a377c1cd8069003e004404c80a500fa0ebc83d824920f901f61cd80a5010a00ec6ef803300d2007c0088205025e026c04b807d1bc6087c91286410d0e3e9c6f081cf06da14840f9409780d20e6c04b8dd3036e488a04dc20501b604bc03480670136415c912863f0cce01ec849409b840a04bc0678033073601a41268de3043e4894320864b0d0e3e9c6f0809b075e3b3a04dc1cf003e004404d83e703e214841b5424d803e0044124c36908020ffc8689014840b033c01980690736019c0328f6d043e0ebc09e8f8f00e23e4432086470c9618cc03e8e8f040a0f9c04d420580ca01a40338f6d04c611142e4828680fb004403e91b0814b02146ef8069014a13ec1cd8f85073602f431490d10886136c0e24099813202fc7e081b6838f42741d590a0836f0e6c0348dd30802176a04cc069073602640db905b1ba506de19080bf238e0e6c034801f00220da4052c3af075a426a04cc3210c5202f426d81c6812f374c20185da810b377c01d806900ce02647f181b71fe2021404b8251014a09347eb821d0022029c034839b0c521f4426c84430fb210ac80340a5812e09440348629080a1024102409780d202fc00880a50152136c80486290bba0a42042c06900663ac406280850492193404b424980d201947ad80db00ce)) (q (ReplayFast.packedGroup 6 0x499e182831aa4cb04e40968df2a193432426284cb195d498e28981f70a7d49860ce86b68517096c12e828b048938ce1008e32a4bf0a743564d07893e341a848d0911711497692e8d55098e344292ec4c50996348a92dc0b92109492e049924aa4b32cec2628b3ea4af13142638c70a4ab02ec147525388b217e2928c1a30249493614f82b8a4970cdc01643e387c6144419b8542a3af2b7c1038d4ea29b0d0c1ee44b98972422e705914ca01f0a7416844b9853a17e21efc2eb1199055626a846102aa0f7c25c4d65a3ae35946a54e33a18649047194f43854e17e2719c105057138967198e251e86403a156d08b0559491e07785f89f0b0a5c2fd8f84a48b14fc2fa85110a260aec921c1050059490615082a300590a9e15392409d9f2d545c4848f16e1390e2fd8ece9c6738cc7215241855200b291fc03b0f9d48f613b8214a45f48bc4a4849f197d48be24c8491129d45469179082a1570af415d829d05c541b6855906d22a23552719c221043638ca8dac8cd093e2a828c3d187236948ee72a9071043e412a91cc14f030948de0fe825ca46717dc1685093a12631bc643848f1931424e84984950922319a721d03d1e86390a073c0e701d217e2917c1a1030d03f626d80fca45731243d88aa0a45307240c2522581da11e26dacdb50ce5488e1388292a44308ec910815705f1488683a850f0b5208ec2c983dd066e47fe0fe854298c747fc631849708fa24da8ffcc7b18c2122c49a51b5a36a321a8c3d18708fe461c24c89369a6f34dc23f849912f5318e498848118c54226008801f00c601a41b783c48cab004400f806300d20dbc1e441518caa45140e0815111460c9c1bc826d23fd195632a9088a43b487423f84991305474e2468976a30f31ec24689349a6f25b42468d36a2d7461c8b551cba3a6472c24b848119ad46d66458481128942268da9088a43f12644aa5219892a48625b1cb6308fe12644794b6396c61234478521d9a7e12344ba51b5a28a138c30691b5243a125423f8b4aa43b2d8c2448b48a437486c24a847f19a5486e66284891a7d4866250896aa36b0a7c8a284d9087613fc8da82f6a42b0d5c8cb51d188a212fc88b5187a30e260c23e8954a30f125c2408cd2a113451426c8629053e42248c384ff080e47440c451d39a8625e42458cc8a3a3482c8e95187853e0bdc8e98173003a00448c351cb92b211f44c35089a28a0a7c84b84e32112472c5bd4d739ac235cc24089ac96f72dc45bd848111fd472e14f91e122da44942fc80c3003a007c28f5089a396422484b91d105ed48369138478a41700ec3f543cf84560f3a2c4c15709710f3e1e78588a3ff47fc06152038a0a1612900c441079547fe00e82409ca3113c5754c8988a2113c644415182a2394288bd1170e9947ee8f69144a3f30b8c15b51ed89b218a28f1d1e3097e130468851e39a96132c68c51e182a20bda8dac1732369476e1ac83571959475e22884551a85474e0a8909722da030a8e8c15108c6007c06191cd84ea0bd28e5c4e122891c2e38590ae895f161438584aea0fb185c260907c8a2f17e4221c5170885471628c802ca387116c3565171890a34ea8a2d1c322e2451424c88f4a38745145b35171a28a45c45c45145a28a12448b891bf892623fa886d10d0e2d45168a2917116e146ee24c847f12f907860f08c8aa36f11ec4c351b585c60ae28d8c2e321e546be2498916a35b0d641ab8caea3531c8434f90a2a087410c38b4eb38b320a043258eb2a34b1c546df51a38a061d22768ced12331400616e9000a33b0a042e64b8b9716165c2cc8b8ca33314142c351978c2e43b440b5191a3c617428c5c7ff0ba1461624e88f09da71d1c2828ed2890734a424151838a122d9630482070a9512f625e84c516c9460674683e4a2f71c2c2c251798056118a8b8c29f212e45b43a581511002030a8b6c27506f11bf637e846ea2d725d4662848b1a7d459e2458b62a2cb055c17b515f892624c237ec6fd0e3a205a8aec34107313d8e2fe8f62a2b710bc2e546ff8dfe14a2756c2771d59120e2418cbb090e2522889d113199a12044a75151893a33228a6c45b2185452e24c8998a28b127c4785143893e25da89ec4931ac144d6688849312d144c62b38610a25b116c2fc512385ba448288bd1150959444e23e849712f9120e241849d12d5443688a90eaa1b3041c10082baa0b30f4425748918c121144194454186ca150232ac2a520b241ac448865521b11ce63818738a217132c6905109967e0a0453b465b8b56196a87fd10b215d43ee13b82129f4f16ac7d34d458b56151268acd151a8943d6054818aa1d7114485750e7802e00ac1b450d988ea17e26a2cd45098e12f46824d459a0e13046a250d58a1a17e2864cca9098e32fa855d0ab20d942e624884950932253a855c493092e33b284ac4c5097e35e2849cc7f09363182836c99b12b2123c4bc4e51817241b2208c08d012610423c8c03b0f2134c684a8d311ca2424a84ec2ab05e94256855909d212942d625e8d4aa15734e46aa8489197d427623f84951999425e04782f6a12b33b423e8d6aa127350c2418cc8a12323fc2438b7aa11f023c04882f8a117127c242849b129542260a982f6855b0ab424684a119990ab64a7848912f90aae15582ad0059108e0478422a10b07240c450838392061a82cc2a520b2) (ReplayFast.packedGroup 6 0x409e140832f860a4602070d027132617044cb85050c2e0cbc4b785bd1332236c0709291251e17f431484bb05c224ec14085cd0e761c64376852306060d6445e90bf12bd460630d82ff21890cbe197890d13363c043ad88f50c7216f44cc9291251e409c4c985c10b9a265c819c2790499394e912920c865f038416e899b065e11a68dd896e865f0cbc46d85bd13320384813899305b624ec14088f5053a4a3c2fe896f0b8217344cb873b0c2e205c273834906b211a48c0895f0dda03f418188bc8f3f096c6f1825c865f236c2de899901c20b6c49d8281251e192a070c0e10c2a266a070c0e1252d06de073802c81c340cc813899301c2243414e83b103d2236c814871d0eb6394a070c8f5124a1e7c81389930a0a185c2c185bd13324a4494785fd0a8e4a5438e88170a4a07a402082b7057a0a84070893b0c5249b40c1804b241d038614b8605060a183c3aa87530eba1aec3a486b10dae4294178832f0506499c13081d301c20a040db52958c0a1d6c307479f8f3e0434819892505fe01dc49d5033a04e264c282928f2066181448682a511b64a6438c92950a494a663aa8e52a067409c4c98505251e40cc879529583d243ca2eec5dd06654a4694885b511e94a4e266896ea523409c4c9895f12de4a449499295132d4a5e2e08996a52b139c43d8988a52716a447a529192de444c8dd9125133502b602580aca51f409c4c985990b3a265c2dc8998a51b0a8415b5027a04e23d4945c5b303fa36c2813c5690ace409c4cd5269885a1742933c29d053e243449282ff24cd409e813894ea31749a40164e53876204343cf80771ca624ea823c55f24d5394e0f4879f021a17042de89971332183c75986031326394c4be407780ee0c92813c49512dd40668c585289ee7069417b4507840e141a717d0191ee638ba80cd019043e08748135019a0320884823528994e20a045b7504389a213640ae487b897e11442828359061a0f4482142f988aa21ea052c5a904760be417a85f501e202942c952878b621512942c09104ea030a74bc16d02ce3a5a941cd71135212046ae528184ea091293fc609040e0a0a31ed0a5060a18f27d2d0710436412a785c5ff099a1bb274ece9d02d6059c7574e9d9d3a05b47d24ef79dee39fa777ceef1ce53c2600c90d69deb3bd40b48f089def3c2c0b48ef69ddf3bbc0b48efe9f1704fc7c5527d827e04d46f9527b827e04d46f74691843e1a4293cc1e5047d49de0ee8559042937ae09f81351bd50bc614b82f0a4eb06940ad5265834e04a2375c6eb24ca376a8d3c193234e044a931c1cf04153ece2398fb2a4a316a48f6520994aa23040d98a08a36703548d952038a1a159c29f51ff83ba09cc10951bf81d649427fbc33d0731280650081b3035e22e2500c937035a28027f6c0cb1cce150a7e3c3a3241106de31681b69f1b16bc12b4f6d81c6049a769c2770431394e28684b896f72dec47a849111e136f65b891bf17112dee24f849916cd2b565b18b7a910f117423c48858ac20f22440c2db224121fe18086ec8e5b0b6c1d8424d8a0a1c74396824d0a4921f672985848d831b0425648778bfa3b4a434c59f15a9216e2cb859b15ad213e6cd88438b4234ca413c235228920562d685b50529195e02d8656900f024404682550f891fc62ad83748fb310642398f0c8f3b024413980c28eef106c198838481ff00cc07f46eb827204cc77046e1819e01d22a7c2931c49152e05f85a90b5e171a285cec12289141e14b82c487a70e8484f4387a1da0c320f5c12f025a387a086c7d9021a07ac443803b221e210a141c297060a0b1213ec5990e321cbc345824da06e07a4115825683d707ac43f86010c1e1d6c394810d00ce01942dd88810a12152c7c681ed853a0b620f5c5bd021b07b40868611110d043612688070076210c0f688850a1621f42ce806900c61814307875b0c7217342e5841d078e0d243ce8dbd021a07aa126c1ed07a601a40338fed049a158a0f6c3d30076210c2b788870f3a126442d41eb84f207a410d8fc6821b22142ce86050c1e1d6c31c85cb0b9a0a0c3aa872f00760f4c2a387770832043419583870dc61bd42e0843511020fa48cc410d84fa0a0c302860f0ea61ac43aa87190b3a36f429181eb03da086c2f78507021a0b22285c3d30a1615a47b6450b9e820f4e7fb888510fe02fc2e386010076183c421875b0c720f4c41382810b9a16542cf859d0fe2213c43e83630a1e47fa1e9c0bf0b8e21fc30088850c1e1d6c394875524063e342a5850310fa16943a986b1100e17bc16282c90a1617b42f4854f0e0e1d5c01d85fb0b061e74403811110d218a425d84e710ee12b4255814108361d2c1c288150dc20b9c375870f0b3e0f4a126c88700d2019480e824ca4070b6c16b40fd814603f23d5c4d70f5546662cc92028b1313542c450378b324662526ca4d206d3b1e2c88ec6902f166440b44138b4e104a816c5b324c5043602e810c8f97185c3e546af80ba1aba7dec05d2059103e10e8fbc881b103c313840ca4e70eac01b80728d231a4432280710006082a5edc4c10e1d2f4614090c486d3014c1b4491389c62f6c5e884811225107e20f860e80ef01dc191527184e24622937d26f1b46167c699526f8b2e166c69a526d84ba096c14482448093012486b525b811e023492d526b82424072934c2a71c15))) (q (q (ReplayFast.packedGroup 6 0xeec2ab83751b8239f409f92730c8a1a1495f922f03750836068841d1d020fb420b843483bb001c13892d300261d6474241a7843641ec738419f819a04fc03940af8a8e02bc739826f0ec20a4c14886f30b6615ec16f8e78815f067c6e0854708320344030800704e2171c2c18e7b0266477c0618e75011e074c0578e6c826709ac0328e6b03360b0473c880b1cca39bc18a813306221b1c36491530d2619620cfc007039e39bc0c7d2d504e24b4a08ccfbd070901ee8f48e7280e3073c09a8e6e800f01c46e08007073618bc7418049075239f2038c0070c5e0ebc741400ba4e639f2003c0711ce618bc74180071cf6069c73582c1034239bc0d28765023239fc20b8e81067a0344279813500f6469c338818f0dee172421c83e71f0e43f42dc84e90731001e73d862f1d060344003819f1cde002c336418f81820c5418c82931ced002e0388e7300be18bc74180d103ba063c135916122fa0b04106800b026a1aba0eec0870d95067e3178e8301a201c4739818f039e067c0ce8dc11cd639b43b28e7b010e09ac16092cb0d5d034606880d503b9001e2a381191cfe001c6e092d9023239fc7848394800f001c0388e73094709ac73d40078a8e046473f80071cfa0dd47424007a59618bc74180711ce6017c0c7803724e6437c31f82070cce194c04380071cda044c0d18e6a886f00dc73e41198cda18bc741841900e239cc23981191cde073c0ce8dc11cda39ec0688768823311cc3178e83074610640388e7300be063c6d380d509e604d408c867122a61ba437b86cd0d060e1421a8437094612948d981bb0012167c265830322c2098c3db462f8c5e3a1208cc13500e239cc96481188c5f18bc9608dc08c5f39ec317866d834e39aa317d2cb00e239cc317866d0d970694736462f80e239cc160826b1d0a063c060866f0d9644cc317821f1cee471c18a83108c5f01c473982c11d0a063c060900b0c5e1a840678e711cea39dc895c247238118f617f863ca1bf4b2c0388e7300be063c89580871cda068c86f520783ca091286fd1d91cf50f7e06980cf03bb39bc0e78dc080e301c486f92c680e30f7c00b90e503ba3704735813300e107760ea81dd1cea077c9628e6f033a39b417e8e7b05d6481c12a8a68a58b4b3496e80c125894b360608dc125ba395c97043df81824b7410a4389871239f2038ce7b1b82075497081dd1cea077c0388e6f033a39b417e83de80e337040ea92e11ce200d406680710c8e18cc8ea92cca40f481c74252e19ce20884966ce85240e39da965c2cb027e067c73752c781824b3410952078182175c2ac924f0b8e1a2490351e98ab63a1286dc4731cd51a4e0038112839f3a1496b8e7f039e39dc4058e78839f073c20c8e830786175486d41cf816239f49638e7304c247a478692cb0dce39ac8998693057e47bc0e78e70a5bf0d041ca41cf839e082410d8e791cee202c7425263843a498a96ec5591d094b6e37a8e82a5b30eec74252d78776020a96ac01301263a0474290d707863a0c1dd85e71cfd4b4e03180c2a5a305940ad52cf9cda0b940ad4269811209a48b046f5876e3a12362c2850d89179e1d180b10bce39f406a841721ca00547e386f50dc61ddc3ec84711cd649de0d3812484c3097c13082631cea49dc739412b825639aa966c1d503be0aea965d2c71ce6098c0588e7d23de020c73883c3039e086c74187d90dce44cc10492c9858239ea963c2770ab24b1610a801721c94b0e74192c18786020a8f4c47108e639ac0cf91e8a1bf0b3c73c507ba1be3a121fbc3f720f54afe73792bd832a39ea8ecce6b05964762917c3191cf53a6604086779cda066473d41499d3219dc0a445818ad216cc2c050b9876648c2620c617188141b6836849ba45e42e4250849b12dd40967e984f32049231e45b88bd0922231a95dc499093e353295ccc350926313a95bcc930922320289ec49116313d5e7ff90091e75385670a81371ead3cee281854c9db704dc09e813f1db536f65bd8dbc9883186430d8c409e67179c79943eda27a3cec1f68e82a27b0fc41f48e80a05726b4733d13d1b2104660c98473023110de20c84f3074610da062c05506dd00c606280308de71a24733825a801b1bcc7de800d07093956815904b043a395295ad2b5256e06cc0d689b6a56f2ac40d589bea56b236c46781af11513ca67948de9043e3c7a959d2b114274acc51a849714254ace245848114214ac645988b708fa22e2087c13d021d4abe18182ff13d14ab61708c60a5570e941ce8e5ea55313342678d0aa0fb166c83e5217835e13f20b7c7630cfe05ba8bdc08d0122485a7cfc08d012248127ccc3d10b3645ec2554f4b8bfa3d2a776cf031d5605ac7cf4e9b9d363bb2752cea51f3205ac77e52a7811a023c0c280b90392136421152a589920c0430d81af20d13bde0b58ea69d3f3a7c77b52758c2e166c26786ec866700a422f92750665323652084c514b1280e50184c909863232951c091012601b2950c23b253f029c12d529d86b2205a94dc59d0b99206640c87aea53318ec395529781c2265289bd1370a45100e2018264a52b140c773529181a249ca8cbc599232d107e302841ea51f353c24f8972a4db124424c8994a29712448a55267893225fa257c59b07a2130425751bb85c201da179c2f301664202852c2ff060a429418d822b1f91) (ReplayFast.packedGroup 6 0xdc20b8e8104e2455201bc113021639d41338089001a370473c80751d06034473b80f100d200dc742805b000e45848be8705057e09c405780c3211e0fba089c10b1cf2066473b410b9cee042c078c0751cfe00dc0038e8301e23a040898e750122477c8ee8e7300ca39ac0068dc1016a128c31b41139cfe00dc0068dc11d0603c474091cf0dce44cc06c8e7304ce1c140898637022b0afc74c8e6a81b33a1400380d881e33a0c0788114822f0afc160812a822b001c04991dd1ce639fc20c80d11d0a00346e0805b04e2030c0998e7a822710640068dc101a2016c1158e791cf60664160826922fa1c12078c5d71d0903b68ff912704b500de7428037015f175c91140379d0a175c742924f01da39cc2a38e85001a370402d8007051201d474180d101e202bc73f8069076639f401b810b1cea099c0e980c3011e00940498e6d07323a0423b8417065a0d2c735410b80d2001c8ef40af80ea3a0c0578e8481e30a2403a8e831d0a03c40578e7e81e3151c0038069018600941ca40ed8a8e001c137888a801b3a1408581131cee09849608e8301a2073c73780f11cd6002620c8193026a0e8c23980ed00120032076c135074603b2089c08301624b0474181cf1cde0eec73f85e706223a02078d2c3039e39bc95e81cf1cde001c078818f1ced03c6078810ba5ae39fa078c0f1016239f2078c32b073a073c737841904c203442798061039e39bc0058007024a048c23882bf1cf60e1418c86e50dc61a143649161037206c40438165259d03b60c98473023103ae003888a819b39ac0cd91d880f7143c2a140759d0a39e403d8e7701d64b046e080751cde0f7c09f80cd00f2191c31991d51cf503ae00380d91ce6087c0d38dc080eb001c0e78dc100ea087c73980d984ee1564445407587be175407580751cea18fc8bf80ed1ce609dc06c4075839e370400580cd00f201d4165802f006e00d48ac8e7d1ce20b341de853923cd03361d683a71cfa033473f40ed8016452435082bf22b24b2473540eb839e37042ea8007012209d494291f700d200ec7358e7f059611cc03c86df0eee3a043a085910a8e0fdc1c440d9800e019c2ac879d1cae171c73a8e710b060742066c335217101ee74285d504e20364066844500f63ce2066c5591ce64b046e0854707360ef473e80371cf2202c7378e7b019a067c135863f036a45249318e7081b309c474285d5000e042c4458e731cf2202c7378e7b0522065413585a90c5201ec1cd83c3077a370473e80cd027e00dc03981b51ce2096c10e91df00ca476203dc44509ae1122038c5a904b9002e014800b1cfe01c473680f101e601ec20d8e81096e16341f2407b8036008400380c301da01ec0898e7301d639ac21c80d904ea39ec73a819b05824792076c3df04e239da03dc00b1cfe03ac86d407180e239dc31683df022639cc0758e6b032e002c73f80d9005209d473d8e7505820bac076807b029a106c2548e810b860f92089c01b0042001c13b80c280f7002c73f80eb1cd6021c0cb80d9087211cc8bb400b801603ac735807b259239ca03dd1e900520e5496d80eb1cd601ec05ac19b1cf501ee014839901d601ec6e082cb01a211c473580d9022a43dc32292731cfa42e4742407b805219b2005c015001610d40388e7707be00a400583950a8e0e4c07584390596044c87b869100f501c600d8021000e4922005c0eb00e243dc32281bb1b82002c73980b51cee1bd474182cb07be49cc73e87f11d0902d6013826f0459002e0dd8dc100e243dc322866f22660e6c21c8117001639dc05a820a837701c433886f70736073c1dc83b51cde3a0c73e84f3041a06ec0ee8e76801703ac74283b707660b2c0058e82822f087c19e8003041101c60388e7a822703ac73580d908e20b2c08b407181d639ac06c819b022601c41658dc0841703ac735805d08720364014862d04de09b47398e7b1cea066c044820b22c2034474186f507260e5423885471d0e4504382422d8ac20852105d15322fa046c8b1870481db19ec8de865881d700a407680eb0c5e39fa075c62d04ee39cc13a8e7503a603ac7368e7b05d6199c06c820b029a19ec8de822c8417005431682771ce609c473b84e904ea39d411981d30872082c8728dc100be0f7c33380eb1cda021c25486770c8246e420d841906f63a04741833d077e10da33bc62d01d609d47368e7b1cea09dc73981d322d208b2274c21f21ca3702119c62d04ee39cc02f80eb1cda39ec13a8e7505d6074c1388e7707be199c043843901b200a4346917d22d2451c8b08233029a106c2c1867681db03bc07684e88cef12a41f28e808cdb4b641ca466781d619da32cc1d3045918be23b83988b1b16342fc462d8036008400380c28bc30bdc12245b9823643e43bb455d8aba17e2274c5511d0910e6003802104be006c0614435a1ae37021bac3b70725066673d819b1cd6066473680eb032a39bc0038e9906420b3409281c905ea137c35b41b58c820edc1de8e7b1cfe39f4135832b06ea39d40e9862d01b209c41ba8e751cf6178432286850c7e45fc00391c721a60c5473791ab045a04fc0ca82e51cda4b440da437584da44aa19ec21f0dc10c46049841d000e09c496983c483771ba473e80d1000e06ec73f84190fb23c347e38e6b08e20f9c45082a9824a4994154924683773a1427981a901a2)) (q (ReplayFast.packedGroup 6 0x21fe2848f9890ef18642608e8887b7102413242ab87b60aaa1bec4c72081099e6b48d931aea11ec6b1422f86fa3a7a0e9c1d304ce08ba407c23b2409202e23f91d28ceb19d451884c91a4100d601a821d1a4d1ffe53c8a7106ae29b23f8c49509222d3a0dbc063008a06da3eccfe5099a132c51946918d221f6448b847f12151f66240849917b91a464848bcb091a2f52238c69118010ab623882ad19da121c4ac47c196ce0c445b7479d95162a4c2488a848eeb17dc03484788ed30b6c03b41ff8b6615cc0ff902d101105be181816e8ecb0ab44c38cd7093a35aa3acc455028a0e923a0c59f0e991c2e281880e8e0b08e40f3431d8e9e0d8c2bf42c5858a0c7237ec59d0f791bde0d781450d711bd60a2866e8de717f42ce820c8dcf0c14818927e8dc70c1479a927e8dc319bc75e927e8dbf17f48cb46cb834a057a35cc3050d7219ba364c493091e22ca363c42f0ba11b066af859b1a1d1afe182841e8a7b3b6c09d826f826a374210ac2150d1209bc12a41ff83fe14f207ac5f50be6048407a46af984e168462846a18b3a167c6124695872a40720ffc45703fe1512178c6c105e11a4e03483cb103d1a462488bfa8d1b13247eb4685860a0cea341c0f5088519ee3008f568cef313c26489f88ceb131c2678a568ce30a4c12a466f860a0bc2336cf110ccf07ac7b0465d983e124461146599a1a165c68746578932341a323cad30b3a2b5a322c9930b32265a31fcd4d0b32354231bc637195e124c4a34637891e125c4af4633836606ac4f9462f92c216744b3462d9332250c0d788c481ab364c6cc8a648013035400443d585c24a9a199c3d506650be626082f88bcf423c8dd41518a4205422eec5b52231068e1468f8c82c7068c0b14591853a422a2c6c4c120b10a2e2d7828a8b0f16ac7f5434b80ba0d2a1fec3fd2395158669491128ab7166c85d454189ae13fa044c1a501ca05e404445358a6a0e9c1d1839f1cb914d629a83ad0752398229ad09b075e3962285c4d50a1513f62fe867289d343048a244b98bfa0a0483444b78c12141a251c59f22b5122614b87c08907130c0a2911688ef140c5b2446986062f4221cc3030e1d10de2fe85030b4243b4407443585fe3aa220ac5fd0bfe3302209c1fd215510061b1865a87b30f642ee84610212014c025841287fb0ff4244921887fb0ff4246849919750ff64a4847f12950fde2419113197e25bc2458d3887d711e4071920c87cb15c41efc5ab0a7d0f0647683c11692124c2718b4e87832d241dfcb4b090223b21d8c2dd07610ee629a857c876b051418081ab060a13f41e082f0874b0f44385858486f70514178432b8a0604ca191c29d09710c46188832b06460e94249837b11da15d447b42c5a2360b121bdc4931192167424984c50bfe1724278861505c20b7447688eb11ce0a542b788f906f6081c474916d043236bc19a8303228a22aa1d2c32306560c445a485750ade2da45388b6b0c2a140c2ce85cd0e7a1c6c5b282dd16310e7626489cc871306bc8c843358ce61bb4279906280f7169403d432b89e20cac19a8dbc8703186c14b874886f71824281859d0bfe186c17f82970e9a3a242328634866b124c19a433d8e7a1c6c5b2433591920a047db88ea865717249448b3b1f6e0c8e2788dbc8623123c8c2430f8a06181c2f842ef8b324852166c4ed08410b2e2ac8ed285230d8c943426b93960bfc4e442699cba0fac72d42638f763e22130c341072508ce00b8027021108b602991e6841b186c43f4103882a134c1f2840c81ff11b408140dd81ba03fa0c4c1890096061a105c051009a062a104c3590df903a60748ee483bf141c94c8b6483bb161c35f82ee83a30a7492f91c4839f115c0fe8074837703940ae41b98096029a0dac59307fa096a0d8c02b034f09d411f419f833e069c709821d1fb9069e110821b1c21067e7e98e0f043e3f4200ac027002a080a0cdc5a90476096a0ccd0430c5106562d690b0831f166443b4117820e045a0bfc3050356107a0a6d241057504ce1ac830c825714342b4854082470e3c79e4119853a1cb416d888106460c94168805102fd045e0fd864e82270c3c0898499093e34e208ad26d251d044e1878d6b061e124c6a140eb81d6266c8db89788217069435b40f181e23b8c09e8df481e304dc0988ddc81d711a4248889e81b3256c4af849112d103362fb82d28197167428185cb0ffe148a05acf8b1c2901e615181050cbd01d62d9854280b70f6489f4037991a13342648d54801b425485a8d54801717fc8e84007809e492a002c26f00ce023406584010ab2175c057924f247a09440ef924905a613ac2e382df0b2615ec1fe8fec800700dc06c8e7304c60f7c0068dc1043e000c0668e7a8007000c73f800b000e19d2001c075006e03647398263001a370410f83df000e0e9420c80051cea024413a80c300ca39ac05a877500b6194c8b086570cba18fc8be800300f204441044005800a39ea044c4b302b9001606c8e7303a6022420c800d1b820e9401b8263043e0f7c02d800b000e00148b0865d22fa11c408b8208800b10640068dc1074a00dc06c8e7304c6087c0058007033639ac07582090d2a452431f833d000a0494238838081d7066c08a40d1855e1b1203ac0751d0500de73b8e8501e200dc739826f0ab603aa01bc0751d0639dc0788069000e) (q (ReplayFast.packedGroup 6 0x56c14081ed09322182209c15b03e60a0409c85750ae6104c3fa436b83da025c032806306d60ad429e87c286d70dac0f6815b00ce0194031856d833e49f409f813524f6158e10d8df086d70aac00f8139017e39948e385730ada18c2155c01f027207b40ad81f3017a019c031810d039206cc24f84930f86178c0cf8e650aee219200fc85f03da00ec0f980bf017a006c008920b003e39941a6835f0f6606ac08487c2803f482c0f6815b007607cc05e806900ca018c00f80110556158c0e184d9069a212c1408df31c9204c46ed817d09f637247268629218200f42d9836b1c8d158e0ad80630556482c0f6803b03e601942b1834d10960a0493e8e128ac707b40ad8097007607cc03380630f6606ac0cf82b50f850aae90581ed02b600ec0f980bd0ac60a0410f884b1fb216bc155456383da04dc09e809700ca0f2c15a8ee087ff384c09b8f54879707b40ad813700ce01947b2828f843a3da209cc1ed02b6025c05f806700c604e41478e2f056a3ca41ff80bf02b604e41478791007607cc14087eb0ffa1fd209cc1ed017e0f2c0ad80bd06be04e42b185e31e22019403186668bc70ad404b456380ce018c7ed8e1f043a3fa209cc1f303da06cc08681ab027216bc8f687fd1bbd0f2e09c85af03da056c01d81f300ce018c3c891010bc6434476c81ab23da1eca09cc1ed02b6025c01d80bf00d2019c03182931c5e158c32a884b056a3ca43c881391db243441e5413980ca018c09681391bfd1e460f6815b03e602f40338063021a07240d98ed88cab07cc0ad828100ce018c05f82931c5e07b404b82b507fe3ca22b1c5b30b6a056c04b806700c602fc1498e2f056a00ec0f9856305021954425456380c602fc0ad829300ce3ca40f683ff80ca018c727812f1efd07b60ad81f3017e019c0318011003a158c3d0879507fe07b471781e9040616bc2d487a71d661e920f6c7810f2207b42b7854b0f2b07b43e4880080fb01f43ca47c98f22158c31490cf0adb135c84441ed83da025a2b1c7910ac641e420987808ac7025c3c8806700ca41e417182b105b1056e04b803b02b6158c3ee856d03d91f1e246877e8adb15bc3e74563807601a4033806500c61f1c2b1901d0f9215b41e58791091a20fa2b6c7c900d2019403387c70ada158c80e85c11e82223401d8063083a1f4c402883f10da21ac1e485cb06921cec38c8816900b01a40318603091a1e443d287a120ae0f223e9c7a7091a21ba3e4c06900ca019c3e38563203a18443d4858910e51f1e0ad87dc8adb056c01d856d0b7a184442387a311361ff43f3456d8fba15b491f415b900a1f4c0ad87e08f8701940318edb0f5b37b40988dd482b748fc05e877f0f86056c86081c30f563e720add23f103e15dc04b8547017e0b742e387c7017e0a4c04b81f3017a006c00885a91042070c3d680a7101e09743e4815b056a0c147504821a4a2111c844481f8fa600ec40287cf0aea1f82402c7d30c221f823fec06900c648023f3c49f02191f4e3bf84990fa51f362cb90ba8f1b0a0485147758c322f6a3b7c0a30dff16d412e46938b6647b22a7c1e90c9d0e1e2718804816b16842818386812f02d404b87948a770bfc33742fb8b423aa204bc0b50c2a1ea405a8491021a11fc04b40f1853e459205ac0b505f6185405e806900ca018c0e481c309b203c407b854f10ca1a4c439877509be0adc43c830b03d212fc22883c50c520d2429d859508de1bfc44946938c2a153c2c4c48110c9153e18680bd09c60722186c499091a2162078c06500c603c205ac06500c602d217dc615109a1e4424c883a855747b40e141f3903e0bec2a782ab061a15ec3e680bf052607cc03380631c4a07f43f3454f83e6185217dc2fb061b0aac0f980bf00ce018c3e6829324750bee17d82ab105e07cc2b78569106220a42ce82d70ffa181485b85050b8220b217dc2ab03e602fc033806303d2153c3e642ab855616f441542ab85561ff40f982d6855716ec4168509103e07cc0338011003a1f343d8820716ca15cc05785d31e8a1c94414827d040507ce40f81f3105e0aac88788308557208c155849102190aae40f81f3105e16f4415806308821a4c2b988290a060bec418860100d20f141a4876f061a0aaa0f9c7cd0f1a20940f9858910611e360f9883109c60434248882283e720040f984e3104907ce40f9125105602fc2e4829300ce019403182dd0ffa1e3408882071ed23ed415a81f31be1162623f882283db019c03281ed05c50bee40f844100c615dc34942ab832a20820abc15705f61474155858885f717dc22f823d05f50f4e2fe8e88838f071c73483d3214132362fa85f71d5a158a63ec59304ea49e20e3c1c72556398a628c0f321e91ce68c185078e7217321b8c51303aa14fa0b6c3050a0e3aec7ff416b902e0dc48cc416982da3a6a0b3c16702d605a478741678006059c75a416d9d4a05b40b38e94984b4a2459d47f18fe23b3a5fdc185228a1ada5b4c281157d2bb653f8ad785022e62569c5fd0bfe3562518c281136128962399072822744b48c540eb822603aa511c45518f911862fc845f88c2117c01647bb97ea329c1828c5c86870d0c92f46838be61a0a131c7bb04c63a441f88f92939b288c519847f1449261e23f849115d9018602e80611ef12566071918f02491b1e2cf86c69143068427f489f8982) (ReplayFast.packedGroup 6 0xafa160c0a50c2a2b2414090c505ba0c145df427f85fe07b67db8c6c8327021c04d80c7082a3304678819319b6114485e41938022211417f91bb18d105ae2179086818f306460a80c71819026e00880870d9e105404d8cad197220e46058cb7196a32a46588451097e05ac0c98c5f03da05ec3028769176507b6052800a832711440b580a5097e1d1c31c929b03130a0455e417b8a0a029485d82ed031d05ae282883905fe317c0a38bb30c0a056e1c08ec4828f00443b4412d852e390a04dc087025a32f46068cc5198213041e88f4b0d9e32f46628cc7198233241e8815b0a0a05ac257835b18c20c0450883d1098205040a382e903120ddc65f8735085e1bbc38983f3093e026c27a415b87a2130417f8f4a825b04b4671847f199612442718cd8825b1054043812d02b6132c36780a504fe064c0f6830106b205ec008884919fe28742488ce9057f062493881a5018509fe2658415014a0bfc0f6c7470e1e1c743ab8359102e04cc67f85e50c1d064e1ac819282b7336c678845103da31a485e8cf5002221143b48bbb0c0a056c6fc90ea82b70c0450c814102b6062626c86290382062470486a9064d07b666d845103330bfc85e419398da05ee1e8816a825b306460a80c790f63042043c1ed018e021c28a8643034a1ccc2fc40c78b8207b40a080a5018e32b465c8c0b196e32a4658859d0582066400540c78af207b40b1836701be0f2c13f8cbd198e33046648cc309820d7c17f8301057e284426c817902f605d42258cbf085e427c7cb8f3f1dae40341ad80db025a031c0c9913a86bf18041b5427f83da037c13f835f06b20504809871d0eb6104c7ff8ce288271c5c88a84cb08a212b21e5c0df182a303460e8f91182d0e860139178870f138c655436b814a3aa21afccfb0932254a0f6c5c103d90c4e17f92ac861b029494a41ed810e17040f684bb014a0c3465c8c0b196e32a46588cb30c02167475481998602283c26c8198861b15e40f684bb014a037c1868c0d1992330c3008ea9198e0c0450884d9089632fc2178fcf05ce4262186c57906ce0c341ac8fc50626338460d8d01028a287c24884d919d50c4e1ac84bb014a0c4c6088ce319ba0f4c248830119b2136450a431386b23f1425d82ab028a0c4c50d84d90896339c217909e862702941e982e721190c3606f84bb014a305467a8cef0c02056c26c8a1905cb0c0475442d78b82021a160cef9168d0afe31485a9169107b62e0808703d90ab617f8b3883db07b477c8b471df217041b3857904fe2d241ac90651f8a0aac175908c85573074248847f1826138c607427f998209ee67a847f0922333c2718ce484d3167421a41f385fe0f4a0f6c58b0c51074e281913683331244657415b892233920a4d1750e81046e1ac8e8881bf167c2d08cf2814b037c08d80a509c2142c1bc874b09663b0417940a58292046c06f80a5053e03c43a580b30aa21842052c0a501be45b42e340a58236037c14f916505ee0bd405282f2829707a407b864e8293052408d84e71a610526270811a82730044189411b8c32185c66f80df023608ec5a6411b8c32185c66f85bb19c2170466e811b18ca037c17a82a5176e2b0430e85e90502141c5b2411b8022037c30b8619211e046c27084e519be170c061411b8c32046c09c8ce319b2127c4a641398022179c06f411b8022037c2f384e7055a1d92086c0110bcd038e2d3911881bf186c606861b1236037c2498c1281bf186c30b8c190c3230442688ef9165102fe8608b28817b49840c640978b5a4382043c57d0c2101f60088107248501a60718124803709a46e540118022006c17086150035019e0fe85b30f7d006e033801b0fc21f1c27187d680cf019c00d87e70efd019e3f0801b80ce21943d4801b09260432033c01b00fa1f9c00dc01100360b6c16b801b80361e14408848d070d019630c8ea880c73c646ed821d1e29006e03187a909c21e6c78087530d621d6c39487550e0e18142718799003617043d282f90f26135c86e87808037138c3cc82bf017a01a4033801b0f463d3c8c18b650f4a17bc28182c90f421694314819909b21d2c7d98779028a1e22031c06309c60c344394063891a162202cc0fb1dbd00ee1d09006803b1374314401183da056c05f80bd06d600441af801d0796087c1108e20803b02fc1b5815b017a00441af806700ca018c00e8df3003f37c410d8dee803b02fc1b5815b017a004400e835f038605f40b98165055607b40f9806900ce018c02c801f1c6238dc7028dc71c4209fc13d8087032e47f43248653083213ec7d4401f817e0dac0ad80bd002200741af81c302e605940348063003e086c7248e0708e600ec1608e448077037c0cb806300d239240ad803b023605242dc866905ca1dcc8b49147029612a47798ec70b06074c71f401f817e0dac0ad80bd002200741af8097038605cc155801f027207cc03480631c52388c7018473050209fc13d8087032e037c20982e3057e45dc20c84fb1c59104e2bb856f23da152c3fa401d83da056c05f80bd00ca018c7da841306be007410d8fbe882704f409b821d1db900461b581ed012e02fc05e8065056a0d7c008801d027a04dc770401d80ca018c7dd401183da007404b815b0272007c15a8fb500220aac05e836b038607cc140841304060d3429e88a50ade0b74406453d83e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41b2007cc0d0016138413d400b817e3edc05f800f001601dc65e8c0d18c2484450880c7028a16f46618abf0dc2063a03bc26900ee02fc007800b082a09ec043911f0b7a09fc6328a1519b233745608bb7035e1b8a155c207058909fe228819304fe31ac5d389fb0a061824431427f84fe339c5de86f7143509fe22880a50a0609fc0a282ab1772124c48242ab852e18248c9866e84ff02944dc89dd052e1824355927e84f7304c249891a84d3003c908800a817f41b403bc00b032a003a005c00b1f6e002c03b8cc718c233042ce800f181a32f420a80bf1691063e88f8bb482f747d416840bf818e02942da8629218212ec26b8a110e9a1d8c65f814522ea19fc90b866f01ee448c5da40778016003c20a80770782021c05285b5216202fc66d8ce118ca05ec66c859d223e2edc182868c817f16d48588193017e0626675849312ad02fe22885b50c5212ec8608087014a167405f8483014a27ec4dc830517a102fe2288087014a447c241827e80ef30546088c1b17ee167425f80a500ee1bb43688b2900ee16d486090b113d2304c0d78897152d01de05f92ae8017003c03b800b181a331c6648cc10b3a20f40a38bb51692181406380a50b6a18a425d8ea8818f0c045a490c11421002e007827b0556031c6718d010b3a2d540c480a52182002c510418986022d548608a20818f1054007807704f6063c15580c71d7e42c42da8b52818f031c15f8119014a167425f870f08a20b7c16084910a0a09a42d3818884d342fc13442df962a0afe2da90c104d342c4052859d0922285c005c1450015063e007807704f60aac180817b001e0c040c78147023243043da418f88a20c0420a826904fe18140c78b510a0a056a0c7c3010b6a43040c7427f962a43044ee42698602169c85f818fa162124450b4077801e01dc6638c61031e12ec0ccd0dd1691063e66084151692303417f85b50b3a02948588abf197e0a0419a4077801e01dc0638ce282f728548608b4c818f2d342da90b1203501de20a800f018e01dc0cc818f1a021674043817a834716d4051825a831f063c0d141ed8c72167481985cc834712644984087855a16d4043418f882a031c03b8199097e029417f818f19fa166475488711d7d063e03b82ff082a003c0638199097e063c2da80a5082a16743a386390b9a2d4414087ff232d063e17f80a5097e16743a386390b9a0a042ce84bf014a1d1c31c85cd04f22b247b1818f03d208ac90990b10fe1066625f8cf318d233c405282ff0b2e1d1c31c85cd02d70a045624077818e003c20a8c151822306c60c84bf00ee16d4594407780ee165c05287470c723d8c0f4818f0b9a08ac7e48b28818f003c2d3827b0556031c6708ce318ca05ac2e08cdc82d702940b584cd217e28520b5c60104d1031e007827b018e167468085a70b3a42c475f40c7882a003c15585a7010e05ac0638415097e02943a386390b8233e42e68281158d05ae2d382ab010e05ac680817b98de029425f87470c7217341408aca82d712fc052816a818f1704635408785fe0c0485f89fa80ef2fdc85f92ae801f004420a8087001e06642dd80c7196a32b441c8c0b195232c40bd8077176505ee228817b05da32ca0bdc1a30a0a18240bd40c7810e16ec0638cbd03da3302063c011001e021c0cc85bb082a0ba4063830d108209fc03bc2df00ed09fe00880c7061a21041ac85a1014a2edc1768cdd057e113c13f430d86b2168443d830d223a2efa186c451014a0afc67b82ed8ad63dba174c4cb19b633c4228887f05c23fe20ccc00f010e10540cc8cad181632a46588c5f08a212fc2dd8cb50b320bb4174900119650ba62cc84bf05d10bb662f8c0b17660bb48888cb285db0bfc175c2970f950ba617f80a50e1e1c54345829983d20ec20ccc00f010e105414c8cbd198216ec66281992222330a0cccc0d18c2066422a8cbb07a20bfc2d084c1014a25242718cbf03661d34315833b222a0bac2c6429b8b5e2d2214cc00f010e105414c85bb018e0a6c63282ff19be0d64265919685370d642d084cb10f631b414d911119ed0a6e17f830c818f031c60842998b7a30546348cdb099633bc2dd8cf10a120f442cd82ff014a22620c9c95109263392007c087082a064c6568c0b1952003c62f85bd034611446588cb91966140c30085bb02f632d20d1c839052e051c5d9417b814a1c9c31a87310e2e40dc814822b03d2068c5a3400f995a302c2de8cb905fe114425f8cb1106e20d40528cb30a0618042dd8cb50b323d8c8cb87630e9a1ef40bd804106a21c34381829b053211fc00784b10a921ba43bb41938326021a160c2970c0a1c9a0c9c0110326210465e8ce308fe09fe1668cca832709fc2dd819303db00446628505107a07b422a82cd19750afe28182970c1244da13fccdb198216ec678827f0b7a33ba13fc451113d07b62608f98832721ec90f8cfe831333a4271921a82d7416c38740c790f6306204dd14d0bf1021e04386cf0136031c6568c0b02d63edc62f416b9952105405282ff097e32dc3a3863903121732063c08701361054063819302d632f48ed8cdf0996465c17f8fb718c905ae0c981ed02d60f442608f4a82d7026c0c981ed10f6331c41e83d1010e031c1f082ff06020c4c6308a11057e112c0b58cbe83db130404386cf0136031c20a8cfd04fe0b040f642bf8022) (ReplayFast.packedGroup 6 0x1dfe9548a3a8ef327441808b308eef2f8c2488bce88c34aec23043bf88a20efa3b4c7691786132c5e64769898e13145e047658052116c906474381d20faa3a0c5f71ca51cd615b82bd020e06fa398c07d05751c4e03e81bf05710df61be8ad1099226ea386c49914710dae150836a8bdf17bc5e084cf13c117be26684cb13bd179e2f784cd0bcd180e301860517b11bbe26789628dd34a2c00546c992ce1dd44c746c598ee133c50546c1949e130451546ab8986345a34ac4e106ed1a362d8911882df11740b7468380a6042233cc61b0c2e3162337c301136112f625e9039097e2df2334c0a91c11199e0dc825a8cb30f740364435a0d61a2421a465581ce0422329c3c907f9192632c859f0d81190e0268051031909de2e3827705b118de3188d53098e343a318c4c5221518ae8a591431aa517be56684cf1379179e26589ba8bcb16cc91b44af930e12ba2f1c5090eb116e609082d88b5b127c46a459198561214617458d948a28e22c5d209035606bc4ca458982de144413445798a221a52013d06b0856009a2b0d10501cd115e22b92671a75152e2a58d3d091a25ca2a5c49908fe26022a4c4cb145911864c9849112e109ae135846106022c9a29ec02b0032080a28bc4cb1a99142e14e91a08a0f13142658ad089eb130451b44d3828a41f2258d1711a9912be56d848515bd12b60db82ba89530054231428b80960a2a244c0191c19120e8df874a88c30c0c135445f80fa063217ec8b712ea49d44ad416181ca0582152c3410791009e15282d909ca46fc09282fd004e3c8222bc48d08fe25c2221c4e5018510d615282f7237e0b621adc4c7098a34220e8c35b03a110861818f0a8647116c191441581ca0422126c5990499104e2fe8ee687e7115443143cb8e2e1c8c81b43bf828a42ba1c3d27b1c1d006e00d8dcf07d20fc46e6437789ca1ada05ec0bd03150ab627686b685530c140d98f350911021e1568b28801f0aa416c400b8016003c086808686d708cc15d435f8326030a008c01108c10d6e008845e86a3004434141138022044a0ffc01103fd0536008814c839f00440e740e9802203a219ac01108850c8e008851683a300440e842cd80220b32003c011000d0c4e00886c481a30044068430d80223d0a176c01108ad0b7e0088e2a85af004484e42c180221082153c01124890a6e008859084f70044719426980220c8a0dfc0112481066600882a6831f00444044189802206fa0b7c0112185054600890c681870044061402d802200b206fc0112151003e008800b001e16fc84781930185026e3928b6480ef1cbc392400f882a026c6638cc118c2003c06f8cbf142213242ce8c6100ee252206fccc71982002c65f84e9195243244a481b3157e10bc2ce82810ba202963a1871309e9003e04d8cc118c2105400789491422331c2ce80770976133c0cc8ca880ef0c0c05286ed0da2054455f400f8136318403b800b1982331c5a484d9001e2afc14084e1022e435c9288cc5032645b44a48ca909c632ec8f68cbd07c20f4406f8105024a05bc5da81111ef63e047ca8dfb1f8204fc7ae416f853e19e206fc9491976448c3278bb50252093c0888f7a8137026c13d809b09c6318a04dc0df0312063c2ce809b01be09a400584150536029418186ed0da205bc4a788d1035e225a0b7c0a502dd0a6e04d80df0d92285a13fc2810d8d05be0d580fb02de05043a54193853e3dca0c7c19301bf037c4ab84e302af120466a40df81be135c86e815682d706a427f40df81be251c240838681bf037c0abc4e3077d037e04d80df06b2063c005841502ae0c0c1c184e3232e334c240895482af021c95984df142a0b5c43d8a1c81bf28644a881570b2a037c8588cb082af0c0c0528f0b0da22b140a8c281017f0c0c0d5831e8137002c05f819301364512063c51b2259026e274809b07ee139c31b80c7092605444aa40c799d221ec66c409b8022045c847829f0b5208ec28e815702a604e404d8592817f138c1df800b09c6136405f800f24a245ac27080c70902251c0a8c87b1299031e6558cd310f6332a05fc4e3199e12044a84087a0da01de27183fc801f43743318150801705ac0438c611982003c160827f00ee02fc0058415014a031c25d84d30b7a32a46618abf0b421c3c38a86b50d1649fc0f483b11769031e043829b017d021e00584e705be003c160827f0016105417684e104d2021c063847b0bba2d2a063c4150016003c160827f05be0bb42708269010e11ec6558cd306b2465a043c087018d0bb62dd80be85d3168434642df80160b7c2738cce85bf002c270847b19c90b0605f800b0582135414d42c1817e002c27082c109aa3b04273847b16950b0626a8ec1169d0a6e14d8628857f13542d1427f85fe0c044fd418f899a132c50740bf831e02fc00585dd169109ee8af8c6684d313342628a16831f063c005827f04d209ea13fc00b0bba02fa13dc4e7199a124c4a5426988f62d3a0c7c4e1001502fe05f816b9f6e01da05fc00b017e331c2708188817f002c05f84e1219102fe05f859d001e002c20a80a509c2139c0c786ed0e7605ac00584e109ce15820c7c2ff18c2374c633416b9952318465f8b690d8d031e8d6919719d102fe007800b082a330463480a51962132c17f80df19e61bb439d84e119ca05ac36340878bba2d3a03bc00b09c2)) (q (ReplayFast.packedGroup 6 0x38ec1d18e3690cb0e9c1d7905490c303040e2485f872614d22edc5db1f45050e1d683a7028608848174347868e06fa42ccfb707f921360888af4909704445f648499a8604445ea4847899a12fc52848458a12077a177c5fd05dd1ab615b82b900a2438a335c66b09c61ab2402c55f05a91ab67db902a8cd73edc6b9427184e2171a19ec66b03fa201415e4335867a128a186c6ad066a0c32420c76f034609b4903483f98e60d6463f42c7858e127c24c8c7e90232c642628b1e8ffb20443fe483da27a2c7a411cb9d09222e822cdc5990b362f1235fc1af0d7d1f7641184cb098a347a3e7c0910f97023476645ed8e321bec29185ed08dd1f0e30d8ea88f370244046825a8f0312444f9477588a21f0a091c56902450a0e1828fc305051a4e0a2853a89bf0a8c34a449b89962d6a24ac4c7183d12360fe87fb0cd60adc1b08365037d108664487ca883f07d40a643cf8c2e141489b428b8ff607f403c865f0bea0a840c7807481b3036414589750922265c27180d924390a2e145849f093203642718d50851712642468d3f01b30364306869109c61e1206cc0d90516138c5bd42fd89222492145c0d916c505fe18188aa81b3181430685fb079e05fc20f85b303fa0364210860f0eaa1d7435d86d7214a125418182fd24ea165c24d828b0f9e255a24dc1fd108a247449682918ae60a4224ac845115d10861e7817f083e03643068495230e24d4422879b12321e0414b842085170b8c14544219c86114426f893881b3181430685fb0936231c16383030c1e1d5493a877501b1107e0bf83cf0d261f7421082fd0b2a42c420f42fd8606181430787550c2e17ec17e44218c0a183c3aa8719117e22dc2828133216622d217ec42121660bf23f5c8b708fe22e23eec3cf02fe1a4c3028935127a40d41ac90b312651a4e30b860d118e11842cc82c706063b0c2649292858f24d4248893a82ff20f40fe85b302fe12641e786050c1a183c3aa8693058e46c4302860f0eaa17ec34789ed24ea42c460f46938c1a17ec4ff84950d2649d4638877586c60b8c335469383fa46c4347417f893e12641e7860d147231fc0bf8c2f108a126424f8a390606181430787550bf649d432b86170c7e1f74761441f8b32166c4b043cf8eea1a4c3ba88410c0a138c26c860f0eaa1cbc3ab84570b32141481a90b7069207a41e78ec1083e11fc1ac895c883f18342fd84e123621fac20f477590821dd4302860f0eaa1cbc3068617093603ac41f84610b32141481a90b7069207a41e780d906b225bc2638ec305fe46c448f48418eea181416388410d2620f241fc7fb03fa42ac41f91f8907b18143ba82c71082138c30684570fce166441e4841893e12643068c2f108221160fe91b09083183424f849908c218fc41ec505216e07a48d847758eea20f241fc107071520f63069187126a1244271893a8eeb18348c38499093e138c63f441f92b619243ba896c858f181430787530d620bfc14b8305058e04d420f44d189a23b0241dc1ad167d20e60d5880e906f2654217896287230e44906483583f247e2418c76f1bc6068a3cdc5690f3520be12d8f2f04b920b660f842f185d0a2e0fe90f321560dac145920e905747fc1bc4829840e3f7a412cbab09222ea2411cd0d098e35422b0c56102110e2e3a0838b037d208627680c2903f1fec2d9853f0bea0a9e86c82a690230c0c17f89d8901f282c0d98a568b1b163479b8de1192515e6286857885530bfc15446e185fe1b820b6c60102d910fe2ce9012812f10fc04b4155805205522c0c5fb15a5077e30481de84131684104417f85fe05fa2b2c5650b0120362cb887c853717cc14d43a58b360e9207fc03f01fd0c3e2fe830e81bb04f406e480b8b524a82404c54b2505073e3fd81ce85af423c16b427b84f61cd21e7c1a3079e03f22c6ca07117e06cc52944858b1a12442428a34900b014c90748018602271a3ffcb330602274a250c2ff11d112562508499092a24c2250c935094231823fac7f506060bfc45747fd97360c044ed47f591620c0448c47f1940a0c0460047eb8c1a461c17f87e78fce11fc24c89208fcf247c2468c2a8dbb1f9c3f583010dba123445847eb923212345fe47e786060bfc457848d13dd1f863f08bf9060227f23f0c30305fe27aa3eec4bb21b91f5e142836f80a60dba3e9c189030d0da61428368813f027c02b47cf892a12844bb474b88aa0e02179c37905e61d2a3e5ca2318f51f2687283c88cdf19bc53447c78c4e17e40738c508f6b1ed44fa830318051f0e1c087548f7f27541808b348f6b0bfc1808a068f6707e41b545078a0e2b7c2638acc8f53256c2468d02867f11443e540df80560cfc06f412b840204aa3d3cc8d071a06fa360c0b30bf11aae36084cf0d551e564058d41093226123c2c7850922127c484477f8efe1e545e6477f892212145e546a597ca12445e944f58d4a13d426784c31a0915263bf92a90a911e963d28a3d099628ba3d2c4cd099e343227ac6a509ea27323d1c59710d11e8627285c501851e6e8168123a1f6048a3ccc6050c022fa23cac47f17ad1e4e5a082ff16611e467778e971dee3e6a3c4c61b0c2e2a92200c5ab087a0a441b1840110ea45bc28881028963359c25846038c02180a3c2c90d09322f3232dc5f505420a8c28bc18f0cb50d6e1ad85171a351e066418499127d) (ReplayFast.packedGroup 6 0xbc4281830519450fce6078a9307e62bea525cd7b161629746cb8bed179e327a370c6e1189d274e5068a4b14c211544e9927e8d7306bc35c43ab835e0eaa1f9c5fd161a2bd44e2850307e5296614b8d7f14a2324457d8207060a06bc16246e1993235e45828a59028a1b8260ac5a10c8d304622a91a28e97140c3a54c0f981e2f743038bf0981f18243058d70966f2c945c98609166d30360fc851696a300dc5b889d70bfe2d421b8c5a5042e0b2c1b84bdb81b22fcc6528bdb14c52f5e1828b2a97a32f445204b4397ae2d1259acb43166a2e4493f8b2290c329c423f8a7290af1d8442b821886430c8443082191c5d302e6c58a5d035e327a4c3c481130e0d6468943cf852e0f3a59bcb2517262cdc1c0872523052d865928b9317122f2c5b04c0588f62f9a601cd7108f63572257c4af160a2bd423d8ae88a2f0bb428b46e197ce363c3708c4e97ff036453f4bfd81b22ec4651918319492d4606c8b5d20ee26bc06a81af16a211a25fcc47b1a252fde35884b697d3140c43144019a6215cc2004bdb98b636045e78d9e8bd3183c75487550c3217a430d89b90e3230b40998c2097b329044fc89e70bfe0cba5ebcb2517262cdc4eb8bcf17012efe5df8c5a97a3352c5ea8d5d15d230d45e7c1450dc12f2e284833490af2184193411190ae358202cc207022201621bdcb5d17ea35d46d18d6306f60a5c227860b0a0a464a5dfc91314c61a4c6c04b4f969e28341808c0893db27b461a4ac796e212fc5c04949958e311a491c6190c36248a447c88f0b323792328ca150ca21c3c38a8bbf142a19444a449d38c760c3a4c7c9d3131d2ce624482331671219e4338c9e93db27b45ea4bbf993e328c6df8ca6976b292c23d8a5886f7299462e87bb17ea0dec6c14987a04611ba26fd1a50e1d0ae626c82b909be43d24a4c7470e3a25244d7489d9806311c0d789f4912b30e4627847b18691bd662b8a611afe1bd45f8486798a60c145f648579aba14244c3483390ce227440e883310ae22545da88a6977b186430d8bfe977735c46ae847b1b1d164e8a685928fcb164c2e18e408cb349dc16943378cb20cdc036478b87ba164a3c3c7870ef61f943c54bb7888e0f324d4c969135225e44978bb586b207ca5d3c237104125164a28b4d990e124c64c49c788ba441a4a4c9490366363c4e38d92935f28545a6411b8b02046c6534949935e25244d44b9d9d3a3bd40014b9b903e451211ac23505e92da62ff8b6912f1223605484e511192df65a685ff16e12da62ff8d4b1ac2212468883d11b51212e4258d6c83073b042d7818304b908d604891e1046a030a5b1cd590926362a5afc7fb05d928161e98a0496ab2d545aec61b0c2e316a5aaca1524ba16048378747169a1c740d98b611b16364494e8d5496a712044b4487190e245425a8cc4f060a2f9a5a7c30305fe27e2243cd8b1ada121c4d1411b993e046c6434b4d86762cdc1828b2496970a7c327851d02ee066a5a4c80b0096066a375c5a9253e164c00c83dc825f1bac7818e13025e3d525a3cd890b42348204cc2850131174e2e991ec96830f243364b398a3e392a599cd6f08fe356a598c7030e992ca609c802d1d1a164c593c5c3047d293e0d98a4e95a7186c54b41d388a20d640e945918b2211fc2488c368eef180430287769593186430d8c2d092230ea563c30517c12b162718b6285fb126417e4ac1899630ba54bcc4d092230ca527c1ab139d288651088fc90873ec442143a588a20e924eec5fd25290eae4a289dd141900ee7e68f1b075600ea522c1451af9282664d8c05141228f62ce82e4945f0bfc37686250da21b0c8524a2d86b23b24099411b9946046c63c4a2b934635642408d6c94470fb400d812f04c527664ec89ae8ca32e642ce8b8e83d719440f58de8914322840e184fe902f205c80989a49443167447b4a1d815202f250dc94505fe24ba50cc90b121211ec4864a15966e0bfc5a24a058dbe367a4ffc6b7210927be4ed89ef1b3906c628d81b107ad27f612d81830c5127ee6aa8d63085e34424f7c59d0b4234d2423c8471a96130c52049ed8a76352c0a28a4093d712ec8568a2893d310ec2d390e093bf17f42ff897093bb06b40d58c9893b7167c2ce8d2a93b32fd40888d748c5f18bc2cf85a1134127562fe8f5a82ff05fc47549d3a05236fc6cf49d1a2ba0f124e6c6190c3631124e3cdbf1b1526ee2498b869373186430d8c3c931f368c7b18d9c930f29046a58c351a221d646a147a989321ea2343c687099a12fc45d43d787ae44fa4a8cd8b1346124c6ac494f822a401423049499b7e268a49cc9a91aba124c6c748a5885e19ca44dc89b0b3e16745ae489b971a16845af48999ac626bc2498d929127095412e85a9240d11e61a084788e271cd40fa81fb0e2521f6014839090f31ab4169487390f221ca3efc7df10f9201614e86550d5a2012439c8730c2a41b2446c6b71c1121fe87e8029241919b62ed800a82d305a46e146519dd219b20b7c5f9225a05ba1d4c651232a0ea243ec5150647382c191802c87db0fb47998f3090f3138c42c48759bae086c6ec43a990ea0eb41d48e6890eb397c1d7909e90e7216427182e120d921c63138542909b136c1b341eb83d637fa3c8c8e5109a2a4a0b4c169043a1e42437c2070f2121b6029865490d7002c1b3853490d343440e2486590ca))) (q (q (ReplayFast.packedGroup 6 0x29042698d4a825b1f645ae926f06f60b9438786250e2a1b0c4f68bbf253a04b2126c7d916ba49bc62d8c4518520934629432982221b2c56a85c121660f84178815b1b3629746bd8d2b028a0f4493289a310963d32178d28b0b6607f40f08f670aca439c94083db04b50b9617882e517610bc61788a51098228ca178c4cf09863462172c2970bfa1d2c5068c8b194a32443058505028a115487f42c995761a4c57d424d87a217f43a687232331056e56a811102b6093417882c90bba28a4367877f0b221214302861b05c90bc60888ad5049a056c52682c918821dfc2c884851ad212c43028a3c85931704088424d83c221640a4415b89c22b5485984f502222b542e0814910e6078485986cf0bf6487434887e708ae14143028283060209340ad42838c0a17a2126c635146a115451b41e18ad24a2a0a4c5c101b104ce09585690f4d04b63a58bc88253127c466411181d604b4607813316ba2b540a481291d8207842c0828d0b5e42cc2688d6505060b24515884302220bc412685050db60a5c5ee8481122d0bc64898d9f052e081c28183288593218c629428395b22bec5858b0f10f62ba2096c12d01d5078614685af10e607f42b985e507b61512096c13315aa04a40a4828d0b5e21cc85984d1220231042b987e7025a4874348845704fa2022096c603025a0a0c0f082ab05920a5c54189b3150e166c3ac8a88859317ec36d824d08ad0aae2828509160d0a0e5718adb137a2b3456e903b0bc504b6572847f15e104a60758283026604b40a48ad5216613943ec926f025219ac3ca82ab0b0228ac27082c880ef1f4403b918285571e546078b5d0b6607f422983e31aca2da4348886710110a0e075812d02662b5485982830bde1e94133854885072b5485982ab0506115c24c880908fe3e3c4ae4283826604b456a90b30fce0a0c90e42ab95aa04cc09687e7216616cc229921d05061a444048f851a6d0a0e30186490dd62024133cf012012460a096c133025a2aa457489c5099a0c043a7412d895e04b4542847f150d04b656a90b30266487442d85e70f120fcc1418267025a113c24c88d68507180c17289bc84cf126446f41e188a239420a4c13315aa03640a4828304ce2b540998149050603645ae8b4f03c2177437986e10556121c1df829705e10efe23d8c3885572b540998149050610040f0c0d9169e0cf444a82ab060a0782141c0d9181e2d7485984d10de635942ff828317b60cf442483bf174a279c5e48bdf028a443494e43bf8a0a17fc6078b4f0be21c2414b83bf0e4e328c35e86f48e1321ec62243bf852e17fc28483810e4e1acc384927f19220efc50645f1985228cc6978c79179e3462141c0d916ba2c3c5868a931552271455d8afb0a120a5c0a285f10d8614ea0a4c13301b2303c5ae8b4f15aa052401b874f067a160444786f90dda1c9439d8bfd050646745fa428381b200dc5ae8b4f05061ea21c4c0d924de00dc5ae8b4f0f521f342ff8c871482358c6aa89fb05020e223e6c6ed0e9a1b443929175214a2ff23d4cc5b186a31742ff85970f511d3e6078b5d161e2c345498aa915ea2ba45888509052e113c2ff87cc829304cc56a90b309c20522175c0d915ea2ba422782ea8293036493787d9181e2d745a786f31aca17fc1758bdb029214243a78bdd174a279c5e4875917bd1d3e5a7874f10cf0a5c4334149969e34bc0a48da090cf081c2848328867b0b8c19e474f8e9e315a175c0d9161e2c3454982eb1551218e62b8ba504fa316a424ca4b18a5211662b8c4f18ba30a419ac50306691fae6cd8d9d1b16365c5f68bcb1a550a0e2fe888f0dda1c3c35986d10e4a1c545fe8283131d1ea65ae8c5718b619dc3a7cb3123051be637c8c528dfb085c3af928c8df3366c6cb8bed10ce211213ec50504fa026a31dcbd517e20ba605a8bc88557186c6078581052e0aac25782e90c760d642d08bbb20262fdc38b463b97f2348a174cd111aaa29041748c8685572c2c6cb8c0b0556327a1b0ca8509222a2a133c74f17a904ce56a81330b52114c075413395aa04cc2dd801d06c216044e68895090e18ec5da863b0e9e0a5c1338c0f1aca293418086f90f521bf460147a997d2363a3a7cc0517b91be66bf86fd1b0518ee6078d651aba29045ea8be91a950d862dd8ad502660074526860306c2186c2588485147a35a231ac451089e290a00ec5a9063a00721b0c1330b210c760fe831d00f50c3e0fe874f0afe0b8c246413395aa16a4212862909760d8409985810b7627bc3ca8a2b05931a446078d65139a0a5c40485030c6a44dc37c82c906b211b44c38968859325e46078d5d1a862ba4424830f040e18ec1644795987230d4240892e8293328c0a486f48e9731e456c8a3308d30c1423446f397a2321a05ac359016904ce1b08ad50b5218a425d84250c0616ec3f3845702661a42375c61b05ca2782099c7950b3a17a409983010f521faa099c5a10c1e17a43aa83010e321bac099847f0a06291a375c2970c3617ec37586f3146e28d46088a3a8dd717ec5998d490e9635021f9ca9b08fe2a721b2c5a10b3a305463b816d1a590d8656a84250ff607f4287807b0dd608e41f9887306ca0d84436814c87e707f43a7807b0ff60fcc15185bb031e15fa1f9c1fd23f10bc61f98c0f20be29644e98c0f028a0bc435c8c8a85e305142fe845510c6) (ReplayFast.packedGroup 6 0x10bc36f871106b206b44bc424d9aaa21ec6bc41ed86de031415d41d3989e30d4249892e825b0444271812d0c5505b62e086ce825b0444273811100ca138c514811b09ba18a42ca812d0f0a18140ad83010bd1056e463849f0e1904b627188231e021d6c31c865d0a8e128c6178499252d019608884e300ca226401b811109c6046c2bd885700ca05b409684e70d9624e40ad8be7235e2f520adc2970c3616044f7904f0c12081c7dc815b14a2290452e81d3146507761ac913682b7186c0ad416d8b02413c5868aa9138a2c2c56c8ae90c360fca0adc9ef060205146bc8d19085e3c1a096cba5108a314a032c11109c618ac08884e7006e044408d857b0fb6138c26e86290b2a21cc032878508c204541439005040e0d240f4867b06d636f41b985a90eca1d041e4851f09590196271806482530f44217880c8247081c25b82e71f7101961948065151e2a044d986010602048a032c3290c0a019409491b50602127c4544129937e0c04550406586fa0194094812386fa1f0a032c06515ed046e01b88730222138c3d981230236139c26e8f67025a2e6453f8b61172d05261e88076825b00dc08888730f66048c271811b09ce137431485951ece04b433a87bf0d4a19e4761412d8222138c08d84e709ba04b43148f670b2a05243bc87ff04ce20045894149988228a41ed412d8222138c08d87890f4628a426e8f670cde0dea08dc5a50c52035627384dc806f00dc853811102362fd462e8a65194e138c6c986b9028a139c6c1403781aa044408d8b4f029217045ae815b111e00dc6528c9f0bfa138c8298747168a16d40f640378236052408880d50b82223c5ae8b4f025a0b242c080370dda189439d86c3233a05b20adc0d50292170408d8b4f02b628346528c9f18f2133c36f8359190d056e0a4811b13b6044406a85c116ba2d3c271904f05921604387815b0e2a07741408bd908d22f245f6929d17a907768278b4f0c4a1b0c0b6c4e70499052606a811102da05243f784e32125052608d816d029203541788b4482db046c0a4816d025a0cf45a8416d823603540b687ef159604b40ee8b0482db05240b641dd891e2ba20b6c0d505e22ffa0a4c5c101a9046e0a480d5822205b45a7811b0f7636845fa8c5d1622329c1038609052e138c06a82c4823705b45a782e50222138c19e80370236327c6048ca3176217f42ce861b0a06182414b90bb09ce32442288c86823704440b682e50236138c01b833d0b6a2d3c0ee8b5d111e0b2418786f90bfa0bec0ad430f938a2c145878b0b099217f417dc1ed0e8d077608882e50236138c0b68b4f09ce0c7482f86e1139a21242fe859d0c4a0b24361824d05024a945ec411b82da0b9408881dd17622aec08d85b303fa0c3c2718388823705b40ee8c79141a133c604861b169e046a0eec16d169e0b9408881dd05020bec2d981fd061e138c5ae926f209e0e245ea8bc917ce17fc45242fb969e0bec5f88ba513ce2f245f6861b099e17f405a8bd485f70a0427184e7209e276c5a786e1139a21242f8842f09f907760b68b4f05ca2c345498aa915b20c1414b859f05f616cc0fe830f161e14240ee822b2446095a17dc9c5099e2aa430d8b0d169e2c2c2fe80b515d105b617281110bf603640b683e305f6138c273831d06ca32845d78c07193a323c64286011ffe140c3ba43658d4a181430787550ea61aec3588a9724fe14ec5228a5e85f70f8c0b690a701b2044418782fb19422ebc6038c9d0d8a180430d83651d510bee85384e30cea2b4c2008bef178e2fac30082fa88031814761860f1d761abc93f83651b290f8e0b690a702222ae45538a911386138c2738b030dee2be20b6c0d905ca0444096816d07c6139c18e8bbd1406100441286051d521fc4248868e8803167495b43e382da04b406c830f07c6186c23843e3a09a12143fe84010bf61c3c3ab8f011ffe2eb20b6c3e3025a03641728111050205b4273831d0af612c45268487095e0f6a243c6190c3636e45cf8761090d12c614086210b3a1e64307875d0dae0c6c18f8949113a06bc18289e282db0f8c09680d9022228a4187816d095e0f6c2738ac8895f1a3c17f83030f010c3e18782e4890f186430d8db3040e30fa0b6c59f0b3a1a84692816d17890f8e09680d905ca0f8c18e857b05c6072c95a8ffa87c70444273812d06fa0364172830f07c5121620086051d5228243f087b51f1e1a3a200c59f0b3a31d21f1c5fb06520f8c5568ab5152a26dc5558bbd15660fce18080b487c717ec1f18283151e2a145448a8d1506186405a43e385fe0c0c4da43298b3e191a172c2e514fe04442738b4285cb04b419483e31646181417243e384d62ae45538b0315221afc4e14329825a0ca441e826b1e021d7436b83e3167e124459d43e385020c7c18d8305165e06bc4e443db8bf61c3c3ab83bf8eee183a194c12d06510dee761879c865309ac53589b114ce29a435f8a7685cb183c3a986b1166904b62718111822216f409680ea85932aa44fc8c4f0cee31746298c09035e12e2126ca93059227120adca63161e11a45f9412d89c22b540ad812d169e0dec08885c10cd642cc178824d06020ca4528887b1481093661a8c4510f6314a096c15b02222b5485985c105e216041268329025a19ac172837ba16634445a98d1285cb17048598d6505e216043ec86df06b2)) (q (ReplayFast.packedGroup 6 0x2082094c00d02521f6c166818e825304ac094815b0f0a118408a83bf0eb61ca423b415ba36a0d8430285fb0c1e1d5438c862b08c2045421f85030702056c23285ac831f04ac0754133968e167c68d412b801a00748f681c1158a13945138251231104a60068873025214342b4801d03c204ac3d781330bf2037c6de85f923da138c3e3846282530034439801d0fb6077409485b300f207f4145812d83fe27f413a85c6825307740df801d001a1f6c094818f025a2e445918b9516de3e145bf412d8fb6063c094812d18a9063e43985ab0ae6196c15390d90582303405481bd020a48e2096c6011a2a31646138c4318660f44228860f0eaa1c1c2554129838a04a40c78b6a825304b41278b1f16422c5c0948b1c849f099c2488b84849b2a945518a9915422a7c094c509025107961e8880c83bb06fc00e800d0fb60dc40338b7a831f12445c140678a1e21cc2dd806700f207f4145807b05621c140c741c594e2124453b41bf803a138c8f685a50b6621842a5812d0d22099c23f8b76825b2c641338b6c8223140c2288609052e0772032c6ed0d6649fa015cc29186a3114629887b18b5003600685bd00ca007406c800d242200ac0a8811105c6310437e894507c2071409682ff0b02478c37686b3037e18ec93f8938837f2fb493f8d9682a33ec4427412d85fe16048f18b0d15262b645748afb161e0aac304829708a2156a088c4e3003a00341a68ad480570074171800d00ca03642d591ed111209ec01580290032145c836400d80ca310400e80d905c604b408884db02a216040df8889001a03ac12680a30e2600a48e1845b03ca02f2126c88f11fe2e245a281b3135d07961598840837f044485981b189c62b520a8c01d09b60b8c3f781f10b6210440a84111803a04b403280d905c604440d8888920da03ac0f28713037e2d120f2c38f0ec906fe5aa88fe8363138c8c3806501b2044427181b10b02478c93781bf114e20748138812837f1e8409641b195ea2ba424088e482230074096806501b20b8c088888902a309ec075815110f9044600e806501b249bc62084d923da138c7b38111020a041c50a91e3230e22340d48b7c825b007403280d918820b8c37e812d0af6223c6dd81b109b606fc444800d01d6079412680a30e2600a422d80bd10820acc749828501f90936171857b1b760a547d2865083cb2c345498aa915762ba457d8b0f052e0bfc19f41bf83620b8c096801d00ca03642bd8dbb111e47b427190b324ca20545a28a151f0641c456382eb050227620d8c2e3025a019406c857b1b76223c62081b120c225144a881e5113226a414092b905fe46045028673060a193417489fa836304b42bd82e3003a1bf403280d9188247b427192650b6e3e0c3c889d923c6461c41982810e2641c400c824f21ca3952096c06501b231041718067158e2dc483b88ff142a17fc09681f10dda1c940d88a7e825b019417180d900ce2dc42ff8a1511fe41dc5638c4114fe04b427186ed0e4a06c65fe89af03662e22096c0eb003a0b8c032806723da0444082810701b241dc5a28b710bfe2b1c62089af03522232088c2e3003a42ac10082b880cb16ec2e0801d0222138c1718065139a2224006812d0b0209340df81b10ca207a439a424d8b0215ec00689cd05c625144a8889903ca0a04911907083cb2c345548ad915d20bfc05a406585c61bf408884e300ca04b42bd87850f620452032c2e3003a1bf408884e3025a15ec03284db24b62dec0dfc4db01461c4c014845b0a36031c1eb80bd046e488c159889280cb34540b68785058e0a0c17f8065153505b660a8329161104b600e811105c6143c95181510b4a019c13d812d10fe31f2088c01d0222168c26c80ea8223170408880ea825b0c740d8827a80cf12342bf806682230b8c00e91ed0b4a16a42bd8295158a2d145769070803b0444273801d0b7a00740968819003a0b34088415b95be126446d412d82220b8c0df8c4101b22d3c42386f309c6072c370815b127205b419e86fd109204b452889e714c6114414b86090b321ef2096c1cb05c604b41d58829023505b606c82e30d9605b44eb415b85c6302449789f902b606bc07d821704663c120e2cc2918ae2aa45d28c4518b6081c1e89048837f16ec00e416d83960eac7d081451701056e6048c5715522e944fc81af105100de0f29280803b044401b84e3003a02e41f781c5064904b61648ae8803b044400e81238b8a2082032c4912455007608884e302da00dc08884e310ae139c365801d0af6048c0df815b049a1674230401d806e044427180650f660074940812d1b79093630d8a4d06020f6a091ca4d0b022734144893912a2140c2ce82c5049a29444e289e708a20a5c304838121761acc091424d849a0b26582849311c9093608d83010b3a140c1038fb9209605146bc8991035a03ec4ea8fe91e3e07a412642c594822f545748eb71a950a2662b8aa9174a27e46278c35125e081c0d680fb20963c7c7f482b5049b032419041bf85fa30bc24f891e82db18ac44c412d83fa484c14485c6823746bc5f3401d806e21cc03283630d1a04443ed84e30a1e007403d81b1040206fc0b740658222138c09684e7113204b44e6811b022200dc03284e303a605b451485c10cd60a1c1268a51148221ec52e424d8b020c041268950850f44d4691424d849a) (q (ReplayFast.packedGroup 6 0x946006872d046e07fc00782510b860a4a128c5a9174e095a127c4e50221048e15a86ad05a9040e8f892c108190316007800d053a08dc32f82bb03f607d412280c509da16fc76085af09ce137408180250185040e2dd824b011a41b421e81030692222423081150d3a180481a8882818b091411b800d053a0aec0fd865f001e15ec0628341050a1f2403f866c818b0a7432f82bb03ea07ec440824b0122023405d829321ca09642da80c5088e0f34091424b8b7200b2123c47505b10916271800e846f003c2718dbc842b02ec0e2c2931f3d003e006829d001e071421a8f1d091246fc11b82d883c3156444241c5801e003414e81e101d607142de800d038a003c14e84e1042a16ec59c4215801e071427285bf042a042401080c2842b16ac02985450ae60ff20e2c00d038a003c244829d042a08de07584e121d2157210ac0eb001a0a7400784e500d20b620e2c00f001a0a740e281e1856a21e20e2c00d03c2003c0e280eb053a138485885b1167107160f085a703890786007823315aa07840dc821483c3003456a800f0466122414e8237049607840648447048e04b61b7857b079a04b20f0c24503c20b62125c23309c24a0459c82478b66199a11bc00d0e5a16a411b80711bc6096a11bc1b9001d082e93b82d883ff024404680bb0ce107860608068838f439442840b39c5e201a023c023004a147a007c00d001e41ac02381c70165011e02380ea823b00840128462808f1384059804703e204720e0c5b1038214fa059c0b30b7a03ac006829d15aa0aec0f4865f0166170444084e1041607fc282921d1ae502ce075800d053a2b5415d81e90cbe011c2f9800f11021384059809703c245748f783fd08820f120f0c20b1012140c0ff41bfa3de214208ec0770a7a12a2036d14d00d902ce2f985a908a6164a04bc803013101e608e82d8808f003405981bf008e0a7428c807701d613942e290b303c1011e0df80b3001a0a742fc807703b6071c29e82030a3e011c0268055012e16ec03c4097812e27a409641bf81d6003414e81bf016601dc0f485f90a2a140444084e10b7a082e27a8c410d9e07fc4ea86dd169d07fe22b8a2a83c3080c0eec0130185074e42f800a837f03ac059800d053a17e4272807703b606fc0fd81d3025245740128285058215ec872865283a707ec28d80c5073216ec2bd90e5079204b20dfc53d0406031428f80470b7615ec428812c837b0a140f640b3801a0a742fc90d50a2201dc29785330402439442883fc801f00340078f1d090602cc14e82d90aba10d2007c00d053a0aec0eb928101d6003c11b80910885003e006829d001e10d478e91bf05b210ac0ddc5150d81003e1cb800d053a41fc2f980771c820304007415189ca003a03bc00d110242aa006c077001a0a7c84782f504ea2082096c57f0247002c1ca85da81bf14744e34077801a0a7c06f916523c213bc006829f00ee037c8f082f5211e462413680c281bf003406f81c705e5037e006807701be048c14f82f50496091c1938629053e0bdc86584b309b9048e006864f02460a7c17b8f730375037e179800c81b3109c71b821b1c9101de091807701d501e62bd81be80ef00340a891ed053e47e403b824b05e901de006815100ee0a7c8fc908f0a7a06f403e90e903b501de006829f02a247e40fe80770b5647ea03bc15120ea003414f815123f207f486c8079211e06f4082807d05da01dc2fc914501be14dc8f6407781d6003414f815123f206f415a81fd052a20ac8f685a501b229fc03b8ad7025a40f20e3c5b5038b42c407541c19bce15fa0dfc8511a610546006829f037a0544028841505ed06f600682e32499063e1e5902882a346c4006412d9726081c592407781b2328c03b8ca68257071c1e3800a80ef32945d8807718f232941e88c908113022417b412983b6177a091c4e101d5046e10590f48223170c0614079854220d2033c1f503f60abc008402b8b523d2200ec4c7098a2d5a006c01d001a139c075401d89c20036094800d003a00ac86087af00ce1e84091909080cf04a400e802b2182136c85690750b022e3c5b88b9714fe14145c08451166d00ae01585bd003a003409581bf0252019c03c8111050e2544096818f132104466a58d5913f634446b18d610a0a0792015c01d001a04a409581bf00ce01e40a889cd022200ac08d85af051a07040de8d2f179234ac13e8d32837b160483081bd08a204b45f68d971b360a5c304850907a20dfa0e0c28d0b5e2f546ac8d5d04fa358208dc151022200ac2c089cd023634bc5e48d191a2234cc42a8207052e224208dc7eb037a046c096c87b2055046e5ea8d631aba05246b0407990e616cc3fd807903fa0a2c0f0812c80cf170400e800d037e019c2c0812b025227342dd89ef0222074c08d8d2f179234646888d2b0a060a5c30484510e921c9423b411b801a04a4095801d037e019c2dd89ef022207044a883591272404c38b870308ee046a0e0c00d025204ac00e81bf00ce16ec4f7811117aa35646aa8d63066a3572088c581139a2a4c5548ad915d22bec58581111619019e43987fb03c20dc403341bf825636f20dec9911a96063e2498d7882b7352c6ae8d11113e3582095c01d001a228c93884428253007409490c1025636f2094c15b0252063c2e2869d1041056e095812901c2063c2e2849910ba) (ReplayFast.packedGroup 6 0xa7486c85170b120ff2034c5bf1cae0a7426c834d0f2e14f400a812900d201de15a82d080d3136408d84b501a900de0158005001a003c14e80370af601dc04b87d7018e07d407980690c4e4a048f787cb088e01f41a0812a80d3003400280370af601dc04b829d0fae03cc15a80ef09ce0b4c275806881e721cc8f78bb681df003c04b8077000a031c0fa8037001a0a743eb82b50af6496c03e834105a603cc27680ef020a27fa079c9591681025e03b80370af600ac002800d001e220406381fb03ea03cc31384d5250247bc3e58097220a00140fa81fb001a0a74016831306822d02079c005018e07d40fd800d110201dc01b857b0056003c92d80f302aa441404b40f3801e003403b888124b6001406381f503f600dc2bd829d005a0c4c1a091ef168103be8f88b40819b1adc84140c79b7a01de01b802b000a0034007829d09b247b42db919f00ee041415a84e30cb101de26c818b09c20ddc01480f3025100de00281fd006e36f2025c08d03922fea01bc00503f207f4007800d053a436426c91ed09ca14c42fc87c7006e0ad42718069019900de06a842300ed00ae006829d005641ac21a823b0d12091c840402b8b76003c331800f01de041c0068005009615ec01b829d0fae031c01580050a7a466c22c815e818f001407782b5001e031c2d480f50d4e085207ac005018e07d400780ef020e0414006804b0af600dc09c8096818f00340078005009603bc14e80c681df003c331800f01de00ac007800d110203bc10a800503ea07ec01b804b0af607a414e8d15012e140428d813903da057c07a814f02a227bc4e6815b21ca04b20a8d1ef02a1057e00281bf1a61056e4ea8950825b058c0968a1a82a3058c2bd81e9129e18bc096c1c903d5025e002800d053a044c04b8d31038e47bc15240ef801a003c00280371b79035605e804d1439012e14e90d903fa07e4287804b247a17e407782d8806f0a748f685a90b4a00dc063c107056a05ea01bc4e509b2108c0884005801a003c14e82bb000a3c7421a817909c64514760800d053a003c15d80051e3a05cc0bc817720d610d42718037104e171a01bd08f047a031c22f4005801e003414e82bb02a2035400285bf22f63b042d789fd09aa4a0401b8821074100160a8800d0e5a003c418815b000a15ec006829d05761f5c064844716820d04096415b801e003406a829d0576041427281ba81ab16ec00781510056003c006829d0576041408381510e5a07fc09c80050af616a48f6815f018e044c11c81a30f1500160a8800f001a0a7415d8107020a2d7c2d991ed038a003414e800f056e054440f82bb020e04145af85b30ff6073c142802d000a07845ae8237038247b42fc844d069203dc39680d514364ae417f8b4c81ab497493780d502b50786006829d001e054415d8107020a2d7c2d987fb039e0a1401682370e5a47b42fc844d01ee07140f040058e0a08e4167825b000a095a0f0c5b303c2084211bd2110b0d084662083490382345431582c7022a180430787550eb61bec31c846f0c923aa410882ff050220b42e84211849a0bfc55641e1847206d20eecb87098a2dba0eaca77098a29c20e2d25301d505460a88dbc816702e4059415f801a003c14e82bb020a17e404c84631a620d0406483c882a3003c006829d0576041c39684e502a2057c92a85d30165057e0a885bf088505460af800d09ca003c14e82bb020e041439682950af602cc0a881bb89c6048a059c0bb11164394059415189c2138c14e82bb020a041c09c85f9074248f40a8415f89c6003400791ed0b4a16ac272829d05760414091c12504ed03962ed85d50a6903562ff866080971694025407785da0042025d2a31651003e025800d1e3a003c14e807701ca3dcc273815c80ef0034025908f001e3c74835829d0c9e075c03b82d90d1209cc8e181bb048207ec16f9047005901de78e84e71d71012e02585bd00ed031614e850b08ea157203bc00d001e012c11b80d503f601dc15a8655021220149354077801a012c062800f053a220411b912121560b3c0fd807709ce057a03bc0c5001a0a74007804b041e08dc44090ab03f6048c6e284e323de01dc10891c31d9616d40f681e120d9057e107811306a213b40af41238b521f7a03bc00d1102012c007829d21aa197c22c826b0b82310403b829b0fe61fdc2718a4d0ff21fa43db82810f89031602585bd038a003414e8123001e012c062838f001a220411b81c503ea07ec0fe84e3053a470c1258091011a02ec14990e504b216d40f68084818b031400741c5809616f406ac00d046e1cb4855836b0096170494080d50b8a0a4a06ad21303720952062c4e320d9012e02580c503aa48f2062c04b00ee08cc91e404b801a0a740628123001e012c27685bf018a071406a81dd0ac103560628489001a003c02580d505220e5412883df1a8a49ac341425189120e542d584ed048a150c935810900260b02122c52d10d90356007804b048a03543cb41c58b76012e062800d053a048c0254161838a04e2025c237018a094411981610ac2012c13385b5105d099e062825102c215840228489001e138c223812c82c303141198251046e003439681ff001e0a742d984e702c2099c0e0827b04da09d412d427b853a179413ac0a10b720bb2133c5b30466099c333826d84da1782133c1b90bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40e18021024e004c084815b0f0d03e62318128815729dc5398a6714d60aa4534405980b2122c539401181060fdc08a80ab002206541b380f901c904be0608292822b0044005410d9152133446a40ad8bfa17fc57040ab802215f404ec8730c220b8a043c053056241d404e406d892e459a01bd14f0a8202b2008c87305c618442b8812f002200dc83a8105020e073c222917301f214d41e0403787ee0044158887305c618442708037091243a42fc852b219d01660cf806f026a49ec2b1927c806f21cc17180f9002245cc097853509c21844158848921d217e42958629078208cc0f882b500f60ac40448114802304bc43982e30c22004401b853723da0fda01bd0750c2215c40aa807b001a150c31383f705760a8c327887301f213841bb80bd030e47c489781a90a6a021c536803718c645ac02c8157198d016644b86d10da61c1c38d8b15230632cc66e82f919a100de4aa8953129625340868946802304bc43982e324ca00dc15783f7006e08040fc86110a5e17e429b8629002201fc0aa8ed301f221cc8588ffd00da064c18b914d00b243440ad88ab029a23b202cc53500b101b601b81f900fe055476980f900da13dc29a815280db2c9c036403782aa18442b8887300f6193c1fb826b052a3b4c07c84e10b8e1b2c62090670106056c34380ab083a059c01b8c6311da050e0a1817712ee11f44c241778502369433940ab810614d42a088d1116602ac0b441558cbe07f42fa8074825f21cc17186110a5a04bc158805306d2039c83a8108825f21cc1718ed30c2214e42b883b924ca03e432783f709c247b4365812f0cbe42cc2fb815520ce0994869889282ab0124439815b04ca05520b9c0d92041059e46a88d102c711f446b41558c9e21cc0aa85e504b605a413c822b115a22c431e88ae82b7318c76d8a1303561eb2097c6110ae20ee40ad83f723da14e432784e10d963b4c07c8873025e419c2e381f121ce08fc19b412f809215043f1812e82bf0a045bc415b8c2214e432780490ae20ee476980f910e60fdc27091ed0d96100c185812f24461792097c12f02aa05a4958412f90e60a540978c631db6370c5188a1f149211f451f415591a2235c46f822f1151054e2708ffd07c201664768a2317662af45078ca9196601646554151835a06ac633407989b2494485680a880a3448402881f900f209a20a7c1671f56059c7518efa829b2e741cf8e9e80f314440cc80790059051e2d9851303ee150a0a0cdb71b6904e62278096825b083c919411d823a2d9c26689ce824b0b4472b82d301820492095c8d306b22352091c61b0c2e24aa05ac5fd099602d2090c5030bfa148c94a871f0bd63a3a00ec01d09362d9a08ec4c50739046e2658c7e81ab08ec0cd80a101aa0b5a023c619008d046630d8a2e822b06e441741138b3a2d1a086c455113d03f637788c081eb078c9404017802e107a079c29d0e8103be0fe881e81d7447c00240d58a360f5a066c10d0009031e2fe8876818b13643e940b3862a162a051c61b03e5025e265820880fb004c0594029805204140a6407982420b4a03bc42701b238a2034c4c70ce5011e30d89f0805708ec0da402588ba0092013c80b009e066a012d2250bf1003e3068004801b17d428885130e610016012800d001e009c26d800524b6437408c4005801e009c9088005001a051c01580471062041414e81f500fa0c4c1a180fc808f009c007802b014600340a384db004a01e201bc8fd0b2e23ea013c0050b7a009c0158025000a00340078037008e0b6c062900e808f024492d86270f9500de006800f000a00ac0138037053a470c01281ed008e041c836838f088e43941e24047801a0a7400780050056009c0a380372386009485581fb03ea00b4191845d024249ac8f9855300fe002c22583a8806f0a7486c85b303fa43542868543067236c2015c0251b79009e0758025800a0034007829d0b8a009427185c1046a009a012c4e10056003c0d88037000a003427285c501860a7426c8021004a108c06490b303da0ad4271846305a217e42aa855f168100de00781b1069a001400685c509ca1cb40ff80c28057003c006829d23da16cc002850d03e243643e390d50b8a138c2708377023a06243344005801a003c14e800503d200ac01b908f1e3a3c8c83584350282054c11581d709c616241899145022e044c280834501fa011c04b8e67031e2d8a023c11508c218040c782490cae259201bc00f006e43040028069056a003c0838047001a0a740bd4069801e00dc26d800d110201a403b80a300f31a8c0c5819d039101de034800d1102003c01b804709b600ac002829d0a7a005409480eb08b213b4066406989c600140068047053a00ac01b90b3002a003c27292110245011e01b9075001d00de002800d053a00dc2df8e5700ee003400280370b7e395c14e8079008d012e1cc83c4808f003400780c7000a0354015803703ea07ec26a804b110201a42df8e57053a082c27682ad008e17cc089808d2451011e2fc804701850356007800d000a00ac01b80691b79031e025800d001e00140158037053a3b0408d80d50a7a12d4094404b801a001401b85bf1cae0a740258079804201e4061409792f226444b483a51359012e00780370f2e135400281fd001a22040158069012e02e40254097801a001401b800f03f2) (ReplayFast.packedGroup 6 0x124c55f41899c063eb410f8fae81834a448e480c08117022c20b83e90de1040632091390201061e1db877082af003c4cd412d801e2392092c00d07c904764b781af116d046e2fe859d0e9901467db8004803b001430a82e1000a046c92c8051102200740ee81d50c4604748a28187060a463414086d50c72187c2e640518236062408e84bb24b60ec4891829d05ba041c082812d024a014422c919a825b0b7414e830d025a074208dc189003a047486084bb0c3e18dc2838ef91ece1f741ad850502360a040ca87690c96055a0cac6370a0e046c140861f0c4606548c6873f0da9065608e830501e2065208dd257023631ca0a3c147205a15d48734195832a2b046114195898a12520c7c1a10391062608e8d15218212f200ec4bb1d820474908801c830f2cac2628b2e823b293451485dd023905ee0a1862c82f31c4418c85ce82ef0d648d4901282e7001406cc0d90c21016e02d83a70746387202dd007075e3862015c1730009009e2d9850f244208ec03d802b00b6009a0b9c61505ba255c00884e319d6124c663416782b6057e16e801082b718540024157853214920a9c6270f3d02ce90480b3035a32520a8c151142d050e40781ad1072325a09dc8c5125a4a944a14129800a184400282bd057604a42b78011246203ca09cc09d119104a615185f7000a04a41c88010825315bc1c68c8c822b167426f40f78bfe4052026c04d233e080a06cc5710015030620b83e90ed502ee1d081da813b027447540b9827202e405d821b01b211cc6f840bb9c5211cc6f740b9884e088410f8fca815304f420781371dbd027e76d809f026204ec6f6409f9db609bc6ea409d850223f204bc0970902016404ccb6f05022cea04bc06d00b301647bc8f7d1d1600f47bb4059826a0162042c2b1006e425c05b4037819200dc1588011012e15d4042856f0aee04a4860809e810b15dc2ba856f22ba0214860809c812f00dc7b682b5056200442bb85750ade0b848f684e10b2a030404c89df1246025c46f88dd119e233446a88cb11ae2364303850305fe113c14b8230812f041434a84e123da3b4c08380f701721eac70486a90152494405d811502720a0449a893d128224cc2108096827305cc2398f65051e37ca08ac115135502ee4bf896b12f6260c43d895c8173277c8f68595020a05f405d83c506921f5c860842511e623e447b88f111ce23a447d8607089e0f3a04cc0110ade0ac401b80c109c2041c2bb857505c2026405680b902fa1eac03cc079024f049c09c848115362b945668add05fe47aa09ccacf15b62bbc578887b15d502e627091ed020a02ec1e283490fae430453d8a7914fa29ac5348a7114ea12fc0514099802215bc158803701820414170869523da3b4c0838f6d056a15dc2ba80b902fa026405d83c50fae430409c848116762f5c58c413996362cf41828b2c81731eac70486a90ad902668f684e1020a05f405d83c50fae026486088150a0204e405c8481184904e65ba8b1b03be2cb2094d15d010904564bb896702722682060c3b306820dd44e840b9944a3dd2042c7d7010900de0648036813f02ac47e409d8f8212042498b7280b33fd47558fef007a3fc201bc0110ade12241cc8f6d056a0ac42bb857505c2016401b83c5039608cc10b809d013e09c49408447242623240cf80ab0c59027e0e585c3238e027c03888c9033e18b403880ab862223d204ec1cb0466085c04e8271250215b42239213015502762e191c70ada027404fc1b90f7242b204ec071015500de2448233042e03dc1a487d710da147c4f583d9215a102401b4091940225f201bc5010be6072c27780c1015e224c01b826b1442248c464819f0826163202cc0110ade12247968233056215d427090e90bf2093c28f40378ada26c453a8a6b14d20ed4533401190e60b8c008913110e60b8c04882af0eda184443982e30022024401b80590ad601fc439800b0aae14d404e844b09b642fc203830b031902768f684d90616060432182532251024604e803700b20aec151864f012221341b38629081602f427083f6812300442ab887305c600442b5803700b20aec2fa85f701060f54048800b0a6a112c04f90bf07f20d1a048c873006e016415d82a30106193c26c800b0a6a1a54185818680b321cc171861100b20fda036c15f1679016643982e3002201b415784e10ace016400a853d08c6154202cc00b00fe44440fd90b323ce111402c406d90e60b8c30883f701060b2c01b88730022193c08a87a0806f21cc171861110e60b8c0088037056201b42b383f7045a04148b9887323da016405c84072182024417a80bb8d2a0c2c704409189b242b404882431ee645b406140b9a2e608b402c9111088901661308534806f45cc7b682b5002221cc17180370172070c01180bb042644440ff82930fda01643c14127955a2acc5558ab710f62aba01bc87305c6184443982e300220ac415a8037016f45b41af406d8ace002a01bc3f70ace08b4244911122e621cc005812709ae42b486e8b8b052a09ac01b841d07261384620806d11921a1c0a18c62806f14d401b80b70819049e116848922e611140e9401190e60b8c008812707aa0ad40a9812900f9054e05d925522f60a4a094c011017604a443982e3024e0fdc42991ec825315f495185c6824f0044439908f0046085c00990d7022b)) (q (ReplayFast.packedGroup 6 0x24a483c892709c2248c05a891d216623a2065c005025622bc2648157125a032c091892b0b2e038c096874d0e060434063912520f224a4493800f022a460c0f483b11201038e09580e30009032e09580050196038e7db87f48197001430880050196249c2ba81168197001408b856f1252038c48f8157125a10bc06540e3800a045c007856f1252247408d80e31245046e0ab892d0bfa04ac45784c9000a046c08a870303d20ec423b890082af055c002412b800a04ac0abd10f022d04ae474892d025624a400290c1123a247c217848f018e41e449380cb86b2032a0a4c47d123d04b62ff891e825700148928117818e0436247891e8207165c0d140c1927624344cb89930c8a23d406081a31331030610385471da614242d7802916ca09f4392872b04f2175c2ec872f0d3e089c82e80c10b09019617f8064819b055c4868fb712760a0406c88f501da188417f8303007e22f486084e712be00344c480cd01aa48840f48177132503b614086e7231a00fc369869b0e36428c8c181e901aa265a06cc93b0b92151c182803f053e47341bc85c7047623d2066c149132d031e00280c701b200aa063c00510e623b40638905019a002a063c0c712aa03b448d800b03fa0352076c931001e0a04063895505fe1b9c2e08952818f23b4439800b018e05cc015800f12620a042cb80050ace254c2e6873d0e36460c48280cd83fa0ec2063c1730056003c49882810b2e001437489530c26173439e871b23060b744824051893a03b2007c051001e4304464405180a200e44698005018e238408680cd025a23742ce85fd0c2e1c3c38a88d50256206c1e98113224a237a063c8c911a6014401c800f019a04b446e85c10b52237c7a488d90256031a028c00500a2040c469810d89962352081d211001d0146007805109b2443c09688dd0b46238428285990206043491a88d2821b044c066812d11ba0d54209405191b6040c007921111a6131c02885bd11bd040e00786190c2e236415f88e080a304b446e88d3019a10dc8878112801f00140b1910f000a3edc002911f001e235446d8117000a44944658039001e4ad446788db021a235445480cd025a23743be88df08f6235c028861909ce2362028c59d0bfa3c2c3b189dd067602d439d867f06ba11b4183830902f205c421484331fe5003e002810300720434454812d11ba17f42ce84e111b2186421c8715062a003c47288d5019a059c089912511be0cac46990b309ae04e40284167825a237406684e111b218641ab82ef13ba23842e088de819b235400288c9019a22a40b186230c4204b446e816711b64304469812b1f6e233c17f88cd02961cec88784a3007103361808303119a03344674167825a237485984e10c2a234c46c82e110f6233c470830324a222a20b1c11311aa123c46d84e302c5052e38c85ed029614a2096c12d02d241e40b3416989c604b446a88db20f2045e247811282073edc46740398072045c581403991c6138c579848115cd00ce0588102804700cc01c40178046005a0a3c45b08f104ce14e838a8233132c516411791c6124c5734113822606544684113800a03be30a84e302be0012034c42f00d103ae089813280d716d43b7834f04b900fe002803f1f6e300201fc31501d603bc623800f189e2a84035910f007d03be01f800f20f2313a076c497001901ae076806a807f00fc60940eda262311c0028c01189a0a042ce864b01da3134006875106ae449460940ed8a0a1704625406b989a3004140859d0bfa2494597801d00d617748608c3b13e618cc04ac619060641a2035c06b001e313a035cc23189a167c140800d174231240358c1320f2311c1ac802880d7308c626859f003a00346248ba1040e0e6c1a9842d24d2112c39d873d0e321b6434d871b0e160fd411182272306311c04a81e900d6312c2d9825d01da01ec8ab8864807f003424b8924807300e401f8dca811305a405c88b880df140c103854d08e60b0a028c6250ce61b5c20e816b063d00a623b86812025009e78b8004801b03ac028800d1aa616f46a780271a9a2d9c08c81e900dd009e5b381fd001a354c0028b670b5e2f3490191d71da600145b3857118fe03bc4b78a39039606ac7f4400d979a31fc0028b6710ba06c46a681fd02b6009c17f8303185e28e414f864f1736430408b8029001a02140a3912d0059009e0028b670b662b7c140808903fa480c6a7831b0dce1b4c617871b004e460c6a8408996ce0c146178f6703fa02220d8cadf18fe0a045e68b67003a17f42ce832f185e0e0c1bc85cd1aa208ac76841998c220012037cc7f179a2b7c3af91d71a9e2d9c0fe81fb1a9a01bc0cc8d53050206a68d48dbe8333443c002406f95be35344b78cbf21ae01bc71e81990af906768878872823331fc00e8adf033a30bc30d82ff0232354c08d86b124fe03ac5e64119823200120cec19d01d62f340028521169618fc6a88adf18fe04646a981a385021ce20cec5210a8e28e4327829f18fe217400291cd032603541d882191e4a2f344b7836b039612248eb81ab0a3e3d4c0db819b826e384208ccc7f07622f342fe8521023216ec31f41198b5e00740cd8119185d066e7608089853e022432740d58c9e03545a58b4883332b7c8368cbf2222353c88f8503179a081c30482250d321a5c38c87030a4e0e7c79d41959586) (ReplayFast.packedGroup 6 0x4304473406f80920d242ce8029001d01260078047000a18441a4911f001615bc83c8027122a26844d388fd218218bc0144047800a447c00b92650c22002c1d980b10ade3b4c83c861505c2009c0e5809f001e012403a8047130a245403789a680eb26744bf890f00df081c7a984731fc5011e02381e9000a1844058911f002e499430a82e10396027c007800b069215bc2ce85290e2e1c8435887030d3e01d4037897312121e3449a40759302242c3c689368093001430a804703d21844058911f002e499417081cb013e002c1a49079004e05ec2c680910b3a14a438b87190d621c0c39d859d009213cc2e54049801e001488f861505c20122037c00f000a447c30a82e108f6012694b890d01b218240374047800a1844058911f002e499430a82e10396027c007800b076615bc769803b033e02e4048403b800a1854170802b804e488a00bc00b000a18441d980f3002e0aea012c1cb007205ec0cf4017800a002c83c8611076603cc273802b0ade005c002861509ce03cc88f8193211e0094443815d03b20342012d2270102037c00a4017800a1854308800b076603cc83c81bd003a07a417084e70056072c0588349223e15bc76980270d96005c00a802521ba1404204803b00fe011c0418038808f072c00e804700ea012495a89c100f62bf2023c6190c3a186c02389b9187e30b408781208107050c04180c7010e02f450540c79746315443789f6817b021c4f286e314bd021e08784931dd605146a4408394ae00fc6bb8be5192e043c1da407f8d1e124c01f82ff0fe101d60e580490b1a01d403d89e3140e296c4fa807d85021b9a03dc10f09263bac6a38145186101d66c28a5310de2f82024c01d21e100ee0e5800f016a1fd4491803b0a4e1c5c35890f1122a250c93f89a68077267445f886f121d005e00286150c22002c1d980f320f206f400e81e905c2139c01581cb223e1d9405883490ade009c913809f203a003c4ef8923009218a41fd803b0f9e005c068403b8fea07a4510809d0fca00ec06040498fea16542d385b50182027401dc13b21e223da015c2bb037a42fc86084db09d2102c00a80bc8017001488f86150c22009c008802b001615f401d8075004e00ac0028611001615f483a844b0092031c88f8615002200ec17084e7010614d496f85f505620a8c14f810b10e1002e002911f0c2a020c30880270ace002c03e8129055e1db403d407d800a18442b3800b0c2a020c01380cb00f7155c22485348093001430a802b05c21844013857d20ea112c0c7804880eb455c043805b81e60aea028c0270b8d0126002911f0c2a004401386110afa00ec769808300860ac4043807b25be14d40894043800a447c04f82bb0546489a01dc0050c2a184415a82af0a5e0f540b7402b800a447c30a801105c2184401381cb0092010c769857d007601d403d802b055e01fc29792df00b500ae002861505c2009c0e580430076012403a86110afa447c769807b02aa0a540158083033e014424981ad142101ee002911f0c2a00441708027056a48b48b9857900fa15b2015c0e10076009c0028611008615f488f8ed30092185417081cb001a01d4028802b19ce319c50b8bb901f6040c1038ce91dfe0ad403d40e18076001430a82e100a2054203ac027000a18442be911f0c2a00448ab8005223e1844058852d048a016e04f8025244d00ee002911f0092185400882e1004e00ec0bd80e1019900ee0638027000a1844021861505c2072c01d80b122ae112402d403b804e001430880430afa447c76980490c2a0b840e5803b25be0e542fa82af003201d486b8295033d00ee063803b02aa0a5404e8fef073e3fc201dd173089200ea066c0cd252d0386002861505c2043424780c680fb01d414a4043800a185417081cb223e18440138567001601f407080e5025245cc065804281cb072c157807f0eda010e0728043091e25da021c4310892010c70e40e5891e043203ec0050c22159c07a4049801e01440894043875a400a013c00502b6066416e85770022138c021800f004e03d2021c00502b60b740cc856b033a01f40218577004e002c02885bb021a123c0604043800a056c0ce807d0396045c02182dd033215ac76980e50236067a021c00502b60b740cc85770022009c005856b00fa0394021917321ae0124327801909ce1b2c1ca814c822f00140cc8577004e002c02881168237175c0cc4117800a01f40cc80270aee002c45e848f116d03d6028800a815f02bc45588eb035e23d2057ca4f1076272a03ec0e5000a067405780f5024a15c47d3925500f903d607a88530009045627382ac81eb02bc002815b05ba06748f685bd0b7606642bb800b01ea014400740f580a2030424788f081c7045456840afa42203940ad80050b5e1e6c09280af0562060c2ec80c9033215dc071886a815f001407285af033a193c15d85bb01ea095c0578610822b003457b8afd10f62c02060c0c1132903960ad800501ca0abc142910f1e2e0db2072c005221e0392086c11d126903960ad82af00fe038c072817281c700141a091110729032e158822c816b02d4065803f01c6138c49040e381c6052406340e3819600fc002910f0c2a44944968929001e0b74170890112321fd408184a124a224aa05ac0b5018e247c065803f09c611f449040b5923e0014065803f224a))) (q (q (ReplayFast.packedGroup 6 0x2e3434587170e0611da012c027170e001430a82e114ee009400286110c2a0b8400590790ade009c01081e914ee447c00a9227056a0a547698033170606a458f403397c2264c6c282071e3204c47b440218042000c002800b20f2009c30a82e1052a005c88f86110ade3b4c0198037008a00d402083110cf9011618880388083124c3e0403780062d6c0068033004200140059079004e18541708295002e447c308856f1da629dc01a846d06b22f844c98d85040e3c64718922d026e3da201ace47207e087480f4033800a185417080270c2204e4019803913760262019c311221100961408b3e80430324002861505c2063c0058611077647c41e18003002e15bc83c911f004e193c016826b00660084932802480670084002861505c2009c09c8611006a009c020402d8c9e06340c282bb09aa06943994025803a226c14a81cb00b2277c05a8a190092186c0a08747065e20dc38e893d12660cac49a40218016001430883bb00b5000e0058003000a41e4308856f223e499491382a3138e047c01081108007001430a82e1004e000c8f88045004a47bc37f4025800647bc002861505c200dc0078027013a002c83c8a210c22000c01989df223e00b41dd8093004a193c023804982762662023c0ab0c2100de00280270c2a0b8400180450c2200b400583bb002e47c41e181cb23de1bfc02c8037006901168f8829521ba47bc0a94037806e001430a800323e20b84013827923de1bfc020c06d0902026201bc0050c22185488f802d0006002c1dd80330126009407991ef057500d601c831114ed009602282330e860212001c0050c2a0b8401681cb0006003c04f82b1056a4ad4308800b0ade41e488f8085005600941ff8a77000a185401380390c22447c04282b1056a09e401283108063066c7a9402580d6484c073858f138d000e002861505c200b40e58017223e1844005856f1da6009c0018025013e007401880050c2a0b8483c89df0c2215bc88f8281127a24fc45889030a06026c2ce8719041a36fc2a780b4804b000c13c80050c2a0b8401681cb223e1844005856f1da641e401382b5056200942b68281013a1e3c0359213010a2e9c4e34003800a1854170802d0396447c308800b0ade3b4c01380370082000c15a86290056009401a87b904ba0c42001c0050c2a0b8401681cb002e447c308800b0ade3b4c013809f000600c60bd8915134e25dc1038eff08da3f82001c0050016007430a82e1005a072c04f803700820f9c00b911f0c2215bc76990790736009c02385dd21ba1f3c02580510b1a04342ce805309e611ec2e88a010e761cf438c87070d36000c11481e90576015c0994003806201240014053800a18541708027025e1774005916f01420aec09984ee80a30144029846d1dfe375410e80311dfa45bc00140539c2e3f84018821d1d5e45bc7ea405193be25c445b893512da167404a404b8396027c0258f031fde3f742368973040e2422025c1cb013e1634086859d09e6174439d87190e0e012c6ed846d1c8d012e27983e7006201247938405000501263b3846d08ce1cdc21f898c808f001418886108083001430a82e1005a072c88f80270082027c45e8999252e243449d80d9060603b447a4041800a1854170802d0396447c308800b0ade3b4c01382b5010a00ac012856d019900de002861505c200b40e5911f0c22002c2b78ed320f220542d380370182027c15a856c806f16d42d380050c2a0b8440a8595005a072c88f8611001615bc7699079004e010415a82af013e00dc00e89df02fe0bdc09d81231de101060e580af033d00de04780050c2a0b8401681cb002e002c83c809f003a277c05b85b5000a1854170817f0b4e1654308856f004e04ec36581230ce6139c199841d009500b600b80050c22002c2b790790c2a0b8488f8027217e430426d84e90cc600b48a88041040a47c404f800f013a00dc0604041800a1854170818e806f001430a82e1102a430488f86110ade3b4c83c8205080e0f1401a82af002a04548ae4035833e13cc8129045043a3932016c00521821854170866309d2090c26d925b004e42fc40a801707ce447c308800b0ade3b4c83c839b056a0ac40828107006e051c08a84e7005a3ac40e681e71e5600cc80e81870092103412f817d006a00e42b688fc806b00d4020800f06220302020d27d1bd6034c020813f026a37da020c191027e04d46fe8df11bf613cc02f808a806b067c0078047008237b47a98f511ebe3d7420b83110069010609b8e1d1c260e1c70d8e0101ae010419684170695011e70b81371eb1005e002911f0c22002c2b78ed30c2a0b841d98017056a0ac49168053008e02141f58887203a042486084db09d2198c92d824303ce03a2023c0050c2a005c158800b20f21f5a00bc0050c2202c488f861505c2005c9328047031e027a024c66300a1011e0238005223e005c932800b0c220ef41d9856f1da641e430a82e1001e01240378993133a25fc487893d040e040c4cf866312c210bc7b8847320a901be0248047069201bc2ce85fd001e0014308800b0ade1854170911f132a244449f828100ea20dc4b19019098e07a4197864f016901d60028611001615bc30a82e1217e430427485a70f26007436f89a480df012400780470692001430a82e1223e10fc38c873b00de240c486827f120e) (ReplayFast.packedGroup 6 0x43d412f9251003600c600780ad024d006e014801b006a003423680ff094e1b34332401b8062006c01c805f0ee6086c7168e271bde035c01b40399c7638e46f88e3501ae017401bc197011500c6110821f019e062406e90108053018c43a8221043e3c4a012c8b1115a231403e88c080370624703821b1c09001e7fb8007078900060ad80050006184401082dd0546138c0af829f0d2a0ac409484e1002e00047fb8ed50789005e0ad800500060b8401384d70a8210940c590670b8d0006002800302b6184401082a1053e0b74151922709c6008c0d3815f07361a54158800b05c213c4013860d00360ecc01285830002005c00e4025800a000c0ad861100420a7c16e82a3244e138c011815f20f21a54158800b004e16dc8f690cd0086022400e4023853e0a8412a80712501006e0ad80050006184401082dd0546489c271815f07360ac400582e1004e00940148a2304c60fb400d813901b6008c0f78073020200d2014cb5911de12045ab4025801e288c53740218006138c0ad800505ba021415d401d801e29c42408a72802f01dc05c841b06620e1403686e50e021294006c0a91f75002e002815b05ba0b2a001c031000a002c83c8003004e009407586110ade1854170800d19262ac464a883f00510036012800d003a00c400180050c22002c2b79079004e005c01f802100722bf45688aff06b2028a010c61b001a17fc00e80eb065e01941408d8c802f009400685ff003a00c4002800b20f2000c01380eb002e447c308856f1da618541708037039600f401089931b1236142c68a530502081c18180bf1b56440a010c0050c221854170800b20f215bc00b8003004a009c075800d006e00f4018802100821b443928045132a36340598a550606225a022c0050c221854170800b20f215bc00b8003004a009c075800d007a11dc018403d83962bf45688aff256a26fc1ac832b060636b438e80f6806f0a7c0128021000600140059079223e18540788037001e0114071403781e200940068031000a002c83c8003004e03ac01086110ade00f40208725006e0a0423b8d8c8083003400e80270e32052c1ac8d211a3a040c6df8d1f03d2035201ec29f0062009401080050c22002c2b79079223e185401389931b12361408180451b0d00de002800b20f2000c013802501d61cec01b85cd1b1100de34c8031004a000c0028611001615bc0138037133234846c68d77040e140c2288227027a046201bc73b000a002c83c8003004e009407585cc8063001400590790006009c01280eb0c2215bc30a82e1223e2a2c5f18be517c22eac5e18281001a192c1954025800a447c0138025006e2f4c01b8025004e25dc01b8025000a1844005856f004e356c0138005004a00dc00590791aae009c0128039040e001430a82e1006e00f40188040807b06cc6424031804e00942fe80370006001488f8611001615bc769861505c200746428d0f0b4200f4619804700620f0c8f88fe707e23a9a023c193000a185417081c8808300dc0138025002e001488f8611001615bc769861505c232140d9818f1fc100de0138025000a185417080370926250a01bc0250006009c01c8017000a447c308800b0ade3b4c83c8037036619f44d38915040e13cc2239050806f00940138005223e00dc2498914806f009400180270c6217fc01c8017000a447c308800b0ade3b4c83c861505c2124c317867d134e00f410380b51fc2064c0e44025804a003c2498025000a1854170911f008200dc5424041801e06cc5564037804a0104002861505c200dc5564041800a002c83c8ae0806f00dc21780030042009400e8027000a002c83c816d001e18442b78615223e17f45718503007a2a6c14f80410e220c0c4de80f115ba079457280459df2035428e82b523de02040ba809e808345b414f87d5000a0b8401386190c2e2b7457280d50a3a07ec033815902c100f630d82ff0d0900de0018025159a0094249800e804b008400180050c22002c2b79079223e009401b803d036625842fe801d008100f601b80250042000c002911f0c22002c2b79079007a17fc262849300830a04013862f12c6241c4b08103065e259405a80d503d206a201ec0250006256c0128003000a447c5e0802500060014308800b0ade00f41038d0a807b005c002911f0c22002c2b78ed30c2a0b8402083c323e20eec0c78fe71d4e3f8c01e8fe08083001488f8611001615bc769861505c2063c018c0311c2248b409e8efe806f001430a82e1004a000c499849318e100960128493004a001401b8041223e002c83c861505c22ea419a8c8080830014308800b0ade18541708493190500de21784c704fe06cc0524025898e167c01080050c22002c2b790790c2a0b8488f802503d200dc4ce893f122217f4140827f065e1cec05a871901aa00cc40b4037800a1854170911f09461cf435a8037121e24f4081927f133e035405a4037800a447c30a82e109461cec38c859f0bfa0cac49a8281006e02d430d82ff00d100de06a897502062422012c0050c2215bc83c861505c20094217859f133a24fc140901900670d644b94025800a41e430a82e1223e00946df87190e76128a012c90f127a0a040194021800a18440128311004100ce85186c70d3e1d12010c005223e002c83c802103d2000c013889b0c2215bc01c8b911646)) (q (ReplayFast.packedGroup 5 0x1e002815b0006184400c90790022003c0068001055e07a400582e105ba13840138017000e18bc009801d0036007c281868b0e2e1c0c0108903126e24cc1038609037a24d42a6835908e63daa010c68b0e2a17f418182810d91007e49e8281134100760138011000e000c002815b003241e43178017001e00040f482e105ba138400d801d0d1624f44c5890f0d560c0c30c90a30d32277c376401d801e00040f4800502b60b7401387210d3e088c103864b1229006e317899d127e263407e89630606186401990ee8033001407780028023056c002800305ba44942718010802f003c0ad800103d2001400182e105ba13840138007116e22c445688c511761dec45a8281002e167c45f887b02ee230c2e088c0802f056c00082af000a184416e90790a5e05bc008400f800e003a006c15b000a000c16e84e324c9001e0ad8001055e0ad400280030c220b74270800d0c4e1364009815f24ca02ec83c856f000e45748f7809f078a0684434401389c6000a006c00309c60004002800302b618443148537055e0ad416e84e102be499405d856f000e002496084fb013d00268f789d0800f015414281ed2166080a000c15b000a000c308802105620a7c16e812905461a542fb84e302be00041e191f1002e0b84015802320f217d427090e50032002427f862707ba31f4018815b000a000c308800123e20084158829f05461a5400482dd244e138c170802b0046057c1dd80b10786009c04b8006801300140ad82e1000606840e184f90315001e002815b05ba000c30880210546489c271815f00020eec170802b23e2008c013813900c20a7c05a90e5005e006400982b102521a541e180170162138401684e507ba1fd4061802504be053c7768e9f001210641318e8b202e3d1a000c00502b6000c308802105ba0a8c91384e302be41e414f82b100160b84013800109f610ec1db8043001e02d431789df007600a405c898512d624dc485846b204d0006002815b05c2009c911815b000a000c308802105ba0a8c91384e302be0e6c14f8695056204a4150800b05c213c4013860d0002001c00690b309ae42c4212840b0b8e228412f816500360072006c00502b6000c308802105ba0a8c91384e302be41e41588129053e002c1708027006a0d241d98037017200a400680b5130a26044b5893712fe11ac051400d805202a40068131003d00de002815b0006184401084e302be41e401a8001009e0a7c17084e1001e02b403c8264806b056c00280030c22008415082a305ba0ac4094922709c6057c0008007011a41e41cd829f0d2a002c17084e109e218341e283990032029c0b284d9018a) (q (ReplayFast.packedGroup 1 0xabc008801920f2001c8598425002a14f427180f8800f00140ad8003003241e40088001055e0ad417084e1000e138c26c81bd01760024026830b0301) (ReplayFast.packedGroup 0 0xa000c270815b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31531 : (runProg 6 (evenMask 217) (s31531,get4 s31531 0) p31531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h22 h28 h44 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s31531 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4330 u106 106),Z7461,(R u1 Z5 1)⟩,⟨(R u90 Z910 90),Z4982,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R u57 Z3020 57),Z6764,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4658,(R Z7748 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1200,(R Z5088 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2246 44),(R Z5611 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R Z464 u26 26),(R Z4799 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1510 62),(R Z5174 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,Z5705,Z2507,Z2507⟩,⟨Z3729,Z7070,Z3729,Z3729⟩⟩,⟨⟨Z693,(R Z4871 u76 76),Z693,Z693⟩,⟨Z1777,(R Z5290 u22 22),Z1777,Z1777⟩,⟨(R Z2718 u84 84),Z5833,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7251 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4426,Z7515,(R u65 Z28 65)⟩,⟨Z982,Z5000,Z982,Z982⟩,⟨Z2032,Z5534,Z2032,Z2032⟩,⟨(R u62 Z3192 62),Z6793,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z292,Z4712,(R Z7825 u52 52),Z292⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5108 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2262 44),Z5644,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩,⟨⟨Z535,(R Z4817 u76 76),Z535,Z535⟩,⟨Z1649,(R Z5218 u22 22),Z1649,Z1649⟩,⟨Z2560,Z5735,Z2560,Z2560⟩,⟨Z3783,Z7112,Z3783,Z3783⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4891 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1822,Z5424,Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z5866,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4026 u76 76),(R Z7297 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4484,Z7581,(R u1 Z45 1)⟩,⟨Z1072,(R Z5019 u106 106),Z1072,Z1072⟩,⟨Z2073,Z5562,Z2073,Z2073⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),(R Z4746 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5130 u84 84),Z1358,Z1358⟩,⟨(R u62 Z2356 62),(R Z5666 u106 106),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3595,Z6986,Z3595,Z3595⟩⟩,⟨⟨Z599,(R Z4834 u76 76),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5242 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),(R Z5758 u106 106),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3830,Z7173,Z3830,Z3830⟩⟩,⟨⟨Z800,(R Z4915 u84 84),Z800,Z800⟩,⟨Z1860,(R Z5454 u106 106),Z1860,Z1860⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6713,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,⟨Z4116,(R Z7364 u95 95),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4578 u106 106),(R Z7646 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5049,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5588 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z6864,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4764 u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1433 90),(R (R Z5151 u84 84) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5684,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3644,Z7042,Z3644,Z3644⟩⟩,⟨⟨Z650,(R Z4853 u76 76),Z650,Z650⟩,⟨Z1741,(R Z5266 u22 22),Z1741,Z1741⟩,⟨(R u119 Z2658 119),(R Z5784 u106 106),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3868,(R Z7200 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z853 65),(R Z4956 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u103 103),Z5488,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2923,Z6740,Z2923,Z2923⟩,⟨(R Z4182 u84 84),Z7415,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4348,(R Z7472 u52 52),(R u1 Z14 1)⟩,⟨Z938,Z4986,Z938,Z938⟩,⟨Z1968,Z5519,Z1968,Z1968⟩,⟨(R u57 Z3033 57),(R Z6770 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R Z7769 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z5094 u84 84),Z1210,Z1210⟩,⟨(R u44 Z2250 44),Z5617,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4803 u76 76) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1559,(R Z5180 u84 84),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z5711 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z7074,Z3737,Z3737⟩⟩,⟨⟨(R Z702 u94 94),(R Z4876 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1789,(R Z5296 u22 22),Z1789,Z1789⟩,⟨Z2744,Z5840,Z2744,Z2744⟩,⟨(R Z3994 u76 76),Z7266,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R Z7525 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5005,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2038,Z5540,Z2038,Z2038⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6799,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4733 u76 76) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1277 121),(R Z5113 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z5653 u106 106),Z2295,Z2295⟩,⟨Z3524,Z6934,Z3524,Z3524⟩⟩,⟨⟨(R Z544 u76 76),(R Z4821 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,(R Z5223 u22 22),Z1659,Z1659⟩,⟨(R Z2586 u52 52),Z5740,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3789,(R Z7126 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z758,(R Z4896 u76 76),Z758,Z758⟩,⟨(R u44 Z1829 44),(R Z5433 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 Z2807 126),Z6209,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4042 u76 76),Z7301,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4500,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨Z1105,Z5026,Z1105,Z1105⟩,⟨(R (R Z2081 u72 72) u103 103),Z5567,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5134 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R Z5670 u106 106),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3610,Z7009,Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R Z4839 u76 76) u106 106),Z620,Z620⟩,⟨Z1712,(R (R Z5248 u22 22) u106 106),Z1712,Z1712⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z5765 u106 106),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3835,(R Z7179 u95 95),Z3835,Z3835⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4923 u22 22),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R Z1868 u108 108),Z5462,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2878,Z6720,Z2878,Z2878⟩,⟨(R Z4134 u84 84),Z7378,(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4594,Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5059 u22 22) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2147 44),Z5592,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3424,(R Z6876 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4770 u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,(R (R Z5155 u84 84) u106 106),Z1455,Z1455⟩,⟨(R u111 Z2440 111),Z5689,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3651,(R Z7051 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z654,(R Z4857 u76 76),Z654,Z654⟩,⟨(R Z1760 u106 106),(R (R Z5271 u22 22) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,Z5799,Z2695,Z2695⟩,⟨Z3876,Z7216,Z3876,Z3876⟩⟩,⟨⟨Z864,Z4967,Z864,Z864⟩,⟨Z1925,Z5494,Z1925,Z1925⟩,⟨(R u57 Z2942 57),(R Z6746 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4204 u22 22),(R Z7421 u52 52),(R Z4204 u22 22),(R Z4204 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,Z7493,(R u65 Z19 65)⟩,⟨Z961,(R Z4992 u106 106),Z961,Z961⟩,⟨Z1974,Z5524,Z1974,Z1974⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6780,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4684,(R Z7777 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5099 u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u44 Z2254 44),Z5630,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨Z503,(R Z4808 u76 76),Z503,Z503⟩,⟨(R Z1578 u63 63),(R Z5190 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),(R Z5715 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,(R Z7080 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z707 7),(R Z4881 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5304 u22 22),Z1805,Z1805⟩,⟨(R u119 Z2761 119),Z5848,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z4002 u76 76),(R Z7276 u52 52),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,Z7540,(R u1 Z36 1)⟩,⟨(R Z1047 u22 22),Z5009,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2047,(R Z5545 u106 106),Z2047,Z2047⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),(R Z4738 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1317 90),(R Z5120 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2320,Z5657,Z2320,Z2320⟩,⟨Z3572,Z6939,Z3572,Z3572⟩⟩,⟨⟨(R u44 Z550 44),(R Z4826 u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1672 1),(R Z5230 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2593,Z5747,Z2593,Z2593⟩,⟨Z3805,Z7146,Z3805,Z3805⟩⟩,⟨⟨Z775,(R (R Z4904 u22 22) u84 84),Z775,Z775⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨(R u126 Z2815 126),Z6427,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4068,Z7314,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4532,Z7607,(R u65 Z69 65)⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z5574,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R Z6841 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4756 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5141 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u126 Z2377 126),Z5675,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,(R Z7020 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z628,(R Z4843 u76 76),Z628,Z628⟩,⟨Z1720,(R Z5254 u22 22),Z1720,Z1720⟩,⟨(R u119 Z2640 119),(R Z5770 u106 106),(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3854,Z7188,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R Z4932 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5469 u106 106),Z1879,Z1879⟩,⟨(R (R Z2904 u52 52) u64 64),Z6731,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨(R Z4146 u84 84),Z7398,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨Z162,Z4612,(R (R Z7695 u28 28) u52 52),Z162⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R Z5063 u22 22) u84 84) u106 106),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2189,(R Z5598 u106 106),Z2189,Z2189⟩,⟨Z3430,Z6887,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,(R Z5161 u84 84),Z1470,Z1470⟩,⟨Z2454,Z5694,Z2454,Z2454⟩,⟨Z3689,Z7056,Z3689,Z3689⟩⟩,⟨⟨Z678,(R (R Z4862 u76 76) u106 106),Z678,Z678⟩,⟨(R Z1764 u106 106),(R (R Z5275 u22 22) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2703,Z5809,Z2703,Z2703⟩,⟨Z3881,Z7222,Z3881,Z3881⟩⟩,⟨⟨(R Z887 u22 22),Z4971,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨(R u57 Z2948 57),Z6751,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4226 u22 22),Z7437,(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4408,(R Z7499 u52 52),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z4996,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z5528,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6786,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z269,Z4700,(R (R Z7789 u52 52) u95 95),Z269⟩,⟨(R u57 Z1253 57),(R Z5104 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2258 44),Z5636,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3509,Z6920,Z3509,Z3509⟩⟩,⟨⟨Z518,(R Z4813 u76 76),Z518,Z518⟩,⟨Z1614,(R (R Z5212 u22 22) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z5730,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7096,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z719 7),(R Z4886 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u103 103),(R Z5310 u22 22),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2777 62),Z5857,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4014 u76 76),Z7293,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,(R Z7555 u52 52),(R u1 Z40 1)⟩,⟨Z1056,(R Z5014 u106 106),Z1056,Z1056⟩,⟨Z2056,Z5557,Z2056,Z2056⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4742 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5124 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),Z5661,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3589,Z6964,Z3589,Z3589⟩⟩,⟨⟨Z557,(R Z4830 u76 76),Z557,Z557⟩,⟨(R u65 Z1694 65),(R Z5235 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z5754 u106 106),Z2602,Z2602⟩,⟨Z3826,(R Z7156 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z782,(R Z4909 u84 84),Z782,Z782⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨(R u119 Z2852 119),(R Z6527 u52 52),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨(R Z4082 u106 106),(R Z7330 u52 52),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z4554 u106 106),Z7618,Z88⟩,⟨(R Z1126 u94 94),Z5040,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z5581,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3386,Z6856,Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R Z4760 u76 76) u84 84),Z387,Z387⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5146 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u126 Z2390 126),Z5680,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩,⟨⟨Z644,(R Z4847 u76 76),Z644,Z644⟩,⟨Z1729,(R Z5259 u22 22),Z1729,Z1729⟩,⟨(R u119 Z2646 119),(R Z5777 u106 106),(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3861,Z7194,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),Z4952,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5476,Z1905,Z1905⟩,⟨(R u119 Z2914 119),Z6735,(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨(R Z4162 u84 84),Z7405,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z166,Z4642,Z7712,Z166⟩,⟨Z1182,(R (R Z5067 u22 22) u84 84),Z1182,Z1182⟩,⟨(R (R Z2239 u108 108) u123 123),Z5606,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3446,(R Z6891 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z441,(R (R Z4779 u22 22) u76 76),Z441,Z441⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5169 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2484 111),Z5699,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3707,Z7062,Z3707,Z3707⟩⟩,⟨⟨Z685,(R (R Z4866 u76 76) u106 106),Z685,Z685⟩,⟨Z1770,(R Z5282 u22 22),Z1770,Z1770⟩,⟨Z2713,Z5821,Z2713,Z2713⟩,⟨(R Z3974 u76 76),Z7241,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u90 Z899 90),Z4977,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1953,Z5510,Z1953,Z1953⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6757,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨(R Z4248 u22 22),(R Z7447 u28 28),(R Z4248 u22 22),(R Z4248 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4332 u106 106),Z7463,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z4983,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨(R u57 Z3021 57),Z6765,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4660,(R Z7749 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,(R Z5091 u84 84),Z1201,Z1201⟩,⟨(R u44 Z2247 44),(R Z5612 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨(R Z466 u26 26),(R Z4800 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u62 Z1516 62),(R Z5175 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2509 57),(R Z5708 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,Z7071,Z3732,Z3732⟩⟩,⟨⟨Z696,(R Z4872 u76 76),Z696,Z696⟩,⟨Z1782,(R Z5293 u22 22),Z1782,Z1782⟩,⟨Z2719,Z5835,Z2719,Z2719⟩,⟨(R (R Z3984 u22 22) u76 76),(R (R Z7255 u28 28) u52 52),(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4430 u106 106),Z7516,(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5002 u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2033,Z5535,Z2033,Z2033⟩,⟨(R u62 Z3193 62),Z6795,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z293,Z4716,Z293,Z293⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5110 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2264 44),Z5645,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3519,Z6927,Z3519,Z3519⟩⟩,⟨⟨(R Z540 u76 76),(R Z4818 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5219 u22 22),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2581 u52 52),Z5736,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3784,Z7121,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z742 71),(R Z4892 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1823 44),Z5428,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 Z2800 126),Z5869,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4030 u76 76),(R Z7298 u95 95),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4486,Z7582,(R u65 Z62 65)⟩,⟨Z1073,Z5021,Z1073,Z1073⟩,⟨(R (R Z2078 u72 72) u103 103),Z5563,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3353,(R Z6829 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4747 u76 76),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1362 u28 28),(R Z5131 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2358 62),(R Z5667 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3596,Z6987,Z3596,Z3596⟩⟩,⟨⟨Z602,(R Z4835 u76 76),Z602,Z602⟩,⟨(R u65 Z1703 65),(R Z5244 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),(R Z5759 u106 106),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3831,Z7174,Z3831,Z3831⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4918 u84 84),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6715,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,⟨(R (R Z4122 u22 22) u84 84),(R Z7365 u95 95),(R (R Z4122 u22 22) u84 84),(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4580 u106 106),(R Z7654 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u106 106),Z5589,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3415,(R Z6867 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4765 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5152 u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5685,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z651,(R Z4854 u76 76),Z651,Z651⟩,⟨Z1750,(R (R Z5268 u22 22) u106 106),Z1750,Z1750⟩,⟨(R Z2663 u123 123),(R Z5786 u106 106),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3873,Z7202,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,Z5489,Z1922,Z1922⟩,⟨(R Z2930 u128 128),Z6741,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4184 u84 84),Z7416,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4352,Z7474,(R u1 Z15 1)⟩,⟨Z940,Z4988,Z940,Z940⟩,⟨Z1969,Z5521,Z1969,Z1969⟩,⟨(R u57 Z3034 57),Z6772,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R Z7770 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,(R Z5095 u84 84),Z1212,Z1212⟩,⟨(R u44 Z2251 44),Z5623,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨Z493,(R Z4804 u76 76),Z493,Z493⟩,⟨Z1565,(R Z5181 u84 84),Z1565,Z1565⟩,⟨(R u57 Z2521 57),(R Z5712 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3738,Z7075,Z3738,Z3738⟩⟩,⟨⟨(R Z703 u94 94),(R Z4877 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1793,(R Z5299 u22 22),Z1793,Z1793⟩,⟨(R u119 Z2749 119),Z5841,(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨(R Z3996 u76 76),Z7267,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R (R Z7529 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨Z2041,(R Z5542 u106 106),Z2041,Z2041⟩,⟨Z3317,Z6800,Z3317,Z3317⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4734 u22 22) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 Z1279 121),(R Z5116 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u47 47),Z5654,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3545,Z6935,Z3545,Z3545⟩⟩,⟨⟨Z545,(R Z4822 u76 76),Z545,Z545⟩,⟨(R u1 Z1663 1),(R (R Z5225 u22 22) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2587,Z5741,Z2587,Z2587⟩,⟨Z3792,(R Z7131 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z770,(R Z4898 u76 76),Z770,Z770⟩,⟨Z1831,Z5436,Z1831,Z1831⟩,⟨(R u126 Z2809 126),Z6299,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4044 u76 76),Z7302,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4502,(R (R Z7595 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z1109,Z5027,Z1109,Z1109⟩,⟨(R Z2082 u72 72),Z5568,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4753 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),(R Z5136 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2365 62),Z5672,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,Z7010,Z3611,Z3611⟩⟩,⟨⟨Z621,(R Z4840 u76 76),Z621,Z621⟩,⟨Z1713,(R Z5249 u22 22),Z1713,Z1713⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z5766 u106 106),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3837,Z7181,Z3837,Z3837⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4924 u22 22),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1869 u108 108),(R Z5464 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z6723,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩,⟨(R Z4136 u84 84),Z7383,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4598,Z7673,Z141⟩,⟨(R u7 Z1146 7),(R (R Z5060 u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2149 44),Z5593,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3425,Z6884,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4771 u22 22) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5157 u84 84),Z1461,Z1461⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5690,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3663,Z7053,Z3663,Z3663⟩⟩,⟨⟨Z657,(R (R Z4859 u76 76) u106 106),Z657,Z657⟩,⟨Z1761,(R (R Z5272 u22 22) u106 106),Z1761,Z1761⟩,⟨Z2697,Z5800,Z2697,Z2697⟩,⟨Z3877,Z7219,Z3877,Z3877⟩⟩,⟨⟨Z868,Z4968,Z868,Z868⟩,⟨Z1928,Z5496,Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z6748,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4206 u22 22),Z7427,(R Z4206 u22 22),(R Z4206 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,Z7494,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z4993,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6782,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4686,(R (R Z7780 u52 52) u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5100 u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u44 Z2255 44),Z5632,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩,⟨⟨Z514,(R Z4809 u76 76),Z514,Z514⟩,⟨(R Z1579 u63 63),(R Z5208 u22 22),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z5723,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z7082,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),(R Z4883 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u103 103),(R Z5305 u22 22),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2770 u125 125),Z5850,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z4006 u76 76),Z7278,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,Z7546,(R u1 Z37 1)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨Z2050,(R Z5548 u106 106),Z2050,Z2050⟩,⟨Z3326,(R Z6808 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R Z4739 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 Z1322 90),(R Z5121 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u111 Z2325 111),Z5658,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3574,Z6940,Z3574,Z3574⟩⟩,⟨⟨Z551,(R Z4827 u76 76),Z551,Z551⟩,⟨Z1680,(R Z5231 u22 22),Z1680,Z1680⟩,⟨Z2596,Z5748,Z2596,Z2596⟩,⟨Z3806,Z7147,Z3806,Z3806⟩⟩,⟨⟨Z777,(R Z4906 u84 84),Z777,Z777⟩,⟨Z1847,Z5443,Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R Z6443 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4074,Z7325,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4540,Z7612,(R u65 Z70 65)⟩,⟨Z1121,Z5036,Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z5575,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,(R Z6842 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4757 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5142 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u126 Z2382 126),Z5676,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3616,Z7022,Z3616,Z3616⟩⟩,⟨⟨Z631,(R Z4844 u76 76),Z631,Z631⟩,⟨Z1723,(R Z5255 u22 22),Z1723,Z1723⟩,⟨Z2642,(R Z5771 u106 106),Z2642,Z2642⟩,⟨Z3858,Z7189,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R Z4933 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5470 u106 106),Z1894,Z1894⟩,⟨(R u119 Z2905 119),Z6732,(R u119 Z2905 119),(R u119 Z2905 119)⟩,⟨(R (R Z4150 u84 84) u106 106),Z7400,(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨Z163,Z4614,(R Z7698 u95 95),Z163⟩,⟨(R u71 Z1167 71),(R (R Z5064 u22 22) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2198 44),Z5601,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3441,Z6888,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4775 u22 22) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R Z5162 u84 84),Z1490,Z1490⟩,⟨(R u44 Z2472 44),Z5695,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3690,(R Z7059 u95 95),Z3690,Z3690⟩⟩,⟨⟨Z679,(R (R Z4863 u76 76) u106 106),Z679,Z679⟩,⟨Z1765,(R Z5278 u22 22),Z1765,Z1765⟩,⟨Z2704,Z5812,Z2704,Z2704⟩,⟨Z3899,Z7232,Z3899,Z3899⟩⟩,⟨⟨(R Z888 u26 26),Z4972,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1948,Z5504,Z1948,Z1948⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4240 u22 22),Z7438,(R Z4240 u22 22),(R Z4240 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4412,Z7506,(R u65 Z25 65)⟩,⟨Z971,Z4997,Z971,Z971⟩,⟨(R u7 Z1990 7),Z5529,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6787,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z270 u22 22),Z4702,Z7798,(R Z270 u22 22)⟩,⟨(R u57 Z1254 57),(R (R Z5105 u84 84) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2259 44),Z5638,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3510,(R Z6923 u95 95),Z3510,Z3510⟩⟩,⟨⟨Z519,(R Z4814 u76 76),Z519,Z519⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5213 u22 22),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2550 121),Z5732,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3778,Z7100,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z5858,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4018 u76 76),Z7294,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4474 u106 106),Z7572,(R u1 Z41 1)⟩,⟨Z1058,(R Z5016 u106 106),Z1058,Z1058⟩,⟨Z2067,Z5559,Z2067,Z2067⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),(R Z4743 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5125 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2348,(R Z5663 u106 106),Z2348,Z2348⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩,⟨⟨(R u44 Z559 44),(R Z4831 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1695 65),(R (R Z5237 u22 22) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z5755 u106 106),Z2605,Z2605⟩,⟨Z3827,Z7158,Z3827,Z3827⟩⟩,⟨⟨Z783,(R Z4910 u84 84),Z783,Z783⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R u127 (R u119 Z2853 119) 127),(R (R Z6561 u28 28) u52 52),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,⟨Z4100,Z7337,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4562 u106 106),(R Z7621 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),Z5042,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z5582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4761 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R (R Z5148 u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2394 126),Z5681,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3627,Z7038,Z3627,Z3627⟩⟩,⟨⟨Z646,(R (R Z4849 u76 76) u106 106),Z646,Z646⟩,⟨Z1731,(R Z5261 u22 22),Z1731,Z1731⟩,⟨Z2649,(R Z5780 u106 106),Z2649,Z2649⟩,⟨Z3862,Z7195,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),Z4953,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z5477,Z1914,Z1914⟩,⟨Z2916,Z6737,Z2916,Z2916⟩,⟨(R Z4168 u84 84),(R Z7409 u52 52),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4644,Z7713,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1187,(R (R Z5068 u22 22) u84 84),Z1187,Z1187⟩,⟨(R u44 Z2243 44),(R Z5608 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3447,(R Z6892 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z453,(R (R Z4780 u22 22) u76 76),Z453,Z453⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5170 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u111 Z2489 111),Z5700,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3708,Z7063,Z3708,Z3708⟩⟩,⟨⟨Z687,(R Z4868 u76 76),Z687,Z687⟩,⟨Z1771,(R Z5283 u22 22),Z1771,Z1771⟩,⟨(R Z2714 u84 84),Z5826,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨(R Z3976 u76 76),Z7242,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u90 Z907 90),Z4979,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1955,(R Z5511 u106 106),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6758,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4316,(R (R Z7451 u28 28) u52 52),Z4316,Z4316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,Z7468,(R u1 Z7 1)⟩,⟨Z919,Z4984,Z919,Z919⟩,⟨Z1965,Z5516,Z1965,Z1965⟩,⟨(R u57 Z3022 57),Z6766,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4662,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u22 22),(R (R Z5092 u84 84) u106 106),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2248 44),(R Z5614 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3472,(R Z6899 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u90 Z472 90),(R Z4801 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1554,(R Z5176 u84 84),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z5709 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R Z7072 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z699 u94 94),(R Z4873 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,(R Z5294 u22 22),Z1787,Z1787⟩,⟨(R Z2740 u55 55),Z5838,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨(R Z3990 u76 76),(R Z7259 u95 95),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4434,Z7517,(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5003,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2035,Z5536,Z2035,Z2035⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6796 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4722,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1274 121),(R Z5111 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2267 44),Z5648,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3521,Z6932,Z3521,Z3521⟩⟩,⟨⟨(R Z541 u76 76),(R Z4819 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5220 u22 22),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2582 u52 52),Z5738,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3786,Z7122,Z3786,Z3786⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4894 u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1825,Z5429,Z1825,Z1825⟩,⟨(R u126 Z2803 126),Z5985,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4034 u76 76),Z7299,(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,Z7583,(R u65 Z63 65)⟩,⟨Z1075,Z5022,Z1075,Z1075⟩,⟨(R (R Z2079 u72 72) u103 103),Z5564,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3355,(R Z6830 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),(R Z4748 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z5132 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),(R Z5668 u106 106),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3608,(R Z6995 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z609,(R Z4836 u76 76),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5245 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u122 122),(R Z5761 u106 106),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3832,Z7175,Z3832,Z3832⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4919 u84 84),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R Z1866 u108 108),Z5458,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6716,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7375 u52 52),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4582 u106 106),(R Z7665 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5054,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2138 44),Z5590,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3420,Z6869,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4766 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5153 u84 84) u106 106),Z1447,Z1447⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5687,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3647,Z7046,Z3647,Z3647⟩⟩,⟨⟨Z652,(R Z4855 u76 76),Z652,Z652⟩,⟨Z1754,(R (R Z5269 u22 22) u106 106),Z1754,Z1754⟩,⟨Z2693,Z5794,Z2693,Z2693⟩,⟨Z3874,Z7204,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z856 65),Z4963,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u103 103),Z5491,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2939 57),Z6742,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4200 u22 22),Z7417,(R Z4200 u22 22),(R Z4200 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4358,(R Z7481 u52 52),(R u1 Z16 1)⟩,⟨Z943,Z4989,Z943,Z943⟩,⟨Z1972,(R Z5522 u106 106),Z1972,Z1972⟩,⟨Z3071,Z6773,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4678,(R (R Z7774 u52 52) u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z5096 u84 84),Z1223,Z1223⟩,⟨(R u44 Z2252 44),Z5625,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨Z496,(R Z4806 u76 76),Z496,Z496⟩,⟨Z1574,(R Z5185 u84 84),Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z5713 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,Z7076,Z3739,Z3739⟩⟩,⟨⟨(R Z704 u94 94),(R Z4878 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1794,(R Z5300 u22 22),Z1794,Z1794⟩,⟨(R u119 Z2757 119),Z5844,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨(R Z3998 u76 76),Z7272,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R Z7533 u95 95),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z5007,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2042,(R Z5543 u106 106),Z2042,Z2042⟩,⟨Z3319,Z6801,Z3319,Z3319⟩⟩,⟨⟨Z298,(R Z4736 u76 76),Z298,Z298⟩,⟨(R u121 Z1280 121),(R (R Z5117 u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u47 47),Z5655,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3546,(R Z6937 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z547,(R Z4823 u76 76),Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5226 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z5744,Z2589,Z2589⟩,⟨Z3801,(R Z7139 u95 95),Z3801,Z3801⟩⟩,⟨⟨Z771,(R Z4899 u76 76),Z771,Z771⟩,⟨(R u44 Z1833 44),Z5438,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2812 126),Z6319,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4050 u84 84),Z7307,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R Z7599 u95 95),(R u65 Z67 65)⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4754 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R (R Z5138 u84 84) u106 106),Z1370,Z1370⟩,⟨(R u62 Z2367 62),Z5673,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,Z7016,Z3613,Z3613⟩⟩,⟨⟨Z625,(R Z4841 u76 76),Z625,Z625⟩,⟨Z1714,(R Z5250 u22 22),Z1714,Z1714⟩,⟨(R Z2637 u52 52),(R Z5768 u106 106),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3839,Z7182,Z3839,Z3839⟩⟩,⟨⟨Z811,(R (R Z4927 u22 22) u106 106),Z811,Z811⟩,⟨(R Z1870 u108 108),(R Z5466 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z6725,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩,⟨(R Z4138 u84 84),(R Z7386 u52 52),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨Z158,Z4606,(R Z7676 u52 52),Z158⟩,⟨(R u71 Z1158 71),(R (R Z5061 u22 22) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2151 44),Z5594,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3427,Z6885,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4772 u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5158 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5691,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3672,Z7054,Z3672,Z3672⟩⟩,⟨⟨Z663,(R (R Z4860 u76 76) u106 106),Z663,Z663⟩,⟨(R Z1762 u106 106),(R (R Z5273 u22 22) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2698,Z5805,Z2698,Z2698⟩,⟨Z3878,Z7220,Z3878,Z3878⟩⟩,⟨⟨Z880,(R Z4969 u106 106),Z880,Z880⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6749,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4208 u22 22),Z7428,(R Z4208 u22 22),(R Z4208 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4394,Z7495,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4994,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,Z5526,Z1976,Z1976⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z6783 u28 28),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z247,Z4688,(R Z7782 u95 95),Z247⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5102 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u44 Z2256 44),Z5633,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩,⟨⟨Z515,(R Z4810 u76 76),Z515,Z515⟩,⟨Z1606,(R Z5210 u22 22),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z5725,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3763,Z7084,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R Z4884 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u103 103),(R Z5307 u22 22),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2772,Z5854,Z2772,Z2772⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z7281 u52 52),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4469,Z7547,(R u1 Z38 1)⟩,⟨Z1051,(R Z5012 u106 106),Z1051,Z1051⟩,⟨Z2052,(R Z5549 u106 106),Z2052,Z2052⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z306 7),(R Z4740 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1328 90),(R Z5122 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2334 111),Z5659,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3575,Z6941,Z3575,Z3575⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4828 u76 76) u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1689 65),(R Z5232 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5750,Z2598,Z2598⟩,⟨Z3808,Z7152,Z3808,Z3808⟩⟩,⟨⟨Z779,(R Z4907 u84 84),Z779,Z779⟩,⟨Z1848,(R Z5444 u106 106),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z6513,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4076,Z7326,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4544,Z7613,(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z5037,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R (R Z6846 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u123 123),(R Z5144 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2384 126),Z5677,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3617,(R Z7025 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z632,(R Z4845 u76 76),Z632,Z632⟩,⟨Z1724,(R Z5256 u22 22),Z1724,Z1724⟩,⟨Z2643,(R Z5772 u106 106),Z2643,Z2643⟩,⟨Z3859,Z7191,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),(R Z4934 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R Z5471 u106 106),Z1902,Z1902⟩,⟨(R u119 Z2910 119),Z6733,(R u119 Z2910 119),(R u119 Z2910 119)⟩,⟨(R (R Z4152 u84 84) u106 106),Z7403,(R (R Z4152 u84 84) u106 106),(R (R Z4152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨Z164,Z4616,(R Z7699 u95 95),Z164⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5065 u22 22) u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u111 Z2228 111),Z5602,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3443,Z6889,Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R Z4777 u22 22) u76 76),Z436,Z436⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5163 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5696,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3691,Z7060,Z3691,Z3691⟩⟩,⟨⟨Z682,(R (R Z4864 u76 76) u106 106),Z682,Z682⟩,⟨Z1766,(R Z5280 u22 22),Z1766,Z1766⟩,⟨Z2706,Z5814,Z2706,Z2706⟩,⟨(R Z3903 u84 84),(R Z7239 u95 95),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u90 Z895 90),Z4973,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1950,Z5506,Z1950,Z1950⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4242 u22 22),Z7439,(R Z4242 u22 22),(R Z4242 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4416,(R Z7512 u28 28),(R u65 Z26 65)⟩,⟨Z973,Z4998,Z973,Z973⟩,⟨Z2030,Z5530,Z2030,Z2030⟩,⟨(R u62 Z3181 62),Z6788,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z290,Z4704,(R Z7801 u52 52),Z290⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5106 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2260 44),Z5640,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3512,Z6924,Z3512,Z3512⟩⟩,⟨⟨Z531,(R Z4815 u76 76),Z531,Z531⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5214 u22 22),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2551 121),Z5733,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3780,Z7101,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z733 71),(R Z4889 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z5421 u106 106),Z1819,Z1819⟩,⟨(R u62 Z2783 62),Z5860,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4022 u76 76),Z7295,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4476 u106 106),(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z1067,(R Z5017 u106 106),Z1067,Z1067⟩,⟨Z2068,Z5560,Z2068,Z2068⟩,⟨Z3341,(R Z6816 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R Z4744 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5127 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R Z5664 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨(R u44 Z561 44),(R Z4832 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1698 65),(R Z5238 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z5756 u106 106),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3828,(R Z7161 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z787,(R (R Z4911 u84 84) u106 106),Z787,Z787⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6577 u95 95),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,⟨Z4108,Z7347,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4564 u106 106),(R Z7625 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5045,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z5584,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z6858,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4762 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R (R Z5149 u84 84) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u106 106),Z5682,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3633,Z7039,Z3633,Z3633⟩⟩,⟨⟨Z647,(R Z4850 u76 76),Z647,Z647⟩,⟨Z1732,(R Z5262 u22 22),Z1732,Z1732⟩,⟨(R u119 Z2652 119),(R Z5781 u106 106),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3864,Z7196,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z849 65),Z4954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u103 103),Z5479,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2917,(R Z6738 u28 28),Z2917,Z2917⟩,⟨(R Z4170 u84 84),Z7412,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4650,(R Z7716 u52 52),(R (R Z189 u72 72) u76 76)⟩,⟨Z1189,(R (R Z5070 u22 22) u84 84),Z1189,Z1189⟩,⟨(R u44 Z2244 44),(R Z5609 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4781 u22 22) u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5172 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2495,Z5702,Z2495,Z2495⟩,⟨Z3712,Z7068,Z3712,Z3712⟩⟩,⟨⟨Z689,(R Z4869 u76 76),Z689,Z689⟩,⟨Z1773,(R Z5285 u22 22),Z1773,Z1773⟩,⟨(R Z2715 u84 84),Z5829,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨(R (R Z3977 u76 76) u84 84),Z7243,(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨(R u90 Z908 90),Z4980,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1957,Z5512,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6759,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4318,(R Z7454 u95 95),Z4318,Z4318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4342,Z7469,(R u1 Z12 1)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨Z1966,Z5518,Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z6768,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R Z7754 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u22 22),(R Z5093 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2249 44),(R Z5615 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩,⟨⟨(R u90 Z483 90),(R Z4802 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1558,(R Z5178 u84 84),Z1558,Z1558⟩,⟨(R u57 Z2515 57),(R Z5710 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3735,(R Z7073 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R Z701 u94 94),(R Z4874 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1788,(R Z5295 u22 22),Z1788,Z1788⟩,⟨(R Z2741 u55 55),Z5839,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨(R Z3992 u76 76),Z7265,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R Z7520 u52 52),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5004,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2036,Z5539,Z2036,Z2036⟩,⟨(R u126 Z3207 126),Z6798,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z295 u72 72),Z4724,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1276 121),(R Z5112 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2268 44),Z5650,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3522,Z6933,Z3522,Z3522⟩⟩,⟨⟨(R Z543 u76 76),(R Z4820 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5222 u22 22),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2584 u52 52),Z5739,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3787,Z7123,Z3787,Z3787⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4895 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u44 Z1827 44),Z5431,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z2806 126),Z6031,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4038 u76 76),Z7300,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4494,(R Z7586 u52 52),(R u65 Z64 65)⟩,⟨Z1103,Z5024,Z1103,Z1103⟩,⟨(R (R Z2080 u72 72) u103 103),Z5566,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3357,Z6831,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),(R Z4749 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5133 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),(R Z5669 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3609,(R Z7003 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z615,(R Z4838 u76 76),Z615,Z615⟩,⟨Z1706,(R Z5247 u22 22),Z1706,Z1706⟩,⟨Z2613,(R Z5762 u106 106),Z2613,Z2613⟩,⟨Z3833,Z7177,Z3833,Z3833⟩⟩,⟨⟨(R Z808 u72 72),(R Z4922 u22 22),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1867,Z5461,Z1867,Z1867⟩,⟨(R u119 (R Z2874 u103 103) 119),Z6718,(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩,⟨(R Z4130 u84 84),Z7377,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4584 u106 106),Z7667,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5058 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2140 44),Z5591,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3422,(R Z6872 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4769 u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,(R (R Z5154 u84 84) u106 106),Z1450,Z1450⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5688,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3649,Z7047,Z3649,Z3649⟩⟩,⟨⟨Z653,(R Z4856 u76 76),Z653,Z653⟩,⟨(R Z1759 u106 106),(R (R Z5270 u22 22) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2694,Z5796,Z2694,Z2694⟩,⟨Z3875,Z7209,Z3875,Z3875⟩⟩,⟨⟨Z859,Z4964,Z859,Z859⟩,⟨Z1924,Z5492,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6743,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4202 u22 22),Z7418,(R Z4202 u22 22),(R Z4202 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨Z958,Z4991,Z958,Z958⟩,⟨Z1973,Z5523,Z1973,Z1973⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6779,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4682,(R Z7776 u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5097 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u44 Z2253 44),Z5629,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3501,Z6910,Z3501,Z3501⟩⟩,⟨⟨Z499,(R Z4807 u76 76),Z499,Z499⟩,⟨(R Z1577 u63 63),(R Z5188 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2538 121),(R Z5714 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3756,Z7077,Z3756,Z3756⟩⟩,⟨⟨Z705,(R Z4880 u76 76),Z705,Z705⟩,⟨Z1799,(R Z5301 u22 22),Z1799,Z1799⟩,⟨(R u119 Z2758 119),Z5845,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z4000 u76 76),Z7273,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4458,Z7539,Z35⟩,⟨(R Z1046 u22 22),Z5008,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨Z3321,(R Z6804 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z302 7),(R Z4737 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u90 Z1316 90),(R Z5119 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2319 u47 47),Z5656,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3550,Z6938,Z3550,Z3550⟩⟩,⟨⟨Z548,(R Z4824 u76 76),Z548,Z548⟩,⟨(R u1 Z1668 1),(R Z5228 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,Z5745,Z2590,Z2590⟩,⟨Z3803,Z7145,Z3803,Z3803⟩⟩,⟨⟨Z774,(R Z4901 u76 76),Z774,Z774⟩,⟨(R u44 Z1836 44),Z5440,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z2813 126),Z6407,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4064,Z7309,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4526,Z7605,(R u65 Z68 65)⟩,⟨Z1115,Z5030,Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z6837 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4755 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5139 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z5674,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3614,Z7017,Z3614,Z3614⟩⟩,⟨⟨Z626,(R Z4842 u76 76),Z626,Z626⟩,⟨Z1717,(R Z5251 u22 22),Z1717,Z1717⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z5769 u106 106),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3841,Z7183,Z3841,Z3841⟩⟩,⟨⟨(R u1 Z814 1),(R Z4930 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5468 u106 106),Z1871,Z1871⟩,⟨(R (R Z2902 u55 55) u64 64),Z6726,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,⟨(R Z4142 u84 84),(R Z7390 u52 52),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨Z161,Z4610,(R Z7691 u28 28),Z161⟩,⟨(R u71 Z1161 71),(R (R Z5062 u22 22) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z5596,Z2161,Z2161⟩,⟨Z3428,Z6886,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4773 u22 22) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z5159 u84 84),Z1469,Z1469⟩,⟨(R u111 (R Z2449 u103 103) 111),Z5693,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩,⟨⟨Z675,(R (R Z4861 u76 76) u106 106),Z675,Z675⟩,⟨(R Z1763 u106 106),(R (R Z5274 u22 22) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,Z5808,Z2700,Z2700⟩,⟨Z3879,Z7221,Z3879,Z3879⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4970,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1935,Z5500,Z1935,Z1935⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4216 u22 22) u106 106),Z7436,(R (R Z4216 u22 22) u106 106),(R (R Z4216 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4400,Z7496,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4995,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z5527,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6785,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z268 u22 22),Z4698,(R (R Z7785 u52 52) u95 95),(R Z268 u22 22)⟩,⟨(R u57 Z1248 57),(R Z5103 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2257 44),Z5635,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3508,Z6919,Z3508,Z3508⟩⟩,⟨⟨Z517,(R Z4811 u76 76),Z517,Z517⟩,⟨Z1608,(R Z5211 u22 22),Z1608,Z1608⟩,⟨(R u121 Z2547 121),Z5726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,Z7089,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u103 103),(R Z5308 u22 22),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u62 Z2774 62),Z5855,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R (R Z4012 u76 76) u106 106),(R Z7285 u52 52),(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4471,Z7552,(R u1 Z39 1)⟩,⟨Z1053,(R Z5013 u106 106),Z1053,Z1053⟩,⟨Z2055,Z5552,Z2055,Z2055⟩,⟨Z3328,Z6811,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4741 u76 76) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5123 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u111 Z2336 111),Z5660,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3579,Z6953,Z3579,Z3579⟩⟩,⟨⟨(R u44 Z555 44),(R Z4829 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1692 65),(R Z5233 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z5753 u106 106),Z2599,Z2599⟩,⟨Z3823,Z7153,Z3823,Z3823⟩⟩,⟨⟨Z780,(R Z4908 u84 84),Z780,Z780⟩,⟨Z1850,Z5446,Z1850,Z1850⟩,⟨Z2821,Z6515,Z2821,Z2821⟩,⟨Z4080,Z7327,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z87,Z4548,(R Z7616 u52 52),Z87⟩,⟨(R Z1124 u94 94),Z5039,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z5579,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3385,(R Z6850 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4759 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5145 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u126 Z2388 126),Z5678,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,(R Z7029 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z635,(R Z4846 u76 76),Z635,Z635⟩,⟨Z1726,(R (R Z5258 u22 22) u106 106),Z1726,Z1726⟩,⟨(R u119 Z2645 119),(R Z5776 u106 106),(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3860,(R Z7192 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),(R Z4935 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5474,Z1903,Z1903⟩,⟨(R u119 Z2911 119),Z6734,(R u119 Z2911 119),(R u119 Z2911 119)⟩,⟨(R Z4154 u84 84),Z7404,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨Z165,Z4622,Z7705,Z165⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5066 u22 22) u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u111 Z2233 111),Z5605,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩,⟨⟨Z440,(R (R Z4778 u22 22) u76 76),Z440,Z440⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5165 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2482 111),Z5698,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3696,Z7061,Z3696,Z3696⟩⟩,⟨⟨Z683,(R (R Z4865 u76 76) u106 106),Z683,Z683⟩,⟨Z1768,(R Z5281 u22 22),Z1768,Z1768⟩,⟨Z2709,Z5820,Z2709,Z2709⟩,⟨Z3947,Z7240,Z3947,Z3947⟩⟩,⟨⟨Z897,Z4976,Z897,Z897⟩,⟨Z1951,Z5509,Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z6756,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4244 u22 22),(R Z7442 u52 52),(R Z4244 u22 22),(R Z4244 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,Z7514,(R u65 Z27 65)⟩,⟨Z976,Z4999,Z976,Z976⟩,⟨Z2031,(R Z5532 u106 106),Z2031,Z2031⟩,⟨(R u62 Z3191 62),(R Z6791 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z291,Z4710,(R Z7810 u52 52),Z291⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5107 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u44 Z2261 44),Z5641,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3515,Z6925,Z3515,Z3515⟩⟩,⟨⟨Z532,(R (R Z4816 u76 76) u106 106),Z532,Z532⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5215 u22 22),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2556,Z5734,Z2556,Z2556⟩,⟨Z3782,(R Z7105 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z736 71),(R Z4890 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1820 44),Z5423,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2786 62),Z5864,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4024 u76 76),Z7296,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4478,Z7580,(R u1 Z44 1)⟩,⟨Z1070,(R Z5018 u106 106),Z1070,Z1070⟩,⟨Z2070,Z5561,Z2070,Z2070⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z4745 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5128 u84 84) u106 106),Z1341,Z1341⟩,⟨(R u62 Z2354 62),(R Z5665 u106 106),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3594,Z6985,Z3594,Z3594⟩⟩,⟨⟨(R u44 Z564 44),(R Z4833 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1700 65),(R Z5240 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),(R Z5757 u106 106),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3829,(R Z7165 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z788,(R Z4914 u84 84),Z788,Z788⟩,⟨Z1857,Z5450,Z1857,Z1857⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6579 u95 95),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,⟨Z4112,(R Z7356 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4570 u106 106),Z7637,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5048,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5587,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z6861 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4763 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R (R Z5150 u84 84) u106 106),Z1427,Z1427⟩,⟨(R u111 Z2428 111),Z5683,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3642,Z7040,Z3642,Z3642⟩⟩,⟨⟨Z649,(R Z4852 u76 76),Z649,Z649⟩,⟨Z1734,(R Z5265 u22 22),Z1734,Z1734⟩,⟨Z2655,(R Z5783 u106 106),Z2655,Z2655⟩,⟨Z3866,Z7197,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z851 65),Z4955,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u103 103),Z5486,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2920,(R Z6739 u95 95),Z2920,Z2920⟩,⟨(R Z4180 u84 84),(R Z7413 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4654,(R (R Z7735 u28 28) u95 95),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,(R (R Z5071 u22 22) u84 84),Z1199,Z1199⟩,⟨(R u44 Z2245 44),(R Z5610 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩,⟨⟨Z462,(R (R Z4782 u22 22) u76 76),Z462,Z462⟩,⟨(R u62 Z1504 62),(R Z5173 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5703,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3713,Z7069,Z3713,Z3713⟩⟩,⟨⟨Z691,(R Z4870 u76 76),Z691,Z691⟩,⟨Z1776,(R Z5289 u22 22),Z1776,Z1776⟩,⟨(R Z2717 u84 84),Z5830,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7246 u52 52),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨Z909,(R Z4981 u106 106),Z909,Z909⟩,⟨Z1961,Z5513,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6762 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4328,(R Z7455 u95 95),Z4328,Z4328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31531 ok31531)
