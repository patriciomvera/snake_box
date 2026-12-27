import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618266635) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 8412616116499787612212) (lf 10805813393) (lf 10805813393)) (node (lf 12819292335) (lf 1103492969447112726) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 7674638250666331865110) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1188989885118226438) (lf 1026922976333217803) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1515685) (lf 1116992771199811638) (lf 1515685) (lf 1515685)) (node (lf 8412634141899923931268) (lf 1103490773108179006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 7453277329477995986980) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 131950455947350) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8486421118188385828936) (lf 16040452267) (lf 16040452267)) (node (lf 129206375243971) (lf 7674593206973476683784) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147479) (lf 8781560002974881234992) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 9150666010240467468316) (lf 12416458901) (lf 12416458901)) (node (lf 105015777091735) (lf 1053968763756265558) (lf 105015777091735) (lf 105015777091735)) (node (lf 116562394103954) (lf 828753600296828940) (lf 116562394103954) (lf 116562394103954)) (lf 3293467))) (node (node (node (lf 1335429) (lf 900814492534374444) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1053941275965440052) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 1103486373048336416) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 7305649328194964455450) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 1116998269764829248) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 8855337977568157040698) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217821735768226848774) (lf 1103512764549021776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192090855) (lf 828759099599880230) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1117002666804428872) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082829) (lf 936849886690279432) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711884985) (lf 1071971072872398928) (lf 16711884985) (lf 16711884985))) (node (node (lf 32437673631771) (lf 9150449846254446313516) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 9150666049822886068324) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 7969876222341210996748) (lf 48934106488855) (lf 48934106488855)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 1053936880133685292) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 7379562420672666271798) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1103512761596231716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081637) (lf 7674737332057157451802) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046286980775231620) (lf 1053952271081603083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309580) (lf 900825484630753344) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192107217) (lf 7969876236634862157862) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626131) (lf 7822230220953321111580) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 954875276960628812) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 7969903241739952013320) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7969930297422576746566) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 8855392013067104190508) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 1103490769484300296) (lf 2039993) (lf 2039993)) (node (lf 16711885013) (lf 7453232284685629177876) (lf 16711885013) (lf 16711885013)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 918834388870463542) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 8633995060882726027318) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 134702523875376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407546245323) (lf 909828290536620064) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1026926274868330560) (lf 3288719403) (lf 3288719403)) (node (lf 14564270277) (lf 7969687068957837836296) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 7674737340853250474026) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856606773254) (lf 7822338307344378200092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973625493) (lf 1117009263874195540) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 7453151215494289850380) (lf 16174948557) (lf 16174948557)) (lf 3293455)) (node (node (lf 2214846487) (lf 819754093999734836) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1103469879568367636) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8781559987581718446100) (lf 6913040483) (lf 6913040483)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 9328836615) (lf 548869) (lf 548869)) (node (lf 1581217) (lf 9150485879449511854132) (lf 1581217) (lf 1581217)) (node (lf 4362584112) (lf 1103472078994309146) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 7305793441184017317910) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1187977) (lf 1116994971498381370) (lf 1187977) (lf 1187977)) (node (lf 1450121) (lf 8855491097756464660534) (lf 1450121) (lf 1450121)) (node (lf 43435608825923) (lf 1103512763341062206) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906676909) (lf 7453340379872779288612) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 136348770959446) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 954873077937373256) (lf 1450033) (lf 1450033)) (node (lf 128656485138570) (lf 7231889363602151653384) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986667575) (lf 891820490707484740) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 8633886968994110799916) (lf 14564139157) (lf 14564139157)) (node (lf 105015642841255) (lf 1117021358502264918) (lf 105015642841255) (lf 105015642841255)) (node (lf 48384216547396) (lf 7305676342096147333132) (lf 48384216547396) (lf 48384216547396)) (lf 3277089))) (node (node (node (lf 1335431) (lf 954857688331354156) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1080962874132348980) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1103496268653133856) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 86321394720901) (lf 954873081225707592) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167022243) (lf 1026922976333447226) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035937878814244998) (lf 6051162634893771505672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194287) (lf 855785095410728998) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 1080992560946429963) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 1080973869248626760) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 7453340364479616499720) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023663) (lf 7674737351848366751806) (lf 2023663) (lf 2023663))) (node (node (lf 50031738740763) (lf 900814489514475564) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 1103458883646619656) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 7674755338759085572108) (lf 1777753) (lf 1777753)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 900818890580885556) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 9150449851752004452406) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715075) (lf 1103489671985922086) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876169) (lf 7305649331493499338784) (lf 1876169) (lf 1876169))) (node (node (lf 647185) (lf 1117002666804314123) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 8855337980866691924032) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125765) (lf 8781316786604770230280) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177937) (lf 7674755353052736733222) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147990677) (lf 7822239228152575868956) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 1080976068271849548) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 8781623031379431981064) (lf 62127843434573) (lf 62127843434573)) (lf 3293449)) (node (node (lf 15944663597068) (lf 1080958476085805100) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293674) (lf 1103512759717183496) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711885001) (lf 936849887495585812) (lf 16711885001) (lf 16711885001)) (lf 3342661))) (node (node (node (lf 188423) (lf 100064886964278) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 8412670160794827784246) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289283) (lf 1103492971191943216) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962027) (lf 7674728328156437577760) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 1035944471856726100) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 1026926274868363328) (lf 3154468903) (lf 3154468903)) (node (lf 14027399305) (lf 7674566185375712411656) (lf 14027399305) (lf 14027399305)) (node (lf 2023635) (lf 909828291610361904) (lf 2023635) (lf 2023635))) (node (node (lf 100065692762246) (lf 9150539909450900865052) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098977826827436180) (lf 9150611997831264501844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027399313) (lf 7305586270103599759372) (lf 14027399313) (lf 14027399313)) (lf 3227925)) (node (node (lf 4228112407) (lf 7379562419573154644020) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 134702523645972) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913024067) (lf 7305631311597431685142) (lf 6913024067) (lf 6913024067)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 1053928081825431563) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 954862082821095476) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 1103489671180615706) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 7453376400973216923670) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 918839882200645643) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 7822284280641524072506) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687899719) (lf 1103500669115629636) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 7674737337554715590692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 131950455947354) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 8634031099575349706824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 7231916385199915925512) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 909835988728627270) (lf 2023655) (lf 2023655))) (node (node (lf 14564139145) (lf 819749695953223724) (lf 14564139145) (lf 14564139145)) (node (lf 7010591510958326464662) (lf 1080989262411497562) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 7674638245168773726220) (lf 119311307530437) (lf 119311307530437)) (lf 3227941))) (node (node (node (lf 1597579) (lf 94567060422700) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 8855473082258443518004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 1103478676735262756) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 7305703371390492999706) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 109956934729739) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1116994970223067194) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453701) (lf 7305541231908302716936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796782) (lf 936849888703545382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 1117024658312331376) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 8855464086054305038408) (lf 16174686353) (lf 16174686353)) (node (lf 1062963875027697860) (lf 7453367386077380771848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3162371) (lf 7453376426261984362564) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 8855337969871575646252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 1103469878763061256) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 828747003763834900) (lf 66526426865737) (lf 66526426865737)) (lf 3260721))) (node (node (node (lf 9463472261) (lf 98962086723595) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 900819987072614454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1103500667102363686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664420122824) (lf 7453232291282698944544) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 647215) (lf 1026932874287022156) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 9150503900445091135552) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 7305586267904576503816) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 7453277332776530870314) (lf 974947) (lf 974947))) (node (node (lf 14295670933) (lf 9150404801462079504412) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 9150621000632472748108) (lf 12550824099) (lf 12550824099)) (node (lf 62127843385361) (lf 6051198665889813790732) (lf 62127843385361) (lf 62127843385361)) (lf 3244301)) (node (node (lf 86322065875085) (lf 1116987273641672748) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 1103473177566429196) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107512858) (lf 7305793440084505690132) (lf 6107512858) (lf 6107512858)) (lf 3260743))) (node (node (node (lf 1237127) (lf 1053942375476805643) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 100061598629942) (lf 1450151) (lf 1450151)) (node (lf 125908377215173) (lf 134702926594110) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071986469458690218) (lf 7969885240535582031904) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 9060434006) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9150611986836148224064) (lf 7449468967) (lf 7449468967)) (node (lf 50033081294923) (lf 7231862342004387381256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 7305793455477668479024) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 1080949679992782876) (lf 14563860629) (lf 14563860629)) (node (lf 30239992635415) (lf 125351037190230) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 828747003226963980) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 10625612834976808796176) (lf 864790090541957172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 1103492969312894996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772459235) (lf 7674584207470803320854) (lf 15772459235) (lf 15772459235)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742499986800684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9150539922645040398388) (lf 12013838499) (lf 12013838499)) (node (lf 106115624272048) (lf 1103472079396962336) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 7969930271034297679894) (lf 15504007367) (lf 15504007367))) (node (node (lf 1269899) (lf 105562176700480) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 900822185827434554) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687948871) (lf 1103500669249847366) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 8781559996377811468324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1026930672914841672) (lf 11879702701) (lf 11879702701)) (node (lf 42336164282380) (lf 7969786148149640167432) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 936859785516154954) (lf 8121139288) (lf 8121139288))) (node (node (lf 972878684649324680) (lf 7379535393577343860780) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651826838) (lf 1117024657037197402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109332) (lf 7305766414088694906892) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 1026915282369413164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 7822257256844736544822) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1103490771363348516) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 7453340374375221149722) (lf 1974503) (lf 1974503))) (node (node (lf 6346382602072256233604) (lf 1026930672914726923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 9150666026733141884986) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 8781280757807751200776) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584202800) (lf 7453340380972290916390) (lf 7584202800) (lf 7584202800))) (node (node (lf 10182981059645083369476) (lf 8486276978811053899804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 9150620998433449492552) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027648652) (lf 7674737322161552801800) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3260675) (lf 7969903274725300846660) (lf 3260675) (lf 3260675))) (node (node (lf 102265051635850) (lf 954857685043019820) (lf 102265051635850) (lf 102265051635850)) (node (lf 16711622837) (lf 1103478674856214536) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 7305631310497920057364) (lf 14564368585) (lf 14564368585)) (lf 3211583))) (node (node (node (lf 11074117765) (lf 1116991672963498036) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8855337975369133785142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 1103490771766001706) (lf 46734412128261) (lf 46734412128261)) (node (lf 60480320979018) (lf 7305703374689027883040) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433745) (lf 1117004865827602439) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 8486457142587358347328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13490512009) (lf 7231817306008113594376) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 7305793452179133595690) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 7822320292945868685340) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 1026937269984608340) (lf 3557179428) (lf 3557179428)) (node (lf 12396716465226540187664) (lf 828743704692031500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162383)) (node (node (lf 87971467575436) (lf 9150666019036560490540) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 1103492968776024076) (lf 104466155454618) (lf 104466155454618)) (node (lf 1712289) (lf 7674737328758622568468) (lf 1712289) (lf 1712289)) (lf 3195211))) (node (node (node (lf 1188959098322862084) (lf 1116992772475125814) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 1080963973643943990) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 134704134553680) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177963) (lf 7453232293481722200100) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 125353654517846) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 7822338331533634011208) (lf 12819243183) (lf 12819243183)) (node (lf 58829174300739) (lf 828753600028393480) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007253) (lf 7453376415266868084784) (lf 2007253) (lf 2007253))) (node (node (lf 12416376969) (lf 8486529180390187106332) (lf 12416376969) (lf 12416376969)) (node (lf 531458844581576742) (lf 1035953265466703958) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5839151123) (lf 828750301761896460) (lf 5839151123) (lf 5839151123)) (lf 3162395)) (node (node (lf 10805813393) (lf 7527172400960118521908) (lf 10805813393) (lf 10805813393)) (node (lf 12953575599) (lf 1103469879702585366) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 7674593214670058078230) (lf 15504007363) (lf 15504007363)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 105562176487435) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 8486403092794760036404) (lf 12953329821) (lf 12953329821)) (node (lf 864796144299327662) (lf 1103496267982045206) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876069) (lf 891813891356016662) (lf 1876069) (lf 1876069))) (node (node (lf 1122437) (lf 1053944576715079738) (lf 1122437) (lf 1122437)) (node (lf 1351817) (lf 9150611981338590085174) (lf 1351817) (lf 1351817)) (node (lf 8412670170696942895236) (lf 1103492972131467326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177933) (lf 7674638258362913259556) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 131950724382806) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8633995070778330677320) (lf 12819226791) (lf 12819226791)) (node (lf 112163810721930) (lf 7969741112153366380552) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147447) (lf 7969930285327948841008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 7379508371979579588652) (lf 14563942549) (lf 14563942549)) (node (lf 135802505339063) (lf 1080990361923141718) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (lf 3178785))) (node (node (node (lf 1597573) (lf 900814492802809900) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1080962874132316212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1103489671583268896) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 7453223280784909303834) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 1116998270033264704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 9150485882748046737466) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217821735768159698950) (lf 1103512765085892696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 7305703377987562766374) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 1117019159478976519) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1026930672914874440) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871749) (lf 972878683709308936) (lf 130305886871749) (lf 130305886871749)) (node (lf 1121531563521802424) (lf 7305793463174249873470) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50029859676187) (lf 7527172396562072010796) (lf 50029859676187) (lf 50029859676187)) (node (lf 136901614297269) (lf 9150639029324633423974) (lf 136901614297269) (lf 136901614297269)) (node (lf 47834326425623) (lf 7453376395475658784780) (lf 47834326425623) (lf 47834326425623)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 1080958476085461003) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 7822284278442500816950) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1103478676869480486) (lf 1613893) (lf 1613893)) (node (lf 16175112393) (lf 7969885237237047148570) (lf 16175112393) (lf 16175112393))) (node (node (lf 139275) (lf 1080973870792310856) (lf 139275) (lf 139275)) (node (lf 24741830492172) (lf 8412616123096857378880) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933703852041) (lf 7453151213295266594824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194321) (lf 7453376409769309945894) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670547) (lf 8486313007608072929308) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 9150539935839179931724) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 8781559980984648679432) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 8781623065464292442182) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 9150539918246993887276) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1103492968507588616) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 7453250299084138692628) (lf 16711885001) (lf 16711885001)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 954863185889493046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 9150503894947532996662) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 1103486374122078256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407546245291) (lf 7305766425083811184672) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 116557561380948) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1035933474257289280) (lf 3288719399) (lf 3288719399)) (node (lf 119310502109321) (lf 7231844327605877866504) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 7969885246033140170794) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 9150503880653881835548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296319140) (lf 1026937269984641108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027432081) (lf 7674512144379207122956) (lf 14027432081) (lf 14027432081)) (lf 3326223)) (node (node (lf 4228128799) (lf 9150404814656219037748) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1103472078591655956) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 7969930269934786052116) (lf 7181475939) (lf 7181475939)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 819740903416971292) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 7822338320538517733428) (lf 12953329809) (lf 12953329809)) (node (lf 4362584096) (lf 1103473178505953306) (lf 4362584096) (lf 4362584096)) (node (lf 6778552356) (lf 7453367393773962166294) (lf 6778552356) (lf 6778552356))) (node (node (lf 13490069641) (lf 900825487650652224) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 9150639002936354357302) (lf 1515657) (lf 1515657)) (node (lf 56629748359235) (lf 1103490773510832196) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906480301) (lf 7453367401470543560740) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252833928) (lf 125351037190155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446959) (lf 954873078205808712) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 7305676339897124077576) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 909834889216999492) (lf 2040055) (lf 2040055))) (node (node (lf 12416458889) (lf 9150395803058917769260) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841239) (lf 1117024657037197398) (lf 105015642841239) (lf 105015642841239)) (node (lf 48384216547348) (lf 7453250294686092181516) (lf 48384216547348) (lf 48384216547348)) (lf 3293473))) (node (node (node (lf 1597575) (lf 94567060389932) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 1116991671688183860) (lf 29140078338053) (lf 29140078338053)) (node (lf 6644392003) (lf 1103500666699710496) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 6494019610548032061466) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 954873077803057163) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1035930175722405946) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457260597382) (lf 6272523563778688778248) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943847) (lf 882806693175001126) (lf 16040943847) (lf 16040943847))) (node (node (lf 1220629) (lf 1117021358502264839) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1117002666804461640) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724033677) (lf 7674701293364533772296) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023615) (lf 7969885257028256448574) (lf 2023615) (lf 2023615))) (node (node (lf 50031738707987) (lf 8412616112101741101100) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515703) (lf 1103463281693196296) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 7969903243938975268876) (lf 48934106603593) (lf 48934106603593)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 954862086109429812) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 7527172402059630149686) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128323) (lf 1103490771497566246) (lf 46734412128323) (lf 46734412128323)) (node (lf 2040049) (lf 7453223284083444187168) (lf 2040049) (lf 2040049))) (node (node (lf 253963) (lf 1117002668079775816) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 9150485886046581620800) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 6051207670890045292552) (lf 13490512069) (lf 13490512069)) (node (lf 132507057660081) (lf 7969903258232626429990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295474325) (lf 819740899860201500) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 1117004865827684428) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 5534689831825006821388) (lf 62127843434569) (lf 62127843434569)) (lf 3326217)) (node (node (lf 17594132365324) (lf 1116987273641639980) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293658) (lf 1103463281961631756) (lf 34088820293658) (lf 34088820293658)) (node (lf 50033349713947) (lf 972878684514615316) (lf 50033349713947) (lf 50033349713947)) (lf 3162439))) (node (node (node (lf 319495) (lf 100064886997046) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 8486457137089800208438) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311491) (lf 1103496269726875696) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411765419) (lf 7969876233336327274528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 1080980467862077524) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1116998268757950528) (lf 4228243499) (lf 4228243499)) (node (lf 14564270217) (lf 7969714090555602108424) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 85767947468828) (lf 10805764245) (lf 10805764245)) (node (lf 1098979476296204436) (lf 9150621005030519259220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948497) (lf 7453160222693544607756) (lf 16174948497) (lf 16174948497)) (lf 3277077)) (node (node (lf 1318945) (lf 7527136372163099492404) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 1103486372243030036) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024035) (lf 7453205264187376533526) (lf 6913024035) (lf 6913024035)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 1116978477548142599) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 954862083089530932) (lf 6644080675) (lf 6644080675)) (node (lf 106115691389089) (lf 1103490770692259866) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 7674737329858134196246) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 954868683179196480) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 9150449853951027707962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834057990211) (lf 1103512763743715396) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856929871) (lf 7969885242734605287460) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422724115) (lf 136347495645195) (lf 3422724115) (lf 3422724115)) (node (lf 11216124826914795126800) (lf 8855392028460266979400) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388872717) (lf 7305703361494888349704) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023607) (lf 936857586492899398) (lf 2023607) (lf 2023607))) (node (node (lf 828750302433935496) (lf 819749696221659180) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 1117018059967332442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 891813890684928012) (lf 117112149942421) (lf 117112149942421)) (lf 3162407))) (node (node (node (lf 1335443) (lf 94564040146955) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 9150620987438333214772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 134702523777060) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 7453277323980437848090) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 109960491614280) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 9150611983537613340730) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964805) (lf 7453115184498247565320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122309) (lf 6715389547731715719196) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 9150611991234194735176) (lf 132504104607889) (lf 132504104607889)) (node (lf 936861435992506508) (lf 7674728314962298044424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 9150485875051465343020) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 1103472077786349576) (lf 12953526453) (lf 12953526453)) (node (lf 1549287205854937160) (lf 7305604288900155785236) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 1080962875944468532) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8412616117599299239990) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 1103512761730449446) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 7674593220167616217120) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 1026932871938015243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 954868679890862144) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 7453160220494521352200) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 909828291207708714) (lf 974931) (lf 974931))) (node (node (lf 99516339626117) (lf 7379535384781250838556) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 9150639015030982262860) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 6124985642184786214924) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260685)) (node (node (lf 88521223348365) (lf 9150611975841031946284) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 134702523580428) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033282596890) (lf 7453367392674450538516) (lf 50033282596890) (lf 50033282596890)) (lf 3293511))) (node (node (node (lf 1368199) (lf 1053942377691824182) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 1026920777310191670) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853765) (lf 134703329247300) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071986469458493610) (lf 8781559994178788212768) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 6040502283) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (node (lf 58829174317131) (lf 7305649318299359805448) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108019663920054450) (lf 7453367408067613327408) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805764233) (lf 1116978477548617756) (lf 10805764233) (lf 10805764233)) (node (lf 34638307581975) (lf 126450683035734) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 7231817308207136849932) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 1297054836638056464) (lf 8486367063997741006900) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11732412989545260630046) (lf 1103496267847827476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 828753600967917590) (lf 15369789635) (lf 15369789635)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 819749699241558060) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 98962087002164) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272032) (lf 1103473178908606496) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007335) (lf 828750302701420570) (lf 15504007335) (lf 15504007335))) (node (node (lf 1400971) (lf 1026926274868150283) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 900822186095870010) (lf 129204361732267) (lf 129204361732267)) (node (lf 98530627489893313900199942) (lf 1103496271471706186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 7969930278730879074340) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 1080989264223535204) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1035937872303800392) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633050636) (lf 882806691161735176) (lf 43985633050636) (lf 43985633050636)) (node (lf 991350) (lf 972888582535184458) (lf 991350) (lf 991350))) (node (node (lf 972878685320429704) (lf 9150422824656682041388) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653868811560468630) (lf 8855473108646722584676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 7453340366678639755276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 837769592020877366) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1103492970386636836) (lf 15235342531) (lf 15235342531)) (node (lf 16711999689) (lf 7305793443383040573466) (lf 16711999689) (lf 16711999689))) (node (node (lf 7526974222789667537028) (lf 1026930675532202056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 7527172407557188288576) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 5903624711100845686792) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789599792) (lf 7305793449980110340134) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 8855491107652069310536) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 7969885227341442498568) (lf 5436465227) (lf 5436465227)) (node (lf 3293443) (lf 7969930296323065118788) (lf 3293443) (lf 3293443))) (node (node (lf 102264984453258) (lf 8412670155297269645356) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622837) (lf 134702523547656) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 7453205263087864905748) (lf 16711885013) (lf 16711885013)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 837769595577647158) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 9150485880549023481910) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530505150469) (lf 1103496269324222506) (lf 55530505150469) (lf 55530505150469)) (node (lf 60480320978986) (lf 7453277327278972731424) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 8634031095177303195712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013061) (lf 7305604282303086018568) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 7453367404769078444074) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 900805693153017884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179412) (lf 1035944469373567060) (lf 3557179412) (lf 3557179412)) (node (lf 14027432137) (lf 7010429357724455305228) (lf 14027432137) (lf 14027432137)) (lf 3211535)) (node (node (lf 86321998758028) (lf 6863008549512073887796) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155389082) (lf 1103496267310956556) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564335777) (lf 7969885233938512265236) (lf 14564335777) (lf 14564335777)) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 918836583665713163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 1116992771199778870) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 134704671424600) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726117) (lf 7305676355290286866468) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 126450683002891) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 918844280918343752) (lf 16040468655) (lf 16040468655)) (node (lf 58829979639883) (lf 7231871349203642138632) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 7674737344151785357360) (lf 2007221) (lf 2007221))) (node (node (lf 14563860617) (lf 9150611967044938924060) (lf 14563860617) (lf 14563860617)) (node (lf 531458844581576726) (lf 1053967664244621398) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107586627) (lf 7305631306099873546252) (lf 6107586627) (lf 6107586627)) (lf 3195163)) (node (node (lf 12953329821) (lf 7822320306140008218676) (lf 12953329821) (lf 12953329821)) (node (lf 105015911309487) (lf 1103478675795738646) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 7453250300183650320406) (lf 15504007331) (lf 15504007331)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 109960223064075) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 8633977045384704884788) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 1103500666028621846) (lf 1581121) (lf 1581121)) (node (lf 6778798148) (lf 909828289865531414) (lf 6778798148) (lf 6778798148))) (node (node (lf 13490004101) (lf 1116994970222804999) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 8634112154473037873206) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 1103496270666399806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 909828290805055524) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 136348502523990) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8855355999663247949896) (lf 16040452263) (lf 16040452263)) (node (lf 128656552321162) (lf 8781397851398063046664) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986798679) (lf 8781623053369664536624) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416360585) (lf 7822230229749414133804) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 1117019159478976598) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 7453232280287582666764) (lf 46734814781461) (lf 46734814781461)) (lf 3211553))) (node (node (node (lf 1138823) (lf 918828887084204043) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 1116991671688151092) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 1103490771094913056) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 828753601236353050) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 918844284206678088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 9150503897146556252218) (lf 129204361715875) (lf 129204361715875)) (node (lf 109964519030918) (lf 5460866824533992112136) (lf 109964519030918) (lf 109964519030918)) (node (lf 132507192090799) (lf 7453277330577507614758) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1035937872303833160) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 7231979435594699227144) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 7453367415764194721854) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 7822320301741961707564) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 9150666050922397696102) (lf 12953526455) (lf 12953526455)) (node (lf 531473140380483654) (lf 7674737324360576057356) (lf 531473140380483654) (lf 531473140380483654)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 1116987274648551468) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 864791189785149494) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 134702523793446) (lf 42336097181763) (lf 42336097181763)) (node (lf 1974501) (lf 7674755346455666966554) (lf 1974501) (lf 1974501))) (node (node (lf 253969) (lf 1080973871060746312) (lf 253969) (lf 253969)) (node (lf 26391299260428) (lf 8486403099391829803072) (lf 26391299260428) (lf 26391299260428)) (node (lf 396360752573235268) (lf 7674512142180183867400) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16175194289) (lf 7674737338654227218470) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 1026932871938097228) (lf 12550840499) (lf 12550840499)) (node (lf 7449731143) (lf 7969930263337716285448) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 8781623070961850581072) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 94564040491052) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 1103496267042521096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777865) (lf 7453277320681902964756) (lf 1777865) (lf 1777865)) (lf 3227973))) (node (node (node (lf 1105927) (lf 100064618528822) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 954863182332723254) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 1103489672657010736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307900137643) (lf 7453340377673756033056) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 1026937272333533268) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1053947873035206720) (lf 4228259887) (lf 4228259887)) (node (lf 13490495625) (lf 7305631303900850290696) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 7674755355251759988778) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 954848888681562140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 1117009263874228308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132505178579089) (lf 7969660049559096819724) (lf 132505178579089) (lf 132505178579089)) (lf 3178773)) (node (node (lf 2080595991) (lf 7379535397975390371892) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 1103473178103300116) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 7305604289999667413014) (lf 6778806339) (lf 6778806339)) (lf 3293521)))) (node (node (node (node (lf 155659) (lf 900805696709787676) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 918833285802065972) (lf 1335331) (lf 1335331)) (node (lf 35738289045536) (lf 1103478676064174106) (lf 35738289045536) (lf 35738289045536)) (node (lf 15906676933) (lf 7674728322658879438870) (lf 15906676933) (lf 15906676933))) (node (node (lf 1646729) (lf 900825483422728203) (lf 1646729) (lf 1646729)) (node (lf 828759099600830600) (lf 9150666024534118629430) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834058006599) (lf 1103492972534120516) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855504637150434525356) (lf 7674728330355460833316) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 126450683035659) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8412670170690432434248) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 7453250292487068925960) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 936856486981271620) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942537) (lf 7379517379178834346028) (lf 14563942537) (lf 14563942537)) (node (lf 105015642742935) (lf 1035953265466703962) (lf 105015642742935) (lf 105015642742935)) (node (lf 396363501956268052) (lf 7305703363693911605260) (lf 396363501956268052) (lf 396363501956268052)) (lf 3326241))) (node (node (node (lf 1204363) (lf 94563771711499) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 3615931174303144902723) (lf 1103512761327796256) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 135805726941351) (lf 828755800259641370) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 954873081494143048) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1080966172667199546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457193447558) (lf 6493884492663606050824) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 891813892429758502) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 1117021359777448042) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 8486529204579442917448) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323533) (lf 7969849198544423469064) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958079) (lf 7674755366246876266558) (lf 1958079) (lf 1958079))) (node (node (lf 85231410240267290920763402) (lf 8486403088396713525292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 8781559983183671934988) (lf 66526426882133) (lf 66526426882133)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 98961818288139) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 7822320307239519846454) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150531) (lf 1103492970520854566) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974473) (lf 828753601639006240) (lf 1974473) (lf 1974473))) (node (node (lf 385055) (lf 954875280248963148) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 7822338327135587500096) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174948529) (lf 7969930279830390702118) (lf 16174948529) (lf 16174948529))) (node (node (lf 12147925125) (lf 8486322014807327686684) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 1117004865827717196) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 5682263784414951669772) (lf 62127843418185) (lf 62127843418185)) (lf 3178765)) (node (node (lf 88521223397525) (lf 1035922479141044268) (lf 88521223397525) (lf 88521223397525)) (node (lf 32438948806682) (lf 1103466580496564236) (lf 32438948806682) (lf 32438948806682)) (node (lf 6107578442) (lf 1071957876316946452) (lf 6107578442) (lf 6107578442)) (lf 3211591))) (node (node (node (lf 581639) (lf 1053942375476805639) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 8634031089679745056822) (lf 1368229) (lf 1368229)) (node (lf 125908377182403) (lf 1103500667773452336) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207851638955) (lf 7453376406470775062560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8486529200181396406336) (lf 7449468971) (lf 7449468971)) (node (lf 7969930299079227113608) (lf 6272631650169745866760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1859795) (lf 7305766433879904206896) (lf 1859795) (lf 1859795))) (node (node (lf 10134659209) (lf 1026906483659030556) (lf 10134659209) (lf 10134659209)) (node (lf 1499191) (lf 9150639019429028773972) (lf 1499191) (lf 1499191)) (node (lf 1080978823225868432) (lf 7674521151578461880332) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3326229)) (node (node (lf 35736342749213) (lf 7822284277342989189172) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576148527) (lf 1103489670777962516) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 7305649325995941199894) (lf 7181459523) (lf 7181459523)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8634031088580233429044) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1103492969715548186) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 7969885235038023893014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 105562176667712) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 7527172404258653405242) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151012419) (lf 1103492972668338246) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929839) (lf 7674755351953225105444) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570207763) (lf 136348770959450) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 9150539933640156676168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099844) (lf 7453277314084833198088) (lf 43985633099844) (lf 43985633099844)) (node (lf 16577781943) (lf 972886383511928902) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490509791368) (lf 8633895976193365557292) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925142) (lf 1117019159478976602) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 909828289194442764) (lf 119311307415701) (lf 119311307415701)) (lf 3211559))) (node (node (node (lf 1597587) (lf 1026915282100977708) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 9150639001836842729524) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 1103486373316771876) (lf 15235326147) (lf 15235326147)) (node (lf 15504023753) (lf 891813891624452122) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552835717) (lf 1026930672914726919) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 9150620990736868098106) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 7674476113383164837896) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1071957877524906022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931262867980292) (lf 7379472334386467536924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 8634112164368642523208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062963875027697804) (lf 7969876220142187741192) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3195139) (lf 7969885260326791331908) (lf 3195139) (lf 3195139))) (node (node (lf 837755303000948874) (lf 9150503889449974857772) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136902151184565) (lf 1103473177297993736) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900403601495457864) (lf 7453178241490100633620) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3326257))) (node (node (node (lf 13221568645) (lf 1116991671687872519) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 8486403093894271664182) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 134702523826218) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076801099) (lf 7305676353091263610912) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 1053954470104891403) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 954868680159297600) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270279) (lf 7674521149379438624776) (lf 14564270279) (lf 14564270279)) (node (lf 974899) (lf 972878685991010346) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 9150422815860589019164) (lf 117108525670533) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 9150666036628746534988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 6272559594774731063308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293453)) (node (node (lf 720662262378037388) (lf 9150620983040286703660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 1103489670241091596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777873) (lf 7674728321559367811092) (lf 1777873) (lf 1777873)) (lf 3342663))) (node (node (node (lf 1630343) (lf 1116992771199516679) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 1035927976699150390) (lf 1515687) (lf 1515687)) (node (lf 125908377247941) (lf 134703463465030) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062978719843958954) (lf 828753601907441700) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 9328869462) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 9150639008433912496192) (lf 11879702699) (lf 11879702699)) (node (lf 50032947060803) (lf 7453223270889304653832) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 7674728336952530599984) (lf 2040053) (lf 2040053))) (node (node (lf 12416458903) (lf 1026906483659063324) (lf 12416458903) (lf 12416458903)) (node (lf 65425170161703) (lf 131948912263254) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619411) (lf 7305604284502109274124) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 1297071879269629968) (lf 8633941016587685855284) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953575611) (lf 1103500665894404116) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 7305658333195195957270) (lf 15369789603) (lf 15369789603)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 819749699509993516) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1026919677798563892) (lf 11476983971) (lf 11476983971)) (node (lf 106115624206496) (lf 1103478676466827296) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911047) (lf 7305631313796454940698) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 8412616119798322495546) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217785703672605851654) (lf 1103500669518282826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143666798638) (lf 828755801064947750) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013707411) (lf 1117018059967332359) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 1053952271081717832) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 891813890416492552) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121139288) (lf 1071967774337515594) (lf 8121139288) (lf 8121139288))) (node (node (lf 972878685320413320) (lf 7379562415175108132908) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288719541) (lf 9150621013826612281444) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 7305793435686459179020) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326247))) (node (node (node (lf 872488965) (lf 1053936879865249836) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 8633913996089433210934) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1103496268921569316) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 7453367395972985421850) (lf 2040039) (lf 2040039))) (node (node (lf 7527046280383705464964) (lf 1035937874518523976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 7822320312737077985344) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 828743704423596040) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129789599792) (lf 7453367402570055188518) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12147925139) (lf 7379508363183486566428) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 9150639012831959007304) (lf 3557187619) (lf 3557187619)) (node (lf 5436465223) (lf 8781541966586139164680) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 7674755370644922777670) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 8486457131592242069548) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 1103486371437723656) (lf 1581241) (lf 1581241)) (node (lf 1777877) (lf 7453223277486374420500) (lf 1777877) (lf 1777877)) (lf 3277119))) (node (node (node (lf 11074183301) (lf 900819985864507399) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021381) (lf 1103500667370799146) (lf 55531042021381) (lf 55531042021381)) (node (lf 60480320782378) (lf 7674638256163890004000) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433735) (lf 116554004594695) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 9150539929242110165056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399365) (lf 7453178234893030866952) (lf 14027399365) (lf 14027399365)) (node (lf 64877763379250) (lf 7969876238833885413418) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1237015) (lf 8412616103305648078876) (lf 1237015) (lf 1237015)) (node (lf 29140413874196) (lf 1053958868151484500) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178579145) (lf 7231790286609372577804) (lf 132505178579145) (lf 132505178579145)) (lf 3244303)) (node (node (lf 87971467526284) (lf 7379517383576880857140) (lf 87971467526284) (lf 87971467526284)) (node (lf 102816283967642) (lf 1103500665357533196) (lf 102816283967642) (lf 102816283967642)) (node (lf 14497218720) (lf 7674755343157132083220) (lf 14497218720) (lf 14497218720)) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 102263641784378) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 1026920777310224438) (lf 1450149) (lf 1450149)) (node (lf 8412670172896167502018) (lf 134706147819630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726093) (lf 7453250307880231714852) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 126453166162006) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 918844281186779208) (lf 11745452199) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 7305658325498614562824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 7969885249331675054128) (lf 2023543) (lf 2023543))) (node (node (lf 14564139159) (lf 9150620974244193681436) (lf 14564139159) (lf 14564139159)) (node (lf 101717107957911) (lf 1080989262411497558) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 7453205258689818394636) (lf 14295916739) (lf 14295916739)) (lf 3244315)) (node (node (lf 1319069) (lf 900818887292551220) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 134702523662358) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 7305703369191469744150) (lf 15772442819) (lf 15772442819)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 286725) (lf 286725)) (node (lf 1319057) (lf 8855337974269622157364) (lf 1319057) (lf 1319057)) (node (lf 35738356162593) (lf 1103469879971020826) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778798116) (lf 7453340372176197894166) (lf 6778798116) (lf 6778798116))) (node (node (lf 13490004101) (lf 1116994971229945914) (lf 13490004101) (lf 13490004101)) (node (lf 1515697) (lf 9150620988537844842550) (lf 1515697) (lf 1515697)) (node (lf 8412670172896167501956) (lf 1103500668712976446) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676941) (lf 7305766427282834440228) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 136347495612427) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 9150503904843137646664) (lf 16040583343) (lf 16040583343)) (node (lf 1053954476615417994) (lf 6494019600652427411464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563844233) (lf 810742496966901804) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669463) (lf 1080992560946430038) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 828755799320117260) (lf 48933972254741) (lf 48933972254741)) (lf 3244321))) (node (node (node (lf 1204359) (lf 954857688062918700) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1026919677798596660) (lf 55528357404707) (lf 55528357404707)) (node (lf 6644342851) (lf 1103492970118201376) (lf 6644342851) (lf 6644342851)) (node (lf 131407143526567) (lf 7305658335394219212826) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 954873077803057159) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 9150539925943575281722) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035937878814244998) (lf 5534653800828964536328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194343) (lf 7674638259462424887334) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1053952271081750600) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871693) (lf 7305766411889671651336) (lf 130305886871693) (lf 130305886871693)) (node (lf 1999084) (lf 7453376422963449479230) (lf 1999084) (lf 1999084))) (node (node (lf 32437673615379) (lf 900814489246040108) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526455) (lf 9150666053121420951658) (lf 12953526455) (lf 12953526455)) (node (lf 531473140380483606) (lf 7969885229540465754124) (lf 531473140380483606) (lf 531473140380483606)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8633941017687197483062) (lf 15369412773) (lf 15369412773)) (node (lf 46734143692867) (lf 1103486373450989606) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040037) (lf 7969903251635556663322) (lf 2040037) (lf 2040037))) (node (node (lf 385041) (lf 1117002667811340360) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 8633977051981774651456) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 7969660047360073564168) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507191877809) (lf 7969885243834116915238) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 1035940071327055948) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 8781587002582412951560) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 17594132414476) (lf 1026915279752052780) (lf 17594132414476) (lf 17594132414476)) (node (lf 32439015923739) (lf 1103500665089097736) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040025) (lf 909828289731313684) (lf 2040025) (lf 2040025)) (lf 3260741))) (node (node (node (lf 73735) (lf 100061329932299) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 954863182601158710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853827) (lf 1103490772168654896) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962059) (lf 7305793446681575456800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 1026937272601968724) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1116998268757917760) (lf 7449485359) (lf 7449485359)) (node (lf 14564335817) (lf 7453205256490795139080) (lf 14564335817) (lf 14564335817)) (node (lf 2023651) (lf 8781559999676346351658) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 8412670146501176623132) (lf 12282159251) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 8855464092651374805076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948553) (lf 8781316788803793485836) (lf 16174948553) (lf 16174948553)) (lf 3195157)) (node (node (lf 4228112411) (lf 9150422829054728552500) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 1103478675661520916) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 7453178242589612261398) (lf 7181492323) (lf 7181492323)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 85770967367708) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 9150503893848021368884) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 1103486372645683226) (lf 4362469408) (lf 4362469408)) (node (lf 15369543845) (lf 7969876227838769135638) (lf 15369543845) (lf 15369543845))) (node (node (lf 106507) (lf 900825487919087680) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 7379562422871689527354) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 1103496271069052996) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 7453376408669798318116) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 128649974726667) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 8486457146985404858440) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921869) (lf 7674611221371986198536) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 972885284000301124) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139169) (lf 7822239236948668891180) (lf 14564139169) (lf 14564139169)) (node (lf 135802505322647) (lf 1053967664244621402) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734747664404) (lf 7453277316283856453644) (lf 46734747664404) (lf 46734747664404)) (lf 3195173))) (node (node (node (lf 1335435) (lf 94567328825388) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 9150611980239078457396) (lf 55528894275589) (lf 55528894275589)) (node (lf 13356277955) (lf 1103473179177041956) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 109960223178824) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1116994970223034426) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1646665) (lf 7231754255613330292744) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 909828290939273254) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 1117024658043895920) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 8634103157169387765832) (lf 16174817457) (lf 16174817457)) (node (lf 130305886822541) (lf 7305793433487435923464) (lf 130305886822541) (lf 130305886822541)) (node (lf 16510730430) (lf 7969930293024530235454) (lf 16510730430) (lf 16510730430))) (node (node (lf 85232590831888008332066826) (lf 8633977040986658373676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1103466580228128776) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 7453160227091591118868) (lf 66526426882121) (lf 66526426882121)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 98965375336500) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 900819986804178998) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021443) (lf 1103496269055787046) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040009) (lf 7305658338692754096160) (lf 2040009) (lf 2040009))) (node (node (lf 647199) (lf 112159514869836) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 918839882871832640) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 7231799291609604079624) (lf 119311039013063) (lf 119311039013063)) (node (lf 1085498367919390896) (lf 7305703380186586021930) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408773) (lf 8633895967397272535068) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 9150611993433217990732) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 5903624713299868942348) (lf 62127843418129) (lf 62127843418129)) (lf 3195149)) (node (node (lf 88521223397517) (lf 1053936877918961708) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 1103469879031496716) (lf 105015911276715) (lf 105015911276715)) (node (lf 6107578394) (lf 7453340371076686266388) (lf 6107578394) (lf 6107578394)) (lf 3227975))) (node (node (node (lf 1122439) (lf 1053942377423388726) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 9150539923744552026166) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 1103512762401538096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071986469458690250) (lf 7674737335355692335136) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 1117009265149542484) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8634103152771341254720) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7453340386469849055280) (lf 1859763) (lf 1859763))) (node (node (lf 12416376981) (lf 1035913683047989276) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680295) (lf 9150666041026793046100) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 6272586616372495335436) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 35736342732817) (lf 864790090273521716) (lf 35736342732817) (lf 35736342732817)) (node (lf 11732417495893935505438) (lf 1103490770289606676) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 7453223278585886048278) (lf 15504023779) (lf 15504023779)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 8855392017465150701620) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 1103512760925143066) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 531485236082262086) (lf 7969903249436533407766) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1155211) (lf 105562445103168) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 7822320309438543102010) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630687883331) (lf 1103496271203270726) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897103) (lf 7969903257133114802212) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 1053967664244621323) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 109957203279944) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 43985633099788) (lf 7674638242969750470664) (lf 43985633099788) (lf 43985633099788)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429716) (lf 9150404810258172526636) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076626847213796245654) (lf 1117021358502264922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098997070630109380) (lf 972878683977744396) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227943))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 9150666023434607001652) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 909828290133966874) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 1026930675263766600) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 9150639005135377612858) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852103) (lf 7969624018563054534664) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584202832) (lf 7305766428382346068006) (lf 7584202832) (lf 7584202832))) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 8855473093253559795784) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 7453376393276635529224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227907) (lf 8781541999571487998020) (lf 3227907) (lf 3227907))) (node (node (lf 85772310036618) (lf 954857684774584364) (lf 85772310036618) (lf 85772310036618)) (node (lf 1515701) (lf 1103475376321282056) (lf 1515701) (lf 1515701)) (node (lf 1549304248486494280) (lf 828750302298767380) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162431))) (node (node (node (lf 10000375941) (lf 1116991672695062580) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8633977046484216512566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 1103489672254357546) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7453250305681208459296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1080976068271767563) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 8412670166292385923136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119310502125705) (lf 7969669054559328321544) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 7453340383171314171946) (lf 811091) (lf 811091))) (node (node (lf 117110136348821) (lf 9150449837458353291292) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 116554273046612) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220432) (lf 6493920523659648335884) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326221)) (node (node (lf 87971467575444) (lf 9150638997438796218412) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454634) (lf 1103490769752735756) (lf 104466155454634) (lf 104466155454634)) (node (lf 1777825) (lf 7453376399873705295892) (lf 1777825) (lf 1777825)) (lf 3162443))) (node (node (node (lf 1122313) (lf 1116992772206690358) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 1053942375477067830) (lf 1368201) (lf 1368201)) (node (lf 117111747289221) (lf 134703731900490) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071985919098699946) (lf 7305658340891777351716) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 125351037157387) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 58829979623499) (lf 7969732104954111623176) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 7969876242132420296752) (lf 2007269) (lf 2007269))) (node (node (lf 14563942551) (lf 1116978477548650524) (lf 14563942551) (lf 14563942551)) (node (lf 65424633159703) (lf 136347495645270) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 7453178237092054122508) (lf 5839151171) (lf 5839151171)) (lf 3293463)) (node (node (lf 1297071879269613584) (lf 9150449850652492824628) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12953575607) (lf 1103512760522489876) (lf 12953575607) (lf 12953575607)) (node (lf 15772475619) (lf 7453232285785140805654) (lf 15772475619) (lf 15772475619)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1035926877187522612) (lf 12013887651) (lf 12013887651)) (node (lf 106115221553312) (lf 134702523744288) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911015) (lf 7453205266386399789082) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 1053947873035026443) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 8486403096093294919738) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821732469624815622) (lf 1103500669920936016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143398363182) (lf 7453250308979743342630) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1080973869248593992) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323595) (lf 909828288926007304) (lf 130306155323595) (lf 130306155323595)) (node (lf 991320) (lf 972891881070067792) (lf 991320) (lf 991320))) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 9150639028225121796196) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070629994644) (lf 7453367388276404027404) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 1053936877918584843) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 9150422830154240180278) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1103500666968145956) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 7453376403172240179226) (lf 1892553) (lf 1892553))) (node (node (lf 7527046286980976582794) (lf 1035937874786959432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26391299309604) (lf 900825484362317888) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535120437257) (lf 7231790284410349322248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7583957040) (lf 7674728331454972461094) (lf 7583957040) (lf 7583957040))) (node (node (lf 14295408787) (lf 7527082315773431414812) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 9150666034429723279432) (lf 3557187603) (lf 3557187603)) (node (lf 7449747535) (lf 7674755336560062316552) (lf 7449747535) (lf 7449747535)) (node (lf 3326211) (lf 7969903275824812474438) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 8634031084182186917932) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1103489669972656136) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 828753600833699860) (lf 14564368585) (lf 14564368585)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 900819990092513334) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 918834385313693750) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 1103512761998884906) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 58830449360938) (lf 891813892027105312) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 95667176423558) (lf 116557292945492) (lf 95667176423558) (lf 95667176423558)) (node (lf 1433647) (lf 105559156768832) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 7674539163777948139528) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 7453376411968333201450) (lf 2023669) (lf 2023669))) (node (node (lf 47832446984211) (lf 9150485866255372320796) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557064724) (lf 1080980466318360660) (lf 3557064724) (lf 3557064724)) (node (lf 114912724066449) (lf 7305577262904345001996) (lf 114912724066449) (lf 114912724066449)) (lf 3260687)) (node (node (lf 2214846491) (lf 7822239241346715402292) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1103464382010146836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 7969903248337021779988) (lf 1859683) (lf 1859683)) (lf 3211601))) (node (node (node (lf 1188989884648439812) (lf 102263910219834) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416491657) (lf 1053942375477100598) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 1103489673596534846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726061) (lf 7305703376888051138596) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 128652189450326) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8412634141893413404744) (lf 12819226795) (lf 12819226795)) (node (lf 99740291233317385855918090) (lf 7453232278088559411208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 7674755358550294872112) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 9150638988642703196188) (lf 10805747849) (lf 10805747849)) (node (lf 105015777091751) (lf 1117018059967332438) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 7453223273088327909388) (lf 14295916691) (lf 14295916691)) (lf 3277083)) (node (node (lf 106113677893777) (lf 900818887560986676) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 1103486372377247766) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 7453277321781414592534) (lf 15772442787) (lf 15772442787)) (lf 85771235328007))))))
set_option maxRecDepth 524288 in
private def p35638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b2868c2ef00d6024486890d9878a085414c87a30ff21e5c7e450d185de079c244d0d11bf5111675c8eef1c723b5c6948e071b3601ac1718091042a03b40f28117007a0ae414a90130f461e843d386130ff21ff43f787370e8a1d6c3d68755003201f40698313014e111424490d78a963c947938f651e5940467148e331aee38bc03582ef011e0ae480850d58362434e8278298a1a334340768fdaa19f19fc16c504fa09e1dfa866c09100d60bbc1b98dff19a637ec6b580ed078a085401e82990f461fe43a28078a1973abc1b98e048fb71efc3ed50c98ff61de2863c08f01ce0af402380a2a18b043c0b050c3806a1212860c099215d42fe19d86dca17b00dc242502da05a0a6285dc5cb0db942e680190b780d609623afc75f01a5417e035905ea16b17142ee5079803241e405150b38aea3d8a858c5710db942be08480dea0f341e43a8497992f2029a856c31f01bd42ae19080dea1530a1c20d476b8fe61daa853c6b50aa9429620381f0a14703f40ee50a18126408284fc7cb0e8142761d58392a0f701cc268907aa137179c32d5099800e01e27f8cff101a5425e1748fc88fb31ff43ec509581360bd406f4505813a14123acc06701a61d643fd874100fa001c7e6508d8656037a7f9c0d31fe6058a3e7c0d30eb21d743fd87f90e821f3c846849aa12701cc17b80dea12312fc2a9508f8102409681281f4a11b002403e508b86e63f6a844c299002606b2843c7090db9421601e80a6a107408c3d1508180ce12e424e507f8fba155283ec56501bd41ee31184aa8ec71d8c06950798ff21cda83bc0d30eb21fec3a0807ca0eb019c0b15073a0461f82830c75901a53f367e68258a0934184069479ba0921e6a835c06720d541c681187ae894b10bc252506f81d641b60338080a0d7010403c506981d60b8c7ed506780ce3f9a832c40706293f6e0338fff0fde1e6c12b8013000e3f6a7ffc0670e921ddc7ff4ff19fe2096a831c1bd03e541863af87bd8fe61ef282fc11703ca024c1e28373035a414482ecff50ef93f7e00c80d31fbe1cd282dc7ef0f4d1f163fc87c48fab1efc3ea497992f2034a82cc75b01a53da606985531ed21d6282bd02503e1415603380e3014601ec829d0230ea1414608b81608527024c149504f8fe61e92826c7e70f7e1d5a825c7a720931fbc3aa5047812e03ec1679014a08b08242ee50438832060420e504189a215b281fcff50f451d863b080d29efb0cec1ad479f8f3e3df4188503d86760f32808c21520223f2281dc3a5083140e6101841ca06f1584367503584fa10627e1c0f91f851d9e3b387fd0e8540ce19d83caa06303dc49c502f86760d62816c0d31fbe1e82815c7fb0f3d40a62028314a04f1fe43cb50258f0e408e3fc8744a03301ac80c502180d2034c7f98164a03f10c429c501d85020b5a80dc7a11ff20c4a80cc03f00f11d3e3fe874ea02f1d643cf80d303520a6280ac0590171404e049806b042a4004808c2950f2a403e3fe87a09fe33fc43cb500d8406107a805c06b20013fb60ef81c101a602944bcc7590ff61d324a1c0e7057a0c4a49cc09700a202e239ec939128608b44bc47338f261e6c399873d0e821f4c7f650098eba034a7f6cfed00f9401e3fc87cea00b1e4c80050038f361fbc3e95001842a09627ffc079000a05827fec0a306223fee3a78ff98ffa1eb27fbc09d01bd3fbe7f780d29feb1fe43b94ff38ee63fc63fc875c9fdf1d7c7bc81608f671cf43d94fed801212727e1c09703a63f0a7f5c7fb0edd3fa6034804101d63f9e03c8fc581a63f143a04fe58fe61dfa7ebcfd70f253f8e0f281609fc31fec3c947cb8ff61f2a7efc7fd0eb506e604c81b89fbb034c3ac87330f0607ca3bac7750fe61e627edc16100f23f663b78fd78ff61d027eac7851fa71ff43b34fcb81363f2a284c09d0a113f4639e879a9f9f178c32c4fcd8f36034c39e87609f970bfc15741bb813206ea7e4c21504ad06ee09081ba9f8f0c4406987ab1f8b1fec3ac4fc380ae02e27e0c09903753efe37f871a9f7b1a9c3974fbb8df211bc2cb4fb9840a0cb420f4fb7815a14e27dac0ad088614e27d9c6ff0e313eb637d8fac9f6315c42c54faf8e0a12442d24fad86860d921d4c70f0dea0ea43914fab843200e27d4c1f90296075a7d3c5750b9d3e961db86f9068a05441b24fa38dea0efc3914fa18aca1b3a7cfc70b0e5d3e7610185dc9f370f641ed835105593e66056820103b13e5e110830105593e560ff80ad03b13e4e17f82aa9f230bf41564f8f8d0e11d42984f8d88be00643e087fb0e613e2e2d58f898ae216227c3c3d907ba026c10b82ff05593e1621b85029f07027421b85089f031bec1d883629eff1e4c7bec7fb0f551ede3fd87b68003002400280010a7a12dc2d0849b02c63dee3e88f798fe61dd27bbc4a70c33186431086f29eeb0d141b142198432086c3794f7380ea12927b8c53b0aad3dbe37a870b0e453db62a98f6b8f963da63fd87dc9ecf1c2c38886508a070274281424f813a10c41274f6580ea131c21784a6849f1474281423d849e08f401c4f6389ee17327b0c21d05553d7e27b865c9ebb1b8c7adc68b0e4d3d6627b85d29eaf15a406f4f55825206da38ec7030e393d4e2be857f00713d4636a83589e9f0c3435f4f4d86820f8c1e44f4b843a0bf41334f498aea17327a3c30d057d) (ReplayFast.packedGroup 6 0x1ac84b4f61822e01a47f1448983be12227aac09b1f2d3d2e04d8f909ddf026c7c940c1812e030205ec09701790d9e37d836686d31bec1b44507813a141a133c07304cd0ace04d82b28557026c15542ad81360ab2157c09b055d3b5e04d8f608563026c15845998df216620b4c07102d102ee04b80ba8173025c05c40bf812e02fa308c6f70c21167e37c859e8b371be42cd45978df2165a2cec6f90b390d9637d836486d71bec1b543638df60d8a391c6f50e453ae604c8f54836f02640db41b5813206d2254c075095112ae03a84aa9b771bec7ba47a7886e3dca3cfc0731e95020618380de80fb020403e8eb91dde36ec7328e391dae3f2469487791b9e05bc78347938f3e0a523bcc0f103be085404882e300d604440df803f20321d043fd87310ef21e4c00c87a709113f260bc8f069b7705d478347a7835e40047e485e90af60f1c3c0c7070db91d16343872680f3415c03c44a78f461fe43a29088894b330c0e18cb280fb020403e8e331d4a3b4404881e7078a0bbc10a82990f4e1fbc3c08ee902ea396c244816f1b8912260488111037e06b203ec489010201f47178e9f1a1a079c2528e57080e129c6e1816f1da51ee6261908e8f4317f401c47978a5615b2253c0ed037e415c80c44a582ea3b4a03ec489010212943cb807d19ba387c2538db502de38da03ec21501260b9403881e7078a01f414c87a10ffa1ee46dd816f219a39826ddc3c503ce0b946dd479785ca33fc7148e5101da079c1e2840721a637040b78eae894f101c0f180ed204a406203ec2e5012608541e282990f461fe43cb87450e6e01ac088877f037e339c076803f2002006403e86130842122c25784a71cd936ee8668dbaa1a706fc3bd81f0894b024c17284890102129410a817502d6434c3fc87a305320f1471b50d38e8a347c6e3908981da406249cc52d0e4d129604081751d5d1226244828b1dd1122604084a51272122280bc68b05ad24e61728093042a05cc49c90171aee387c15c82950f421ff43d68ff8a02f085417281791b2a398407382b90382405a828d051038206fc6b050519afa070c6dd501781260f1414c87a70fde1d543bf800501453fe61728ff8927324e41458e369273085404982e5078a0a6449c877f02220a2c802c16d1b8d24e607b81bd12720ad41459004a02b39840df8dc6a00b1e843fe87ad05ca39847fcc0f1080e0c423bfc09303ce0f1486981ac894b3a7c71481731ca2101c07883c505ca1294757477b81261e243c287f30ffa1e943bd9088894b024c13f8e7904220adc3cf829886c33fe43d0408181020d8425247739d1209fc78344a585163c1a1b0c3611c663a947688dff0122079c1e282ef042a0dcc870829886c3034c1b0848985163b4a222c68b0a610d8617283611bce0dcc10a809300d63f243cb87f90f460a5415b8e2304fe38da1b0c21501260b941e282990f461fe43cb806b05ca3f2414590ca84b3079c035837320a1034e1458eae810311142448eb91dde38e476b8d291c0e3c1c1b081e501da085404882e300d609646e780d304b2373c02b81e501da085404882e300d606f40e98e650eba41ac03c8081094a3a2402184af01fa02b47928f2d09723c9c217860f09011d760f280ed0eb71d143fc878703e5129607684a5052a12b63bf87a0894b03b403c80431e4a020404b82b5017a14ac79684b91e4e01d42524259822e03b410a809105c601ac01f90190e821fec3988793202e006412c8421092a3c9c03a84ac86c30794076821501220b8c03587731cca40540de81bf1b9e034e1b09013052a184c3d187a10ff21ff43a2875b0f5a01e404080d30626010c24790d686c303b410a82e300d6025c15a82b71d12016405c80c101ae03f41b08f2d21aa1fe43ae80d30a7a3c9c86c84ad80d6129425687410c261fec80250d9806e00d41288f8f02b5129603c8081008612bc2528f24a1ab01ac3a287970102096425784b90c2612ac7935015822e079404881af0ef61dfe3fe878503e51dce08b81e501da085404882e30ee60a543d187f90e8a40640c08dce8ee703e40768091012e0ad415b8fc31d12373c02c901901721d040de87fb0ef206ba3b7c09121a9122622284891d4a3a7c67f8e291bee0b9404983c503ce045c3b790cb0efe06c40d687731ca2101c80a87a10ffa1ee41f7501581260b9414c821120230a0473c4773837a019c17280f920221e8c3fc87731e92058a808c093012e0a6414b8211056a405473c477f81da019c1e2809305ca1df43bf87f90fe61d143d29010a133019c03c476f83ce03b403383c505ca41443b787fb0e82019c0498fff0fde1e9c808d09905311226177848921960dcc6f38dff19a637ec04881e7078a085414c87a30f421fe43fe87450f7240446f590cd880e0fba808c0ed030240646d7448985de122466e8e331bce03b40f48fda89130bbc035809121b2079c17784891da111162229011219643347528e9f19fe38a46c282e501260f14076803d05720a5c3d387ef0eaa028c0e081c31ca243460c08dc0a19b0dcc8668de6a023111480884450122079c8688ea51d3e361417283c505720a5c870c7a10ffa1ee41f950d183ce024403582ef21a234547688dff1b1e0f1410a811701c600f414c87a30f421fe43fe87370f2e1d6c00c825d01a6437e210849521bb184c77c90db80ea)) (q (ReplayFast.packedGroup 6 0x6fc0f94de19bba14fc0408de08f17036407881df2052100c20281f10f161ad47ff502986da0e047658cd28f170364170878b0f061ecc8149112889f330c0df8111089e43ba6d5c42f21b51cee10a806b05c2024c29f86b50ec243b482d850b052a0ad405e44a781a60854049807d07c21cec07684a71b56434a88ad099007a3652889c2151fc240ac888c25705320db4842c3c3080536ae253873b01da034c10a82e11b5606046ca8e4b857200f48424dab894e1cec0698e4b042a01ac170809302ea063c88082b91ac235ac6d58111007e42240f287411fd63f843988163201610842d0861321b6368a880c21505c21fcc14a86130f46408c8804e4b842a0b846ca8dc7057242248418294894f129c39d8e4b1cc1443e30990da9c97423c1408e4aa21b0f0c827c1ad209e0a62253c73b01a6129c03e510b84320942884c07b1fae3dd2882d02300f5440e21784a8894f03b410a82e1094e016488191051f86074c0c182b5052a1e8c811906d220f03e463b8f1b21ea130c78c5105a206129c02c908f01f24412866c0ed09864332882c21505c2371c0889089007e1d043a1902b1fa60a5414c82b5017206f43c95103894e016407c80ed042a0b84209818102ea063c88187951fa2403c3a48295211241b46e982b51bbe130c05e852b1bb9440e84780f901da085403582e10126095c805836d0c2644043a0874320563f4c14a8299056a0f0c05c8403037a0c1c8818111007e1e4a881cdaf1bc207943f8853f0bb23772880c0ed211241b46e98ddf098612ec6ee8f651bad129e8478e85211e03e410a806b05c2024c0c090fd094e36f40de82b50222422401f80b90e821cc4011805b1fc23a2c805842321ff184c86d8e8e9ba703b484490990086374a87ec21505c2129c15b8dbd0222422401f87410e8640ac7e9909785321e4e8178134894f03b410a82e121ce0a542538dbc8e771e4c073873b1afa425c65950fb8846127284bc0e70316365239dc7930e76425a87cc2b5127202f239dc73b01ea176469f50f5927202ea39dc17f00a203d407090f5056a0adc05e90f904fe1cea87ccc3b12723a5287ac0d3050643d287bc52d017943d610a82e1052a1e8c7fa87f30c260314035809302e606340c58dc71c0a3a1478d81110096058c2d087371e22108486d50f38cfe0b5a869cd7d0572434a3c9c793212f425c673501b85c2406c14a444f842a0b8415b87f3089e0a5284bc28b1cc11e4e069807d0f26425c68f50f1885e132c2415097a12e0adc877c28119e943b63f887dd0aad439633e8726a12f085403582e101261fcc14a900f20b61eb4189817519a607943b090118d2e3ffe3968d42889f08543d187910ed2416c0358093089d1e4e7ff87928e770adc39d4fff856e0a2c39d4ecb9eea1dd47b0479380fa1e4c069473b85063a12227c04b0e7608cc09b85e9089e18123c9c21501261e4c728c3e10815370630784829b0b0f0c67fc4050805034e84b8e5101e201f40698cff1b82361415c81c1007a3b260518ebda1021d426e0cdc11d5d39e6811906c9bef077c0df803f00f1370607882e107c243946e0805702de37dc0c48ecb1cf20adc8084e7983be439c7ff8e7921da1d0484c906d008612bc26184bb1d7a3b24761860f0a5610bc24050ed822e3fac81587fb052e1c241e38378a1d703f429580bca1d310bc24150e78422010484250e581e2077c871c1bf21c300fc86cc75b2131435602382112097028c8258294a12f01f484b8eaf07c2361486a9010a1af420c03d50d581ce0ae40f580930422434e2058792886b10d421986f285a70164169852f0179434615a80b89fff3ffc7b0905b1ef20a543a3800721313f6684c8fd91ec1425e84b8eaea19b1ad429f8554a12f034c67f80ed211e434473c805901f231340ba8df7212e06f405c90c585a61c9a84bc03f0222079484c87410e863fac7e98161026a424619c8358a11f03b41708041056e0844842c2950f4642068119098a0eb1e443d1506983860e627fec0e7008e0af47fe50659f8a4222830c54d0a29415e2288588a0ab135425550258302370a73ec2811cf940660de80b8a02724e42b6439982221dfa1c8c3910dd60e62800d00309391ee603387b88f270b843c94ffd811e3ff24bcc08f12f13f360358fcc9fe301ac7f84fed81ca3fb27bbc0751eed1cce03687329fd307847f4477f85d61dfa7f1c0ef21213f2617290649f2f023c82a4f9383c243123fec075215d1fee0f090748ff3078483447f78a7a42023fac08f21091fce174901280ff019c03f407b80ce01ea0d6c0910359095e0358256814f023c053429581260a520d7c091035d06c604881b0893f01b424f449d80da1272051c08f014513f604a84fc893701b424d44a380da128a250c06d09410976035825c84b701ac12d416580d205920b1c06902c50586034816089ff025427f40a5811e029214cc09305310a5e04982968e6f1fe439b47918ff21e423b4c7f90ed11fc63fd90608e631fec39847ef8ff61fc23ebc7fb0fad1efe3df87f68fdb1efc3f647e78f7e1f9a3e4c7bf0f911fae3f787f48f871fcc3f547898fe61e2239ac7fd0e691e3e3fe87c28e7f1ff43c740198e7e006239dc73b00311ce639c80188e6f1cdc00c47358e6a0062398c731003101e6075806700f13e4603381df01da00fc0df80789eeb) (q (ReplayFast.packedGroup 6 0x77c078809305c601ac25682b5206202f40de84971fb912b610a809305c601ac14a901b0fe6403c82c86970e5a3c7224bcc7701ee01bc04b80df060e3c7429f89391e31113e22784971d4a38cc7688d8f012235fc72d81df01ca37ec68a803d095a37140b78df71bfd37ee6c78ea505d238cc72d81c101ca370c13f8e809b870aec86a4d7f9da238cc6c7828b1a2a12b40c08dc4895b070c088803d01c6085417490990e821d0c8158fd3052a0a6415d8792892f113c03e80d305c6125c07884ad1c5e35dc10a82b9052a1e8c811828b1c51343607881c5008a38f2256c4ad1a1a362c01e81c103be03c41f0807921321d043a190c91fa635fc6e1816f1bf6045c3fc8f4d035935fe0888e989a1b0b8c10a8d0d007a395a686d08f050235fa256c4ad0516343274fc513014912b610a82e3051603c465982b9038212b414a4e5781e2070471ec2b92095125e06982e3089e125c7178d771c3e085415c80e7052a1e8c811818b1c5333746dec03d2131125e069844f00fa129c6c58e570516343407382e3092e05d46fd4497807a42643a18fd30e823fac048806b03ca045c7ec81630fe20dc471e8ee51db6083c81281c306b204d2069ce2901a63a7a227c07d0516113c7528e331da2345424b8e5b1b7a3bfc07581df01220ba410a83e11de642643a08fe120563dd4805829906821c1c1bd80911bef045c6fb4ef381fa0ba410a806b0076010c779852b017a0ad414a87f30f46403c309902320b23d94836848f1df137de174821500d642643a08fe10fe21cc486f900a9b7b03ac0ef80971e0237fc0b78dc5007e03ac0ef809105d237dc84c84050e8236f406c91129e03045c0488f0100820a047404f0185d2085403590990e823f843f88731201614f421090dc892f38cc7688175030237fc6e2803f092d39f60b18f790e71125e04881e51cfa045c174821500d63c0403f87411fd63f8439881632016108424b90dc9e0331a42578ee79dbe03e48094edf8d921c9a73ec41301f2025c77f8dbd81de0ba403590990e82444c3f880dd1e01113e145807d089e3a7c7178d0d05c602440768dbd1b8605bc6fd81e5022e3b9c73e4edb9fc201ac85b861309323b7c86d8f6508423b6c02187309dcf01ac107906b00821d043a187351fd63f842108163216e125c30990db1dbd36f671783e1022200fc6de8e57037e42243a0874321923f4c74cc489026a3a5e19d83c89b7b36f42ec8ee49b7b03b4717809105c601ac6de8e5703be42243a087f11c7b14fc3968ee69b7b03b4717809105c601ac04b80f91b7a05d46fd81e520c936f674c853d00ea3b7a227cdbd01fa404410a82e1051601f41f0909701e2113c66e90f91b6a015c0b78de70ff207841b88ddf056a02f42958e3d008642643a0902b07960a62227cdbd01fa425c808844f20fe05bc02b81df01fa423c6ef82b5017202f40de852b21da423c0788e9700861d7484c4e9785023a2a6efc0f101fa085403582e101260a543f9901b0f46403c30986b32046416484c906d008612bc247856d0a5612ac7984dd3808642626dec28b1b7a43f466e4dbd9b7a03e483180e101b24044170828b00fa113c0ef908f1ba606246ef8e971f231d043a391130f1210140fa4e97a0da130c1408e969bbf423c1408e949ba73e440ef80e101b20b8487f8dd302ba377c88bc7b9098610146eb906c9ba7077c07c8dd303293e4606c82e11f2242242028dd7a2261d026e9c0e100d60b840498dd30e823f843f8900b0a7a184c82a8dd69ba703848368dd3095e12e46eb910d885e3dca831c4a71c3d36f6808821500d60a2c03e83e1212e03c46de8cdd1c8a43e46da805702de06246f38e4703c2130c869906d056a1d1c05c878920c536f684b9011089e443402b80591b79443683f816f03123cf415a80b9037a0a0484780f11bde3a5474b875d2203130c8364f3d83be03c410a806b05c2024c14a87f321a61e8c807861320464164836848f095e12ac79e4ddf9bbe05f46d750ff8ef2377284bd011042a0b8414584a719ba387c847818102ea063c7118db51bce440402c803f2112043c15a87410e8602e48158fd3037a425a87ed08f0502388a87cc21505c242243a08fe12056095c14c90ef86820f2a876c2811bdd434e1708093052a406c3d1900f204641642a5906ca0ff0a046ded08f21fa06fc6de501982c63fac3b2501181a638a2780c53f01be0c1c7804fff8fe241fa74cc53f01be0c1c7734de18b0e04da227c4a701e2077c069821500d60b84049807d089e036407b80fd1a7e40a43c587610fe2416c3c182991b0a07d23c5c53f1ffd113e03e80d3094e113c02b80f103be085403582e101260a2c5e1878b1a7e37843b0905b21f20a526f0cbc300ae43e410a87f32022406a3c5c09701261cec3b087f120b61e0c14a81f3056a406239dc53d0a7e34dc6a180750101113e0ef821505c2113c07b80fd198634fc0df8111221a1e2a227c73b089d12b60ef84ac8e77025c07881df042a01ac170809300a205e40c88de1052a0ad415b80b9017a06f413f8dbd1d2e044439d8e950a563a2c0268587026e1d947f087f10e62402c210849521fd1cee15b80f10e761cb474c4de180de03c40ef806b05c2024c3d187a5201e3fd4813878920b2402c3098de121a6377c6d7811702c616846eb84d3095537860ef8de121a7) (ReplayFast.packedGroup 6 0xfc7428e81208e074c5f841a1834201f41438e36884f00f425f8513078f01ec1bdd053014906be3f385588343062c71e82e9042a024c035807d092605740d781e71b5a0dec6cd803d21321d043a1902b0e9e3f4c14c82950342069c15d816b014a1cc47448dcf0a16108409b858308963c94030860f09090dee0f38dad05d208542138fc31b9e00fc1bd9098835f01f471e818b09260ba410a809300d60f1c2478299078a366c01e90990e821d0c3a38fe10fe21d3c7e98789201606bc6e7816b0eba39920d7d0c9035d123e174809300d61e8c8079023204e416484c906d2016010c01e84af091e184c6cf91031b450f1e03e8e3d0316124c24a8f07092a05741e38d6a8f1719f433a43c785d20854835837b8e823f848158f7520160a6438383c706f512561748215012601ac1e28e57053206f43d1900f208e408c813905920d64264836900b008612bc24786131d16440c74741af8222070c39881af014a04dc2f484950af6112c216449385d208542498e07078a395c14c81bd0f46408c83590991bde00f43c5449385d228f47ed83731e0e045c2498d6b84f23a22249c2e91fb60dcc10a809300d6010483587411fd63f843f8873102c6402c21084930c26436c793478ba08e35aa213c2b5059e439c744418b9c7a01f40c5877305d20854213810101f604140848cb319ce34fc0e081df0f16334c68f816f1dd2330c1e18111209d1e2e0ef82f905d20854049806b022e413c1e18ef908060db47b08f790f161d7a77cc4111a3d370e17c8ecb06da347c2088402884f0ba410a8289084e33766698d1f0f4b05bc7748cc307860a643d28fe5091205d467344279a3e0ba42138cb30e76339c0e08dc304f233d239dc77b03021292213c411022e079417c82e9042a109c82783c32052100a213c41119ba339c04b811703ca0ba410a809300d606f46a181bf208e0ad46618cf5052a015c3d1900f01763fd482c8f6102c61cec1bb83711a7e14ac698804f0e6e15dc21386dc99bb079417c877b037a337404b8bc305f21cec06f8d3f003643d2779c1c302fe371a774c2f908220e042014ee58cf23b4635186729bd7077c0f28dea99bb0ba410a809300d640243b0902720b644423bdc41505f20ba410a81e5022e413c1e1840306da3b2a0c5ce3d05d201f40c5810101f6041466e8d2919ce32cc6d683c503821dea0c5c07d03161dce3b98cdc8eff01ac7c987771fa23dd23b9c2851c6d062e71e82e900fa062c3b98dad0efe3ba41748dc304f60a14742477f813e0ba410a81c120a2339c73283c505321e8c7fa825902da37aa3b9c2151d4a1dcc694906920be3b423b9c2e91b861dfc3b94ea5813e0ba410a8ea51a5212941e282990f463fd412c816b19a53a96772877f85d208541e282990f46409c0b9828521963dd20c5ce3d05d2062c7528dad0efe3ba66948ce7078a1dee3bd81f28eff38f403e8ee5042a1dfc82f81111dd20a148024ee9850a3812752c18b1c7a08547528d290efe417c0888ed199a605ac6614ea5831638f47528d9b20be3b42752c18b1c7a01f41428ea503a63a6678382150efe04446e3418b80fa38f4174821503160a2474c4ee5850a3c1a0c5c18b037a38f417482151d4a34a465983c5012e0a643d18ff504b2334c76dc07101bd3a9671e82e9042a01f47528d9b078a0a643d18ff504b23b460b98d6a9d4b0ba410a9031056a0a543d18ff502e60a1478382591c0928f60f381e51c0d062e0de8e3d05d2085403e818b147a3a666948ce7078a06fc14c8cc30f463fd412c8cd302de347a51ec2e9042a28f46cd9051078a0a643d18ff504b205b46b54a3d837a28f26d6c1e703be39926d4cff504b1350e0de90310172339c02b81bf1985062e174821500d6176403e82fb0126062c6d68a3d1a523a946a14a3d863240c20c5c07d1e5a34fc6d48e99078a05cc0c582d10722432c1ed8a3c9b5b024c6cd8dad1d4b0f140f3853f20593a6669f90311b511b2e36587269b7b038c6de4e579cae1d0484c8005000e1dfa72bc3c505d643248158e5700260a62740c41505f203ec02c82cf017a0cd472dc6830e4d395e1e281e7035938f67578e33850e01f2717c34b07b928f63398a3c9c530be48574e1784220a5483a82329c1717dc33a444f8846126a03ec44f00fa3ba26ffc11902d137ee03880809bef184c2544ddf806a3dca6e9c1f3014a37163a7878480fb113c03e8ed29b1f10d42414d7f807a070403c4d15871e0e2c37944a78be219d2069c7690ea101f62278e3701a60854171807d05720a543d2878901ce129c0ef875d838207ca03ec44f00fa38da256d06d092f41cc2a9407d889e365425380d3089e01f424b8d1f03be12b43ae8d148fe737bc7058e110fe6385a68ac0f105c638146bf80d901fa3c6488b8d149aff423c742805701e208540358d7f1e32363c05c80bd037a14ac785804321b1363e63b90c49aff015c07890d3056a02e40de87791a2b05c478d477989861d6c836475d895a015c84781df01e20b8c742875d01b203f478c91171e361de484c906d008612e47858f110fe7183c2ca90f08ef303c41718f908ebb12b402b81df01e21de46ef82b5017202f40de852b0eba374c785477981e23c6479e82b5017206f43ae909920da010c25784b91e16443478844ad8ef2371a24bc4a701a6113c03e805101ee)))) (q (q (ReplayFast.packedGroup 6 0x418e29e84b90f4a1282252c6570949417e01e850f0149417632b84fca0a3079408b81ac9bc301346f0504f81360bfc06f504b8cfa19c281fc0ed213140b62c385b28ecf13042c3807b0ece04da814c1271f813fce0348ff2a04b043c0e181e5035a41740b1501fa1060a4a80dc2b9202b0854149501180c200e2802c5f90e2a1bca1b0c2e106220d841494fd985c2084415b82949f2304840b44f6587a60bfc2014f3d87a63bba796c70f07461c8a793c0a10a350b461688f2581f602f278ec0b703b93c6678c841e9e37014405e4ecb84123b2a78cce290bb93c462f086dc9e0f17843034f0182920d9277fc23f06c53be60a883b306c93bde08d81b49de70eec1b24ef188de167a774c6790e4d3b4e21b84a89d97177420f8e2908353a962b8858e9d33023c0498487845a0b0a23ec47d0046121a74ac0fd01793a3e02d8525086211fa745c6ef0c213a2622185189d0b1b643024e81868a0f72739c08f01262432732c34506d111c6238859e9cc3091c1b54e578ace1772725c34306cd391e23a86109c8b0a841ee4e3d8b5a162a71cc5f10cdd38de101841a9c670f841ec4e23865e107a70fc6d10c09381e0aa859c9c0b17d42f980389bdf0c748464deb8d52037a6f3c20101bd375e0a58598921b0c3416048fb91f624326e7c6f50e4d371e33d87269b8b16b438c48fb812202542e9857511f5370e15086709b6b1bdc3934daf8312075a6d6c7010e3136a637c87269b470a841eb4d9f842e0ab26cdc095012635f26cac323083135fe2b580de9afb178c32f4d6b8ae6174a3e9c06b0fa6401c7e89009001e42da6a1c0950a861fc269fc09701f2037a694cf9501be025c0ec4d1f885e13247b94cff80b602ea67ac3c507e5339e282901f0a1133761008eb899a7041c06f4cc3838a028a659c5f70cdd300602184b50fe712743d2d09f00f51e8e3d08efd09823bc23d0c4b509763bda3c8c05101751dfe04c80df0ef7009c0db4773824206d23b7c68b0a6d1b1636283348e77028c6e281f28e6f101c0f180788c570eac0b4462583d20dcc0b0437185d2085484487411fc240ac7ba829906e20dcc1e5457b81da0ba410a8e4a894f19ec25344a5856e084480d448f8e8201ea245c04100f510ee2ff87a0850b00d408e811f21b60966312862b0de5062e17c8334830710ec21c86f28187024c17583c5205901f603e80c3050e3b4a063cfd7216d030e0c580c5018e038471e807d04b203ac07780e30186305470f8e451aee060c6da805703a643d20c1c097007e060c17c84150ffa444c71f874100fe12ec2ed8e46830738e40c18de702ea38da0c1c373021e3dd43ba81608187062c12c80e300fa030c1438d948187062c12c80eb018e38f403e80c3050a122c17c8057082a3f0c0e9818122260b3c742874103060104883807e850b030c0c5825901d638f4063807d091608547e182b5052a1e8c8138f7502d606048658f068187062c12c807d018603ac142848b850e3982142c0ef050e3c6403b82f9012e03842ed8edb0331030e0c582590186031c71e807d050e371c088803f1e0e085403583c505321e8c81190270e6e01fc8058421095e122c30984a91e21096603e8773031638f403e8259050a123c1448cb301ca339c68f816f0e76334a247c2850512347c02b812b02de334c0c08ce701e634fc08b82f9082209e467a8215018a031c07090291d960dc42479085209d123e0de8d4301760ad429582951a621e8c0278791091d0e6616890f6850b08540638399050a129465980e519ce1dec66e4285850a15ec6ca80e51cc115ee14281731b2a3bcc3bd8e048733030c06280c70512330c1cc8cff1a3e031c06280c30732339c0888215209e0f0c17c84110f4a334c3bf836d08050e6668f8bc31d0233d4025811102ea334c10a806b1d96370c1bb837107860a643b787a3204e1cdc80585e90af61b7212cc07d1c7a062c1cc82590512347a12cc0c7050a05bc12c43999c7a01f40c580c70fe63a6471e821500fa062c06387f3050a34a41cc8cc284b308546948cd3078a096481f82988fe7300480a8c011a3e06f47528173042a1fcc6ca9031056a0a543d18f071b523812600cc01050a33fe66181bf19cd30060ba82850fe734a466983731d9512562b985cc891f06f405c82b506b608c20c5c18b1c663b4a0d3c20f20d63f5c12b41a186860d8a0c5ce3d00fa062c0d081a71c6e104413c8e2305f20ba46eb906a834f123c0ef82e9042a024c03587f3092a35f401e90990e823f84815900b0532184c0d387310e5a1084739861521b639b224ac7f3050e12523f9c287091e079417c82e9012e33fc6b5841522261d0484c906d0076010c01f8c0100e238a43f98d7e98033a146008e808fe703ec04b82f90972130c76d87f31b5d35fe74a8c9b1d0135ae07d809705f23b6c6f54cff83be0be4174906b0e82444c20a8e60947b14fc29e8f1d1e22124e30e84cb0951123e2498a3d091e0f841848d951cc210246bf4a3d8926123c24ac2f905d2105488987412229123e10a82e9091e0a641e18ee908220be41749113080609e43a0836d20d63b2c6f7449389260ba424a8741042a40ac14a82b505320f0c3a387891fc23dd41b682871cc228f48718dc6947b0be407d8057017206f467f81f0892b41ac143827d1d09124e17c82e9082a375c8359099050e) (ReplayFast.packedGroup 6 0x23962ea88e49bb30ae44bc48e5997637646ed84af00de239425881890b7a2eec8e58d1a91cb37640378cbb03123482466c8a5119a114c4724ddb9bb201bc03a8ddb1a393a4e38991a11efa221a6ecccbb1bb23a4a28fc0d70d92147c2b64dd9897e110c2ea80751bb13a4e65d84af00ea00ac00d85d5031216f47498483236236d2749cf091e19378e73384b91cd11d1637b87449bb7062465d4dd98312470a6eac5b10e3d331636a835a998301d40398ec723563b1265fce9309863a4265dccbb00ea01bc6608cc51bb2130c6ed8cbf17de12bc6634cbb895e32ec25a91c5097612e46628dd51bc6331e2de91ca998b01c403785d50bb2065265ec5290e4d32ee0378cbd239a32ec0c78cc7096e176466251cd80de01c45d584af03d606542ea85bd198a32fc8e5d1b10e4d3fb60488feca3930bbc84551c78e3e21128e2c02b00361be437b848317d9470e7898e1d896a3c326e0c02b00363702069c1c501a535d66ba8e1d038635ea6bac1c5037e35d28e0c645090146fe34580b70a7146661079198a35315cc2c4513580e601bc68180651a9246a41789134a37b08b430551bb8056006c341860d0901034e05280d3026d46e67848d1c8fe7005c00387f2a36f0ce47de51b5808601ec8d9c4611ba31e3c3a1458d8ae2163265fc075197e12e425f8dd0997f01d40378cc1096232fa784c4b9097e3c228d8c02b0036183424151af8d121c9a12ad06b0e8209543f851ad87823dba600c423180146ae03a807300de12dc2618cfca35301d40378d490c2a34ea7a2d07106253cbe03a80711c323d041b986151e5e1cb47a251a78f1e117a8d2c25d0eea05928d1c3f508394686039807107fa0d2c1cd519f8d12092c7458362a33b1c14788519b8e8e1f4425c849b001201ea8ccc2e31f991cce39990b6a32f1bb43788222a32b108c259849aa327083c8c8c2f1216d463e24e80d1216d46362a99105a20a1f828c5c023005600c401b8f530b3546262fb8676a30f14948c2c4310a05460e389872ea3030b9c0739008a237024c0488d0f07a6337a5c3c1e5022e05925c1c43f0de52dd6174825c969304940b44aad837a0f0c0d281b919bd29e60ec89c983ba046c7e049718cce10fc28342658e022dd437f870117061c0c53c86d50da609941f0840107fa2ab439689710bee0f242e6828f09de19da4b8c9031202037c5568b871ec62d244b883ca84cb1c0436986fd0daa1c0c37f8b831206240453c872f0d5e1aac06f89c9155a0d2c5c3890312020f5c1ec819f04ca3d645a4426581be158c13282ad015e1a2c8be426581be00cc13281b707360e4c6f380ad02de07724e4cb871ec62d248c0868b139225c488d51818ac62e1c4b8911b139245fe057917d99ce14d24b8c19f034a3e644b8517b834a446a8bcc02b0036177472b8561090145de0d285cea2eb16648b9c59f0afa12021d6c70f075a1c8a8b8c45522df178c302516d87423eb28b5c4530c0945a630391678da21c6a8b2c1d903ae015c05e51638bc21812742ce8506b5458634885e70cb10b6634580b705b1430e00f90c29c17027404d8e0aa2bf0c2435c515d99f23aac25a8eaca2b73a7475786571d6945661128606a2ab45544055157812e026c344824b05b5455604b809b064608fc16a485b847e0daa405c80b22a2216c44440c7818e01ea8a9c3bd1edd202e1de914f101545461de914f8e16208e2e38722901744e44058823077a211c40b914f122a211c89c8817068206948a8911b12594546898809d012e026c253867d0a6a19d42ad85f70ca1453e04b809911b6028448a81a51ae13ef638385e70db938b63888fbc90d71bf4431c3e10e5d21862a686b6903b1c1c788480b904621e41de886b2272202c0d286f510c22072411c3bd104644e489f880b1c5a218c4348dc58e023712716c6f910d60694430c097013602647168d710522028443990e510c145361048196a297082420f5143813a026c25380970062007433e91429da319e4768514988ae18128a3c6810e4d45166db8db103823562411c81d077a43e438187190b520824417819b0b5e023441151318d0644c28a1c5370a6a156c24151418b72165a42dc85b227f1c0c38d513d86720d6a89dc0970132076a89cc097013244ba89bc543226b1a7c3f58760a26708b481744f589e213d47ef5131813a025c2b08534a25f080c0ec512d89ee1962895c12b03b544a6098835aa24f04ac1ad51258bc60a4427b865ea247089481751218aea3d6288fc5470d6d447634282d8a2370a441e651078682441a768c09d01363b4288cc5e30c0d445e11f82daa22b09ec20f51118df61c9a883c1a50795440e15d83cca1ff00f403d90530fe943f604b809903fa076287cc02d02d143de2b9858aa1eb1a8c36750ed80b602f2873c2910791438e10f82210de5437e379822107b9437604982e10ec14356035820f0e61434e2a184290c2a128a865c3b3212f05341b5508f81f60b2405e508d87a606d2291c5230e4d421608280dea1071b342b642c785ea0b1c83fc2170555105617c8415080541e62b985cea0eb178c30448d1a09e037c04c83dc914b41d4452845511a141d622b8451116d41a6287850d1ab934f64e88b991a0b0c342044cc98f4a126a65cc069012a195c65c8d3d1a0a33240738045057210a410a810f20f1419608380f91ac5)) (q (ReplayFast.packedGroup 6 0x3b84835820f05d2407a27cc027036a0f0c03880751c2601cc7628efb19ca422484587411e5240ac84690151dc10dc626281c5037a0ddc075807501ae01cc0388065003612fc66883711c0637d46b48e09017602e429282b5050e38446fe8ce5012a14ec84487410e921fc43d9842d83da0c421b8c027037a13141bb84bf19a206d40e2807501ae01cc00d83711d5a360c75d80bb01720a1c292852f1d463b0c04a853b085a336c1e98e771d6e0b947f4442d850e40721b8c1e1098a043c0de802706ee12fc66881bf038a03ac01f807500ca147c6c982871b1a3394844908b0e821d0c6cc8feb211a1fec6c4809306e220f43f8857709f217b4216451f99620ddc67980d7003602ec05c868b00ea149428f872699e7035c00d80bb01721a2c2578cbb0a61339603a802705c60bbc1748eed211a3b3a668c1bf037a03ac03a80d700e601c4032801b1aea389c71a8de51c7602ec0f085251c7e0a1c04a853b1c6242241718fc49973078486c4cb180e213140378ec68a4742043c3437780ea01bc26284af00e22f0468e8cd1021e0ddc2918ce503c2058c7fa8787197234e467980e5196133ce037807500e233440f08bc103e60714658cec1196132e6037807500e233440f0810f02c63fd43c38bc101ae006c07981f3037a071465c8cb08b4b07142d24cdb81ae006c16580b8907b024c10a87348b4b0394052452380ea01bc291818f1a75148e0378075095e148c2c185871a5e46c42d2452380de01d403885a90256009c2918cb1107a336c0db81cf032920f603780750a4632c45e080d7003620f465cc0bb1eb602e241ec06f00ea01c4668810f03ca058c3b88fd30a4632c40de8137009a012c6978cf301ae0b4c2d2c06f00ea2f04393452380de01d40388cd1021e148c66d81e520321692291c04500de01d40388cd1021e01cc67e8027036e3f040de81370eca1da47f587510c4a058c69380c507a6028c7388d0a86ef131403780751a3a12bc76c8d3906ee34ec25e85231a5d169602281c3026d148e039807500de33f40388cd1178204ac06e80d7003600a4393828723621834689859922ea0b8c7ae867d0a4614bc2d282ad1a6e32c40f481e51a16349c66d82b90e5a1dfc41e81bd1971169603780751a722f0409580dd00ca006c0148727050e46c43068d130b3245d407a8f5d0a1619f4291852f055a34dc6588d0b0a7601146ec43778b5201bc03a8d1d0b7a063c262806f00ea33945e084af01ae006c39391b11a5e0ddc0de81c5196202ec34580b886ef1314026806f00ea3b6469c80f300e233440f0810f00e633f403281f30f0e1da47fa81371f2615c41bb85a49ba707146e94ed9898a01bc03885d91d8f04ac2ea819481a7011407280d29a2f1bb42ce4ce380ea01bc6718ce909623392680c4b11a0132be65a84b1195d344668884b11a2d3b0665e87269ce30ae415d8d1304f233ca65ec0d70a5a32f42b64e6b80e201bc66784b119a9233625788cc8ff30dcc3fc4e438e8242626d0c2bd014d3676107825699d70a447a64cbb9e1a1c9a472c2b91dc5206e03a8ceb103612ec25c8f1e90373c542618f128f4332642608c8a8a3f325c25f8c8a898b239440d84c5097212ec28f87a1050e3c7a3d0c4af096a12ec3d08ddb050e3c3a28fc81b098a32ec472851e99e308547e64901845a0d7a28fc4af096a12ec3d0851f19e11e867868c908a3f12ec25a84af01ba035c039807100ca00a43938cf71c1e3b043d085d91dbe147c07682e31cd615b479c81e10a161a2c33e852d0a820ab46d089011db933c625d84b919e23c7a262ccbb11ca206c03a84c51b3a130c6788f129b3b01d46788f1491d70ba480544c59036239403a88eb0bb239c40758f15098a3cd4021909900e201d470a85d91ce2078407580731d8e037406b806500561d043a3878903e607d40de82871dfa0b8c2038f2b0e5a1dfc7a18e431a86070479f8da70a42140a262c8eb0a8e110c26248eb91ca1764038806f11d6066a698d1c10ad933de06b8529237615b2475c81b098223942ec88eb19ee01d46458ede99ef19148bc48eb9036130447285d9095e01d44758e6719ee0a1c3d14cf780ea01c470481e101d601cc75d87f906e63c8c03a80731d760b8c64580d70ada142c06e806500521cb479b87270a3e1a2c33e852d1e620ab46ce85431db2240601e8dd891d7035c25789010ad9224e449830d11d524be497830d1141206e4728cbb103633ac678c1810bb933ae03a806f1a3a348c25b8d2090372394038806f0bb2066c472881b01ae12bc2b68ceb23863b7a675c0d7095e15b4015801b238132f600d8e95112b1a14393481b91ca1764257807100de32f414091c31036335c6758cf71a6a078402782871a3203c4393807300de340c17180751a76142c06e80650052147c345867d0a5a35041568cb70a8246aa40dc8e5197a470c14080dd00ea01bc0148cf1050e344c393868b0cfa14b41568cb1112a0edc40d4cf18bb212bc038806f0966333c67181e1050e3444078872700de01cc67d82e319e2142c06e80650052147c345867d0a5a34c41568caf0a8222540238978a38701d40378bc7178212cc5df51ab912a25e265ec4af12033c3465e481b90320eac89e881a912b0ae415e8cec9057240444a830d10553c36015801b0df21bdc2414ddb81ae3b7c39385290ad9) (q (ReplayFast.packedGroup 6 0x2eb466b84b7096633546ed8cce898b07143d143718baa16a4038806f00ca0dc405384af0056006c3b884c50e420a1c666879b0c1a1204297868b0502329c66582bd238d1e6e03284af014e32ec3b844c5895e029c032877106e2131401f84b90e4201c40398df91e1a00ac00d82811be2083c1438e0101da0b8c39391bb0c1a1204328850b0a5e184c6b690b70f3636823b8c0711cd612d425c8e0c8707073c05d4065870601942578f0d198d189602280e51ba512360f080f11fe501961c185d5014e18943b8806f10363444171838306e2063c67180f103c213140878065100207d424683bd1005200603786251036029c688838306e2063c67184071002151429e8d470e5a34aa400c06f0c4a206c0538d1107060dc40c78ce3080e10144008caf0ee20b8c07881e1098a035c03280270036201c2588d25104e07cc0de81bf0172336415a81b5211a0f0c68482150526416c86e482783c2043c03780650f0e12347fa809301223e4c6848cd9101f0db47b24807831e338c203877105c603c40f0810f00de01946998d2b08460134403848d20b220f468781f300de009c0de81bf211a337a403c40501ba01bc88d83ab0805200605386250ee201bc40d8d1105c60e0c1b8818f19c603c40f084c5021e019404781c503e612363c387831fea1fc424681628ee301cc0378d0119f5189631285d50705189605384c507060dc42de84af096a12e40c78625050e00fc06b80730056006c72e8ef51d4e03ac0f084831b82180c741906b041e43643a181bd038a1cfc6c890d1046518962de818f050203b401f90990e823f847f5810f095e01cc3128f0d0ee1189625c84b51d7e39a474682e30c491dc625791ca8c4b1fec1078491216d111e2c086f2870713141b880a700e60e0c25d84b9088e3b341438f0301da422417187411fc20a0474d81a7041e3cbc85b4383814e0e0c2d083710a3e029c1c184b7088e13142d085b10256035c038806f004e006c46f88f1032a07f42cc880f036e2ab466f9025196a02e47ae80ba888f13142ec84468a3f0f044824447825601c4037819487071314095807100de06541b880a7098a12bc03785d91a8a12c429e8d35088e209c312851f03d20e0c696451f821e01bc03281611fde1dc4047809500063f4c65b8d410a4a147a1c1c37110020e0c037802703ca33848d08fc09003209c03780a70bb2351429e80dd01ae20040fe881b0efe34643968ce103ca201a413c06f014e17646a2853d00e6340c06e80d706e634b439681fd0efe3384048881b03ca201c68c481b850e0dc2403c06f1a9203d435a9134888f01cc0378d0305c6111a312c06f01ea111e1438d1886e30dc422385d71035111e1b885db00de1314095837780e206621b8c4c5025601c40378192814f0dc42eb84c500e2029c037812b0331029e1b88377098a12bc06b80750056006c1438447100e189477e84c31df634c403a88271b1a038c01f850b014e1d0c84c40a781c601d40388dfd00e63a8c01f80270e9e02940538281037a070c73f8e310576339476781a7211a0dcc7764625900e12bc2238f0d06e213141bb803f1056043c3128827198242243a18fd30a3e14bc393451f81ae00ac00d80bb08fe06f428f462581da00fc25780750bb2330484487410e863fac3a7873f050232fc3128da50986369a312c20f0056006c31282bd0a1608cc30184808c4b01d401480a5014e070c6d082b5057218947108f3d1cf520ae076803f00ea12bc0388e150986384c84c87430e921d3c3d988271ad220ac28580a7057a0a046f6482b80e201d40398df505c6035c015801b0ada1204359860f06260af46f648279e1a3b9a403c18f06e11e8e15e80a28c4b01d40388ded1d0e043c31245ed8b521c7a223c37700ea13141b885ed031e111a3d0c28106d11b26186840e8bdb0a1c03a812b095e037406b80290f42063c3d1859f0bda32f4364856d0d0e1a2c33e82ad041220ac4038835104e11542d58f34900f01d444985ab11ca369a3d0c18f0f4117b603a818f0f421c9a223c4470986130479944479e6a12fc7a0437180ea0dc472f8447050e39622bbc58308fd13e60f491c8888f131403a807106e237a408780731c9e397c1bb802721120b8c3a0902b1fd618947318447037a13e46bd8d75211a06d472a83c3203513e6262837706e201d472f8447037a01c46f4810f00e6393c84487411fd618943a487b305c603b406b801b01720ad42058310888f01d40388de9021e04ac0398e4f21121d047f586251cc61d0c39f8fd30e9e03b401f84af026e160c27c8e6f0aee399c2288447014a35ec1408e4921aa025440385211cd915de03a802b003611fc285852b014a35ea27cc07300ea393c07684af01ae00ac00d80290a8e12fc6f18dc108fe120c724850b0c06083c05282331af60ad415b80b91caa3cf40eb4371898a0ddc01f84af00ea01cc03880eb19620dc427c8577019e07846fa8e131bfa12fc26190891c1238543a187470e961cfc3c487e703ee16f4038807500e637d4015801b1b8211fc2418ded0a16180c1078557061a08ca2bbc377098a03ac870451f8b0604da27cc37106ee03ac262803f00ea01c41438cb91c050dc66588377098a03ac06b807500e601c4013801b037a07140df83711d8a384c6d28e4103c202e40da82b5078613e482382c91d22) (ReplayFast.packedGroup 6 0x3cae2d4859e9e3f15bc36d8f1e9b271c046c94f298d221ada701c7151c053c8e0cf8f589c7f38fc1ac4cd18256334278fd1270b393a8e387834b07ae08747514f0d813e0b02781c3e103d6103277ec30d1c4d3bee04f81da9deb027c8954eed83d6075a773c19f1dc70d2c1fe83d89dc30a3c76ec34b07fa0f5a76cc5870e3d3b5e34786b88d770c3435d4ecf861a1ae2766c22d1e0d3b261368ccc971f067c2e949cf939e2e3c6f88a7e9d8f087484e4ec58e021c6a761c05701713b0611282c49d7f052c2cf4ebb93ae3ade6f88a8a9d4f0c841464ea3875e333274fcdf1150139c61168e709d37052c2ce4e9995023a466f889d09d1b08741eb4e8787ba0f64741c2ff055939fe37c8e5a9ce30d7473886089cf7114c8b74e77825644f26f6c3ab1bd939ce6a385969ce3110c095859c9cdf0d2c1fd83d69cdb089488c4e6b8d0a36a2734cde30811399e2df8598904f1c544134e638aea26da707c3091c1d397e2ba8b609cbb15cc72cc57116ed395622b91a89c9f07ec0ee4b0388ae11545814e4980c2120a720c19f051e0f726f6c2631bd938fe19b83d69c77115c2c74e3981f202e271ac33707b938c68b8864d1411389e20782c5038a0d7a710c32f0831386638a83969c2b08b46654e13865e1b3a708c1311a1d383e0f5840e9c1b0c041eb4e09866242aa701c263213938065378df1138537f611683589bf31bf438d4df5845a44626f8c22d21212e0e21e8b829bdb1c546664de9814214626f2c0590175369e19c8da69bc70c2416b4ddb88ae376609889189ba7178c8a44dc1861210326d3c22506b13696112860a923324642c74da188ae3a926cdc5711b33115c2c44d938b5e1c626c8c6330ca1363638686329b1311dc7034d8380ca231a445c065111535ee0958f7c9aef067c81e4d6d8256162a2afc55f01bd35a62a386be9a9307ac2054d47888645ba6a0c43f0a1134de2ba8b5c9a6316a42c54d2d82623df22ddc5bb0cbd34ae38886329a4f16bc5af4d258b5a16c458e4d1d8b5a16c458f4d198b562e22689c3951a2304840db4d0f998a1c6a686c5e106e1342e2b9858e9a131784681c3390f01340607a8ffe99fb15c471e4cfb980a066a67bc4430b1d33d6248861699e711547c54ce58c6618ec7b94ce389a23dca670c15d0b4d337e2ad853899b704c489e4cd98262162a126c479049a184266bc98102622dba66ac4790a713346112835e999f1b648944ccb82620d7a424c0651091331e22a9074998702340ca4cc18c9a1fca65fc32505b924a62c589198db60d6a48bc4551091243e077918c8e77039439d477981de1de2061c1e701851ee607787b88273013409c44c581e21312485c0ef2335235e047918091ab114c8b148d381de418a464c2eb19e923061708d0c906b025c41a47718cfe1dc2458c0471b4120f6035883c915703a474f489f8212420a448c0451985109e0748426910303c47e44851807a3e5a2d2c0450b490e6607e8398908701a47c947f581c61fd241fc34507ad20de33d8e38906705248b646818cd23d52243c2fd1dad071e2438679038e19ec48c88510cfe210c1168680903f01641284681811e024c16188428ccb185439945bb8dae174a243c1c710a2023c0498665125216ec3408487122d199642881c7103e1992412c30101bd207e04a80930c7223ec408c5e70cbd199641286650a161a3404a80930cbe179c66046658d121a146cd89188b7724a4342883e838f21442dd88370122025440f8825011e145c2a388910bba07ac10181c7102116ee4288825103e19ec04780950a32145c2a3854d0b761992400c22d22d1199610485dd1102171445545bb812a023c41285170a8e1464221867f0122024c2dd85dd0b3e165c7e188011aee19946b7481f906e024404a881f0cfe1744487481f903e024404a8e730ba220ca44dc22d0c0d207e41b889f0cfe19ec0478093103e121c44d4891906e2244412488188ae2202448ccbf0b8a2302440c095011e171465e88b88b7716a44128095011e16e42dd8cbd119236b4458487b82560d7a41bc825106e02540498d9b0cbe1b5c43d8f63121521ee3448f63106520de04a80930cba0254047809305821ad428b4825812a023c04988370cf61a24340868711aa235c412865d22c2197c34788fb0db21c4439782c107c20c3444890e710f520de663808f0126234c34586830cfa20dc48c891705820c3444d8091012a024c32e91610cbe1a3c47d86d90e221cbc1e683f51101331e74c8ccb0cfe1a2c6634ccb904a19f46654ccd86960e4a665cd9b107d331e6cd88d490f70fd443d4cc18c6e23ea65fc095011e32f62a6851690a3214404880950ba615d44264cbb87ea1cba65cc3f7230504e62c38138996f1f3c0018011199132d67eb9098996300fc39b4caf868a0f62653c423093d30166ff819c96eb03f405f4aad856e3fe23f9c3010cd61ac2399c7f30e65241610a8b7491cb115c83a48df96d6115c5a84803807a200a449c1291f8120d603780f7010120ae10782ef04ad1e4607b8790904f1bcc21a881b8bf600e2403c61d0951087610e8f4a9007038c7644801839a3ae23d1c67d0bfa1404337479b807e40fa3b8c2a105ad1c8602d80b886e30ce436e40a78c2a4642032c37100ca029c2578721097601c425c8e19096a383c67b8c050e4d1c86038806f095e))))) (q (q (q (ReplayFast.packedGroup 6 0x178c44d8a12930b41342ab492f93b208b451b49178b121154502491193a228ac595822d198d22668b889a89097171c7d1483188aa2c1a059c457016520661ff86a90e5d20466f88a6e8d033c1c579402b80561a0436f870b0e4e1a3440c883f0e161c4437e884b102239548d484550c9a2c1a408cb4316d613dc7ac819f1021206638586df1de62d946cd8b768d0300ac34088311032270c72a89b490331a040158831107e212c2f1881906ae226472a91f51187477c7714899907e2d845a191e51eb23b9c537484b96da36645a948198d0200ac418883f1096395450786fb1031212e41f8a1916861bec79191aa90631bd48d5819f1062173c2b98d36906320c42b985751c822d02418c6f51033477c8d546818056471c5b291e916ed16366f385dc8167115457e402b8a1600ac36f870b1de620fc05942c38bc60dc2059c50b0dbe20c4779402b805602cc161858c8c7726cc0fe85c38ab642d22c6c83f23be0f6474383dd1f321576014904e85871bd481f8fff2356482437985df1136477c2b98e62816700ac0598b6513a22ddc11685710b163a640fe812b1dba0b0c0ee40b39ffe40fc37a8ea324121bcc2ef89cf1bea264c4dc90b1138900ae7ff903f0b861634059802b04060fd420e83d70e5e087417a8681055a00a401b821720b647542c08509015a2264392853481671b7c38587111cb628d44c58a331cda28da015c5c30b1a00ac50c898b107e27dc8d4858b088611540958a090aba28dc18691df07b23c0c0eb402b9ffe40fc37a91ab033e482444c83ff005626244c2881922de18ec6b5402b8dea40fc7ff91ab241222641ff83e10de6067c8eb802b0166288c50b85752352174c31dc44309de481a015c0290056212c300863b122e46a2059c6f5207e230c0598d0513ea39b44f940b38bf6402c0598de71a82077402f92068b1b163410183f50762106a2c6c58d0e1620fc418d1df106120fe2b98e5e90631cac1ec458d8df6396c7ff903f23564824418889907c216344508845125e10222c6c6fb207e3ffc8d5920911320ffc8f686f3033e396c461900b04360da40958d41240e2444221883f138616344e54911a0f22dba461c435087e481a41fc6f321c617ec1eb83e11a0a2bd47368af290631bec3798e5b107e363c014802b055a18041eb83e10c76019446188211a0a222a2e1cfff207e20c45158a1b14261bd48eb870b0ae228a49048911130e27c4186918d0b12103c2a3845503d617742e189fe9063142c7ff903f0df63bcc418920912230fd444ccf3f0e5d20c628586fb1de6396c69e802901ba20c444c8911055a4772779c70b0e222e5c8f789d1172a39b634891f09a7b40fc7ff86fb1cb634f49048d8f172e2d945bb85710b1604ac73683689b1f1bec379903f107e3bcc8ea86fb02a607342ee85c31a82363c90352098dd216040158435087a481c7a1c3ff1e860f5a903d1d50a6602b406f51d58ac6037a69ec6fb07b246ac1f0870b1a7a2baa536c6f123a9285673b8a82937f28545368df1137d48161169074a40707ec711481b8bf2206a900c4690b391e8609587a0a3b308b41af835902561b648ec859c8f43110c2cf415782ae1e828ffc237048a00e22aec6830aba47f629891fb89de1732711c3bd1c4547e6380870314e547de82685529d6f3adc51a51f5941e47ce6f88a62a3e3446435c82b7239947be5cc8e5b169947b60a9824506d1196e147868f0cb547ae11690750b0e0d7a88dc19f223547a66cd8b4c9d1b0d2c7468ccc9fff00cc7ff51e7816607728f2c339210d42c619c87092161478e0cf81d6a3c313bc29951df833e173a8eec3d723b70f8468251d9888618228ebc6831b9d437e86f8e869c671bc471951d59b1211a47ea51d3845a47461ac86d90c0d473e1868d0507c23b5c7cf51cd8bc6196a8e5c0370b0120fe1ff8f9f060220fa502ca57135e37c4502513588aa46a2720c4f71afa390489a51c78dea192c8e2c68d0e4d470e19c91c18aea421a8d5ce8707ba00cc8d551b18306436a8d5c0370b02438a698c12b1a6146862b88ade8f431e841b2519b876e36ea8c6c30d23194646388872ea31b1aec204868f07c23e7a8c0c34522f1230e03288c2a2f30edc7805175a1a245b602d81daa26b13dc2e8512b89ee4582893c6911d9d36be0c78dae9d470ff47514f4b87ea3d2a88dc12b03ad43862288f8a9ddb15347a74e35833e3bb2408c5e710221b741478e34a1bb0ef40ce41ad822206b286cd13f149906b60d68fe50e7143460eb81db01f202f2855c5731eb14226010803708fd16ee27b85ba85870a3c04f82c2a10711ac3084a6b8e061bfc5354cd58d0e02cc66a402587b20f6c01283512035420603288af1b5a231a1bbc06f06ed009604c80252031418e7ea83d6a0b700a411182a301bd406e80d900aa07f02640178e86847317d411c86109f53052c7d490ed03b540961238368a03f179c348865aa03b1c0c38089e0a0370374156501987b20f6c04d8fd4a02b026404d83daa0173f5401c8fff83663a1a7eac35106a600e27e4c1f903ba03dc0ca4ec786960ff43898ec707ad2916381870114893d2e1ed83d901361bac7a54f9795ea2bac7b18ad09f270fd420d4f558a1214da7a5c3f51f360f6c7a1c3010e5d3cfe1eb86810de53ce609b8fd503e53cde21885069e63052c797c5bf0b3d) (ReplayFast.packedGroup 6 0xf1e263910c855f130428883c684430abc15582210cdd1d9e01f8766a26f108c259858708bd44d60118502a22717c433850eb8d4619c286ac6630e4d42c6076807aa0930f94204503f8bee2a122d3d13d10ed15e608785790b4d40062a2820f12153fbe277866e9d7701944574e678296399a723c6530d61370e1de819a99930894783448f808243542474a89a39a089414782d6950b19fc6e144c5808a1312464c1e7119122c633c8eba849b1a2c126489f8d0e391a448c0e71161208e268889e8e1f039444843af8e1e0ebc411425580d6095227ac09509e9291e04a9136947b01a47f746c585f61b124cac53b1479253e17491129217185480080a690df078470047fb897e010c03d4329921612e47bc87fb002a0014664431b86520c6c06f486d87ea10741948f4a8347068c436886e90e71c44357872e90df0f0454541a3929e151c0d1887310de26545428a570ace17145448a47082e0c2435f4a85a29e2a2c6c98a76948f40640818cfa932b453c545894f207e26542b38a57148e18e453b8a57150a12ac2488f14948f16bc53b4995a29e2a2c523903f129e151c5448f4f132a068c53b8cfb0206023452b856d0b5e1a2c63d8726a07f16a46d68a76929f068c53b894f0bba171c6d68a8a94ff017c23f4a6182d20d241b2494f834621c62d485dc8347068c545886d9d8a29da0d1c1a30412291a278c72f06023d0c1ed830f824e06da0d1ca7714fe15d481f8a8903fa253c0f5887110da473c6e789950b9e1734345840b081e06940d18a6105ca0fcc18784f1209140fe81f81eb10e621bc858872f07c2437c2058a46a1bf082c80c50b190e621bc854c2071bd5421e2de8598a07f1c2c6fc8a8aa0730c34206501b85f6421280cc3f901bd402e1fc872f05f640e27ffc20b08393f2633884870c653ea604b809d0a6d3c8e0b383969e3703dc05e4ef39de62b72316c62d0de53c0e01c81b320310c7616d82dd063a0aca779cacb0b562b9a751c6a51d461b3a55fc291057d18ee31d85ad0b622afa773c2b708113afe236857d0b393aee35086709d6f026404d83dc9cb3027472c4ea385ea0bec3384e9985ea0aaa455c0491155398e1a283649cbf0a4481e4e59886200e2720c50f1fd9380608781629a4b34944c54d8f8cae0a5221ec43d0a0536260e781d1033935fe41f8e5916c9350638a8cb70de534f619d90e69a6f32dc1c94d2593ce0a4451a4141828200e267ac347069200e265bc34d196d331e02d90ea996f0d3c01c41439ea600e40a1859894f33f040ed4a6d816e14d2509c14906d528167a68aa693eb2ac47a68a8093e701b465b49f1823a047c37949df82360762061c2150185273e2a686be9383379c06f80ab14f126fe33f8726937b080c488c3f5054742a420e402b804a16a4151802a9093288c2d78a0685470d2c81f8edd07fa460c18088488057009415185a912221be4393814b03fa00ac2cf4911a30207f42e18811104224442d885ad149e37c44fe4911922216bc6fa8a10922326244fd4845a27e2992305c2250886182a410c8210b6216b44d34821936e16bc4d248119a4a2c442d78b5c8c772af42d78ad28abb15742d885ad162d15765ab85af16150a8e4de80250b5215744108845108e18ec1518a6d0de2165a31dc9c3139616ac31d455d937a00944108eb70b5226fc4dc855b102215743728727122214b441f81fd23be07622aec5a9137e26e42ad856310221574488819f107e173a2aec3d91d0e15741ee49bf85461bc47dd85971b06110c536892d240a2162410c0250b5246b2151c821054526f637d8727004a16a40fe85dd0a5a05240ee49b98b52055a42fcf9103ad1b0615e8802805714a42ee402993aa08b4519402580561be439389bd004a26e401486f10dd60d442cc88190e5e0ab4360885f07b500a637c8727137200a43748dd680530f5c81f88190e5e0ab436080290b1926e637c8e5b13721bc41e88fa90b2d26e61ff86f90e4e40fc75f89b90b3226fc0e685dd1cae46ec6bf49bf8e56437a4dccebf07fa3ffc0b486f91cb6164c0fe81951f923c6c0ee415783fa1772012c9bd00561be4393868d02ae0a8c37885990b2e36242348529004a217e0e685dc854740fc1eb884905460c0439786e90b2e3624234901a909326e44df415780561be4393868d137a055c41086f11bad20861ff83fd207e26fc0148e87109207342cf846f104121262ee855b10432124032885f1be220824dfd1d50b1926f62de802a82af00ac1a28156937300a4156491787fa38b2015c71f0055226e8ff8362913315cc8d0402b8056226448b889a9063115c41849938b8a395a48bc6e51cb60d2c1a28811122e3a642b989931b3226d24c9d1a908ae47ca48bca0f1caa28aa44dc02b11321b9444d91c49023270c4088a1891370d2c1a2833711363aec44d8e011d3207f42e18df51379226e5158a35144a278c41f85e3210d22668e3889906960d1432789bf1136245c4e7489b86960d1444d49178ae6245a44dca210ae2245a44cc89b06960d1419b864f1132264c4dc89bd8ae6178c8d48455134e47944c649b9a2e2260a4c9cdf50ae6178c89a89fd210e277244cc8991bea45c44ff489b8dca396c1a58345066e178c44d89c1136e263c384864f0c7a26944de89878d2233d244dc5e3130e226c50891c113bd26266f88a4c930f)) (q (ReplayFast.packedGroup 6 0x45637b86f9194e127c5df8421090500ee37b86f50df200ec003803f008a01340258bbf17522ecc328847d21e23a3c136827d0c2614ac5e08bc3176a2ee45e2854105c612dc85c84a0822702342d48e7b025606540ce83ab21f2145413a8281050e16d42ee84af01fa134426e8115009a044a08acbbf184631246328c8b01d60b8c3328cb1192637ec63f41138b0e16cc5e08c2518ce30e4625807f01d60b8c10781a70e821d0c3b38fe10f1e005408a8113216e207423145b38b0e03f43b9807f17622ed45d98bb9041e242c0788bc91bf62ef40f1840703e216cc3f6878c8ee71d1c3e185b28b6b023409585a91cf6067428a8287050209d431f83ab032a43e42578321179a301c07e84dd0ee630946118c1d18362ec460c8587009a03b4171820f1216069c03f8c2d0e8e37ec3e18c210b6a0dd438d477381fa06f487c8071095e1b8437286e3037e2f3c2858521088230243b9812120b600e401d8c0d00fe2efc5e18bc11816131c3e587c0981b1d043a187cb0f1e302c64584c71919302e2c3913708be109464a4c0998222ebc609804d226e374403f4bcf81fa1c945ba80bb056a0b5c01d8f911822302c604820f179e01fc5d74bcf8e821d243e587b3179e131c60a87f31216305a603ce7b10e12f3e6338c131ff23d94640490f8a1614944878bb9178a2f0c5e08ce90a7a3db4263490f807e01fc3a087cb179e131c64b853b121d2f3e64a8c9b0a7a243a5e6c5a909a217724b3d1f50a6124de29284848e7b14ac67f4515895e023473d812b0b5206741d5873d007e01fc3a387c30e861d3c3a087cb0a2a07740ca8281050e24dc7c88bce928330942638c26926f1c9416e803f095e1bdc37c86fb179a161c2da894112ce200449b4bcd979a30340718c06981b12bc5ea8bd90996131c5eb4c07814a431c6034bcd895e30ec61b84c709962f32603c4af18ca31a426e84cb098e143c64b473d8256077437b86f50e4a1bec5d88ba90c7e0a0414381c517660b745dc873d057a3efc49d4bcd97ae30e48638c668a2b13bc73d812b011a16a40ce83ab032a3e44257803f00fe1d0c7e9874f1cf604ac04685a9033a2f3c5e681111bc217742a38c0701c614540524c0789ba2f525e6cc07179a0a04143870f18120af4606522b8dee1bd437d8a2f026225ea914c7cb098e31da75dc1e91c011fee07787fa9cf707f431f92571f7e1bd437d92648643388c32683209c47082471148cf8dea1be437d8b15141222ce098895e86430c8493086f70dbe3aec39786a31bd648a489888f9119e39ec45952298dea1be44088b888643498437b86f90e4a48ac1d58ebb0c72498c19082ff06060c1c25586cf188a31f463a856108fa48a2931c6f70dc21be4392904f01be43ac89888f911c6233c6e988fea457498c75d922aa4c71b9406d8eb7080548ae93085a902561c94915808124c61b3c14382890331498e2ec9262a4574984040922b0c7212ac934522b81021b843928edb209e0c8433886cf0ac248aa934d2610b521be493492671612161c6468c8b18e6131c14582870faa2efc632874b0f3549a637b86f90e4a11f42b085350bba1b3c02d81fd064e02e2933d267191631cc25d828b177d499e25984c118ea0a2c5e05265944a1bd437c8b61026225ca931c1950516065a914cc55245231ca930c5a924bf15ac92c525d8dee1be4874525b8ad2496610385dca4af1be437d896f143e04c45ad5255809a44da929c67f24a317dc338524f8bee1aac338524d823606da6f1c3e31e9a10241478de2a4970f8c2044a8986122a22924c2911e8d491e1fb8d94a48b0fd420c48638d1e218a921c0ed20d5490602b80c0a47f1aac65c523d88ea165a413ccb7104d33a607680f101ea33a27fec40705ca3ff2838d07120d508161fb9183082e08146f5523b8b7a167a79cc10f03c23ce278dc0511e3548c602c8e949c37017c2cb48b18bee22c26b8d2311c3635c22f2c2bd002e00243ca874f0e7e224411985e5089a181291cc0571d2948de1cf81a0a46b158429846a18d4232ca919c09b0602334a918c1c51ae148be177825a8ccb151433251b38086109428891b3245b038c03d4db983c603cc3b14db386020aca5e7cbcf180e07145e64bcf838606fc5e74d799abe36e40e08db29217151421184b3121535c66bc81bf1ae148ae283803502d148a62598423042a15144854e1b8386386a913c921108e08b442c52258f121ec2911c33b06b948860188480a43f00f40514117822e058a291d0e3055507de29181f6a43b256c6d6895ea437438c7775071a0e20c4290cc2ef0fe1485e2d085b2a42b10a42a0849ca4271c0c908c701149d483e2de819d032a16641d38b48a41b007c906436184220adc1b0520d806a1202905c09305c20adc7e352098c26083c85b52078f921d5a902c67f1b9d47d621b90daa3e71f4c24e80118022005c7e651ef896e154a889c67b222538861de8e20a3db05441b54f4581da3d1403d50bd80c242f412851e98a7615528eec06104a146ee67a8039027a0d921cac3a10e260d0c8dd83f7072a05ac20d51d78e321b4430351c79ea6165a8e2c28f1d2d4706115902ea3770e747d651ab873a0682544c5e31512181a853c0f5214d46860e881b6a0ef019c83b47b581ea0c4c2aa87e70f69465629e85a12329460604d82fd01bd131e2a084290935) (q (ReplayFast.packedGroup 6 0xb8415b90711b0a0a4a935c4af01c2358c081906d194949a66ac82691aa109fe13f8d50a4cb01bc08080dea45f078c17287f09faf024c1759008810b021469b922f1caf05d46ac4d3782fa3562042c17b0109022e7eb825a810b05cc0428e571ac502160bc80710a7a14ec29f8d5f1ac2359c04e843723ea1e9c04587150c5e021469b522f833a0e149178d52a4c74194930c53d0a7614fc6af8d611ace497630e91f4a45f32941b680c91aca2f2c0ce838706fa0e046ad8e571ac614f42618d5f20da46c43a08613245d395e0b38e57020618aa72bc07106da35945e58e57194a06741c2838706fa354c92e8d5f0306338a917cfe1245d497606480d1097615042a28d611ace027406f83011aaa085492bc2571fae41b2045c09d0a7a14fc6af8d67086e3dcc0458080a45335641c28d52a02310d480851ff82ee35928f4c2b71aa94626077807aa2ab12e425b8ca5031a35928a2c3010cd61fcc2838037112a0ab289bc2b7062544761c28d58a22f0dfc6ac4cf1812633c2882cd551eca3532721c25b1fe23f840018e42a1ff42e482d50f98c2a15148039027093a005c05350b981ea0bc425c8664a117147479b505b994a09fe13f8d58a0a71fac3f240c78006003c063504da116352a740ce811ab140b61348d58a007355c17380f5097219947b6cd531e7709d46ac4e8f9ab23a360bc817d194a12ec6b24e819d0205d46a74e8183be3e446a64e7b814e357a72fc28b1ab1395e0bc8d589c5f18542118545094537ee05581dc9a8b1c4c1fe872f0d463a3269acd451a6a12e479d4d45896212d46a24ddd9ae245126e8c0eb03e136565dc84071779362e56e8957026227da6bccd791bba14446b14d798a2614346b04cb581de441465a4d7582fa2eea6b7c8df1739345e0e98cee9a0f038c87f4cef80ae056a49bc05b0dee1be449b4ced8a1a32d432b87df0fb213f2674c05f02b524de2188936996b14348f44cad81de130c8828558995741342aa4ca980b649721aac43d0a060d543794ca1824e06d2649d1ff06cd323601b848298df179c896499383fa264a315c19d0c560652634c1a51cbd30ee0a4913a982f1a1c60b48838522220a616c0970136445a441c09d012e026c04c80a11b1635bc27b81a51105309e2dc8e56982f11d47d444718b7211c260ac67f1c15304e5d791549823027404d9188981b025c04d911c981735d46bc49bb9376302c65482b71959302e15c82bb19dd2f361de8bcc98130fd4191880a980f036c405840297b3026c04c8e2e979f16542414bcda02a36544054baf8136026474049bb995633b415e8d0686ab00dc01a835492cb08fc509494188ea345c44f490f81360274253490b85421dc4470c2db11bb03ec05d423b8bea08ec44f412d867e04b41ad48d38c7e1e9a40ec6f70dc21b7c37a865104e218ca3fad0530fe91e6e3cd8a188fdb12e461c479b88ae283a2d9c0ef01da31aa250c6d906b1118e8b386048893148407e856c864303d4188403b80760ef42d4812b02260456104819c82270ef41048289083d00ee01d81130106045492e86f90dee120c218828b08420c8437a8651050609dc1448613186631146308c7518ee083c1718541216e400c251411580760a2c37a8113064200ec08a86f70ca20a0c13b82891866184c639804b0dee1be439286fb0b0e2d644708a1111ba114c2248229045a31146308b41136e0b8c16e80b7216e25943ca812d0e69045601d8115051631ca08ac1130df2161c584403b822604542d9846306421bdc37a84a10076130432886230c3a0a0414386131892324c61b8c6523263f5c3cd403b822a0c84089803b00fe1d1c3e187411fc212842d984630dee1bd432886230c3a0a0414386130fda40b462447ed8dea1be43c690b704b6083c61b8587227e2c523c6c2f105c631ba250c113022a16cc231832100761bdc37a926700fe1d043e58fe10ca209d414082870c2612846258c3918ce1d9e10785b585c642da250cca70942127c62480d1002e42da231c321007616d42ec86f90dee11f4295850b08861d9c25d910d08c630945eb87430e9e16923b3c6f90dee11f4295851d0a1601fc3a087430f961d3c88687670b4a25023b3cbd7098e2f622dac5b5098621c437c86fb161227f40fe813112b516d6190803b088616d423187430e9e1d0437c86f708fa142c64b84bb05020a1c3b38c3d18d6243c4488bda8b6b1be437b847d0e4a497402d87a70a6916ce08a8321022600ec2d985b488c71bdc37c807f2132130c25d80e3192e322c2318bd68ecf3f843e586f70dea194430988d30942127c0688545002e42dc2ec8ca10c3e313a2dac6f70dea1be4639865108fa184c2da8c750976234c03f8c790e82147491445b58c26497430e862300b6018463e8c4517a630cc8c980e3196916ce08a81130df2161c2608b08822b044c28a811517762efc2c38bb306421bdc37a86510c2600ec37c8725075609d41438bb5177201ac171820f216e1e543a785b3097a2f142da8ba905ba0af44488453137516d607e856d0a422f0c04a84250e6a043c0888bad1f222eba2d9c6f91611045628a8bb30642044c37b86f50ca2184c37c847d0a162eec13a8287176a2ee4171820f216e1e543ce874f0faa22445d4805b022a43c45e0451585022eea08ac6f70df2045425984b7177e2f14231c52b08f9) (ReplayFast.packedGroup 6 0x7840f28d4f1a9a104c7b28d5511d63f843a087b0862b00d401680c31a9604941b98d5b0c5a18c430983151cbe32941b0836d1ab2141c6ab84110ffa358c9478cf11aaa3d946a680910cd21d62283ce5f194a0c5431886130c5a00d49408f73095e031c3ac436185f20bfc6ab8d55250233c218ac31524c2358a18ac03519c505860618d4b004e00b471481091ab6424c1b98d52824b00d47b984af02c23de43a38e5f194a0c546a981251aae4a048364125824a0bdc1bf8360862b397c65281611ef21d1c3bb8fd1095e18b418a85071aae03240924507895e18b412cc25900f50c568588259800e095a0b0c0c31a96141c6ad8161019e07946a6812702520c546a9825909a2358a12cc1251aae18b401a8bcb21b6184c12c825b1ace1e7435a87bf0d3d0c56181831482c3030c6a5810d02c1141e0618d4b021a07a40b043f1818e3fc2092c0c31a9601a4316803507e20bdc17c82f51aa6356c6aa81e901260494804928f0a0d0fc60618d4b0c5a043401a8027005a2f2c06f926501c204146528d4f03c2058451e8f790122000c3a38d4d00f6049c09483ef895e3dda18ac02d004e037c0618d4b006a2f2c0f081e51a9e353466e812706290d868108d66862b18a486d4125a04e443c48240c3806a04943cc80c306c2359c17d8d57024235341838d5b060235541e292810c3218b46ac828b194a3a340ba906d1a9e1d0420387b707dd049606183611ace0c146a983011aaa0bec6ab9281060e356c0908d4d024a048c5e5861304b20c546af436181860d846ab82f505ee35546a983f10f2a1ef430988ea8f7b0fc43ca80c306c2355c17b8d5305ea355410a8e7b0c6300d486d43f18242353406183611aae0be46ad82f51aaa0f1417b8d53042a18b401a900f0532194c32b85091ac10d863188d530242353406183031ab60bf46aa83c506c2101c1f84361a5020d84934427fa50218548cc827e8f6341b4334c4af1ee518c601a86310a7e15146b18ce31abd18c6940927b0c3201ac0908d4d012218b480480350c62357c74790f88c63436c7b98613095e1d6230cc0c301b204846a68125024618b401a8027005a03140ef81e71a9e356c0408e5f0606359c6528d530c32357c33284bb23fd18665e586188187049409180351796030c6af86198c32436a283cce31ac50dbe6b0861323e9030e0618d67005a009c06f80e10c62354c0908d4d0c5a18542a285071a9e077c1b7450781c2397c8328375a2aa1994652436f9d1e47ca061c0c303631cb46ad417987023562061c1790abe04846a683e10c62354c092812300662f2c061861304b2357c18a81b11aa90c560f3862d006a08541e28cf111d615043ca8d61201e142432982988363400c334926a818700b401380df02f2157c0908d4d0c62354c0928123006a141c0618d610f621422061c03502f2157c0908d4d03ce18c46a98123024a00b401380df0a0e0c543de8fe507c204340198bcb0186400c6aa8729078a232437981b106ea0dbc2ef90ba818701ac5e586530e521bcc33480c28f6301ac329866b0187030c6aa4799a1b6357a283cbcb21b6357c29e8d630a0e15046b04507a4da15943518506862b05e42af81211a9a079c3188d5300d6024409281230c5a2f2c3af83150a7a14ec6af8d6104b247d218ac035024604940bc8747024235340f380910c5a18c46a9806b0abe1d7c016802701be1ec43cc83e100662f2c6b19065215e353c6ab8407062a1acc88b8d5f0a823584936861311d635543359002a4db1ac4333c66724d71ca437951179796096493584a88abf009c016855e82f3009c01681790abf038406f41799ace157c88b803521b6357c6ac86311aa6185403581211a9a024431681e72012408c80381791d1a4a3465251178a8a150c936455f8e22184c6b381211a9a079c1f086311aa601ac09281230c5a00cc5e586f30bee400c6aa8215078a445c14c86571ac233c401a8027005a14fc2a285071ac6357c2af8f72a22f0244316900f20b215142a18d5f1f063582801c3d9056518c688e8125024600cc5e582672006357c314c6290c621bca801c273005a009c06f80e117960494091803304ce189c6b3854500da04846a680910c5a400c9398fe6a00700b401380df03be353c8329085200518b616f862d1ace00cc93891170c3e099a88bd27124ee355c1729116a04300d493a462da04249c2313c6270c5949c66a982ef1ab60bc43ddc72d1acd0fc672b8d4e86ff14fc2a285431ac6357c6b0809d0ff909a66a781e106da038406a8d5700ee042c6ac837f1ab649c420383f10f76408c1349278a52b03ac03d4d8f85da363a949cfd112094a463f38552a51f03bc93d528d80f6002424e444f8962113a945c37310554a2635b8880a50f09f46a85285a1c60aca941d1c91ab54a06076927aa4ff359468f8d5ea22f445c6ad527d994e357293dce5f194909ce1398ca4a0430b9c8105279a0d6354293bc26f1ab149d631790daa4e70104934527185ca355c0849092a4df0eac6ac51a58a7643fe21284fca04309c46ab427384e635627bfcd5704bb0a1c6ac400d83d201a41b9800d20124084813801304b90036006800f23492e1e35a80f505be0c0c17f8d531aaa43fc6a888eb1efe44da3bac2df05ee0be46a98d5b042a0dcc12e8775170d340635a8d00a4db35848fa8d5e9b0b)))) (q (q (ReplayFast.packedGroup 6 0x6c46af802d1ace150c6b084a389a21e9a016cf7f1e76354c17192811cbe32941ba82691ab606c46af8075005a0202249c61d09550dd6006808502d10d862ec8d4e862b18541b041b18362358c18a83618252359a18ace5f194a3dfc79d8d530362358c17192810cca12ec28342fd8c323f320d8cf7f1e76354c1718e5f194a4a0485c84b90a7a359c39986130362355404d830101be01c46a584a3062a02544028cc11ac106c679d8d531cbe32947bf90b91ace0bf40d8431580ce0c5217ecf3b1aa60854049853d1cbe329425c8f7f05c64a0403382fd062b1fc418a42fd9cbe329425c8f7f1e76354c171928105fa495a18ac74120d90bf60f48d4b06da3a0217bc2e1226d0b1e2a384bf1af232d421291890d221d043eb84fc84ff0b9c80441b5836a353213cc53d096243ea12ed2771aae436c2178d5d008610dc6b090551aca130c947807b196a1ad46b3830504b909ce9408e7884d3352c0f4904c84bb1d2c3f387410fae14ec6d58d5d20d2010c65a8425214e13f43598e471acd09662f8861082cb3f843a0906a825309746ab8d590252353c940868f0a8e0a2c1408ca51aa241ac3a487b3251206c20b0d08d1a99030e0f180c28253176c6b2810725021b0c0b082591aaa1d0481581651aa60c1409442599cbe329483684c1097635740928d5e82cb3f844758f750c2605d46a583731ab60c1c20986b10ca6253a0b0ce5f194a041c361809b060248cc76d807500ca352c6af818f1aca1684836909f098e35843f9866b0c26422c93e412980e6187c8c0826d0d6235546a886531fb10496217849281933f046a640c3880e07d2008cca5002206c406480cf00e647246a94011805a0044053c2fb215d00b6018809d1ac215046af861d09a212a2008cd4f194a355c00880df005a354c39682691ab6101c65280c901a240b46a8861f20e21e7c8f4402d8ff206c2008c305060e354c3fc8d5a801b2f2c01a81251abe029c6a68127025200342a285411ace35843338508801b029c6a680c31a9618b40868027005a096400680111ace0c5406f81611ac641948608d4f091a355a0b0c00d0022359c18a855f04b2030c6a5862d021a05846a781e11fe505860928d5f22aa00446b38e5f194a030c6a5862d00d20964006855f062a128c3e74011801a009c0538d4d02c2355c8608d63024a357c1398d530c2a157c12c80c31a9618b400881e11a9e397c1ba4161824a357c1398d530c2a00342af82590186352c3168027005a00440f08d4f1cbe334c65290b91ac5003612c82731aa604946af80c31a9618b40b082791ace18540068d5b05f20bfc6ab8d55170e23ac6b1879d0faa434c717836082c309641398d53024a357c0618d4b021a031494792811ac6355c0b082fb05ea05946b38d550eee1854949427984b209cc6a980c31a9618b408683070602356c6aa81e906e6428212cc1251abe030c6a585a11aca09e40928d5f0186352c2d08d6504b207842eb8d4e84b3096418a827f1acd09660618d4b05ee0db412c8d5b024a357c034862d2012408c17e82731aa6029c6a680c31a9601a4316803319e23f346aa820f07a63cf47b28d51058e0ad42028fc71aad0bf6248906d24f50bde12c8d5b05ee1eea12cc1251abe030c6a582731aa601a4316837305ee359c18a90092046409c17e84911056096482d8d5085fb18b41398ff11aa50bde1398d53024a357c31686151fe209fe0928d5f04e6354c30a868f006a024c04a88fb1aaa3584284866d1a5509ce13982fd1aaa024c31682f71aae4a040618d4b00d20c0c6ad81e90fe21e0c13f8d4f080e07a40fa427f8186352c0928d5f04fe16842eb8d6484ff09cc17b8d572502030c6a583031ab607a417e8d55012618b413f44a383d206c2139c273024a357c0618d4b0946157c316810d006618c431481e91ab6029c6a68129024e00cc5e5872b0de6186c93782668c6304946af84b9006a02540018d6100f6140c3a5850b252118a60348a3d0ec6419c1b687d50012099c30987f68947157c0928d5f0186352c013802d1ac6334c6a780df03c2040c65284a30b42141e2ea8d64894704946af80c31a9618b40868ff313e6025425a83619ac2093c6ae4315806a024c04a8d551ac219ac284427f821a3fca008c7d30022128a053c27f014e359c79d8d530186352c0f28091024a357c316810d004e00b417d855f01be04246b1853d147a0dcc0d8427f8186352c79d8d5304fe0dcc18a427f9aae09fc18acd5b014e1eea13fc27f25023cec6a98315024a357c0618d4b004e00b429e80df1ac6040c8328ca50ff2353a13fd281014e359c79d8d530186352c0928d5f006a0c1c6ad8373062a15046b086ad0a11029e79d8d530186352c0f281251abe18b430a8545014e09fc6ab92810a0e0dcc1b08d5a84ff029c0928d5f1e76354c30a80c31a960bd417c8d551ab61dd41b985a10a0e359413cd28f0baa358a053c55f024a357c2a28f3b1aa6030c6a581e5012201a431687611fa209e46ab827f014e329430cc0071fcd09e60618d4b1e76354c6ac81251abe15140f2862d012201a43b08fd10c2a09e48c98d508a0f04946af85450186352c0f2862d01223cec6a986151fe10c560618d4b01220794086862d1479049631881250c46354a092ce5f194a18c4309812506da030c6a5803506e60c546ad8d59018a) (ReplayFast.packedGroup 6 0x95c47984c1097a34e2479cf33098634ba12bc2571e6923c68dc8f1291d71a2c544459b8e361b4436a860506b6110c095859a91931b6c1e5469986161a6435c482b861235a2407c3a50c3d201619681ff083d1ff637b91468ff30fdc20c47b18f6228d43fbc3c1229d1f4e0fe81d68f9f2d246ff85988f7f3c6471b47bd8b7a375a3ddc7131dc60d2c1fe8d128f633b1451047a58ae643dc88d85ce8f331bdc8d747778802460a12bc2571e811cd60308c8d04a1179623e848300b614d2118c20f00d60af4023808f0f2a17943a7873f0e6a431c09682308eeb028416247638d5632cc33b867f090d1d6602f8bce8e673a741e28ea88e470a34363c30304cd1a9e1da86a586c61bac391466d8bc24522334c3f50c3d096633d82588ccf14f42aa46319396193c4d3462f8092117c90380a48c5b138c23e43298a7a0ca2314c1e103e5187e20d841920361cba03ac54300e9186e0c18f728c330c0c201455f940227e422b89fa89ff12d427f450783b2015c0eb44ff8f4a131a251c291203d104e1db81510b321bc42be857f19250fc61dc8efe870f03e41c2c05701750e061d18fac86ff3a2c1b4437d8cea461c16d42b1806e0aac15883010f450dd61e9889286df19fc15082da862b1a8c39742fd8d4a037a163ccf506d109be1a183a1029a0d9a134c70104d209bc50d870314e21bf439786ff16e60ff41fb8adf04c609fc1cf88f511e2100406f8089040e18dc5b889c506860e5c0dd80e107c223cc36986d1058e0bf40a88b571a0a162c132864d0ab90bf60ce8db11b9a36fc6db85d503be0bc47f8853f1b910b1e1cf812b22b2392a137c2690e021c0c53886fd0e5e23d4478840101be0ff41038089075633140958193033a06ec2de8b570262075c4b5426984d21a9c137826484ff08fc91b42738d160b72137c68f223e1abc38088f111ea037c38f85a924b109a638086ff16e50976290850484af34d425f8d3a84ab17dc2f8865084a71a14345856c83f3497c06f41b58d1218420d8c769026d069e2d68d9a82f3217c0c941618cfe0a8433a41298a6214dc07e80b8820b1a2c53640cb82364682064c0f104fd031e0e28ffc810b0bec363833480eb109482e402d80b63962008c521017d003e33e8cb2801b149487640079eda356400382e3050e355a003c007001a498c0068e5f00ea001c085800f1ac200b41ba400f801e352c72f8543002101d600680cf001e352c00380e101b2397c652810906fe358c6b380751aa61cb49414075805a357c72f8ca50a7e359c317825c805b003c6a580071cbe14f42a28d6320ca00460088d66801b3db4016800f1a96001c07080d91cbe329400680c71aa2083c06487410e8e40ac7f0878904ae0db46ac80751aae36146aa8085080a104c6a781e11ba23fa40de809102c1021672f8ca5018e3544107800701c2036401680c90e823f8412b836d205601d46ab8d851aaa42dc0078d4b010a3d9412a81e51a9903260638d511cbe3294020800701c24262063c2811ab102160078d4b000e038472f8ca5012602440658d551a9a203c7ed4075805a003c6a5800701c2397c65281051a9e07847ed8d5906da104403a80930122441203ac00f1a96001c0828d4f03c204246b180e11cbe329403387f11fce1d04021906d2202357425c927e805b003c6ad800701c2397c6528f3b04d2354a007c00d02d248a403a8d57005a357c0068169010a0db400380e11cbe3294033825305c6031c30a83151ace358c08584b903f205d483682730e823f8412b800f0e5a1c4c8048d5b199a079c0da40c780ea355c1718e5f194a00b46af800d02d2021400380e11d1e1cca03ac00d02d201d40bc8d5a80eb001c006816906da038472f8ca500ea354c17781a7250d01d6006911d02d100b669b800d02d202141b6800701c2397c6528bcb005a358c83281091a9e06746ab838507020e1c1be8d531ab646c417181e30c26390a016cd65001a05a4042836d000e038472f8ca51796130c0168d57020a353c0ce826f07020e1c1be8d531ab646c417781e30c260fc2016ce5f0a8e001c1848e570215001e0d88d5f1efe3cec6a980c7000e352c0f48d5b03ca353404c80750102359c0648d630d6a413c6aa82e3250204a43a487b3226e35641408d50800f03246b1802d0362357c03a8f7f1e76354c1718e5f194a00340b4836d02521d047f08f7504ae096c6aa80070c26026c8fa8dab01be35846ae8301058e359a094c0c91ac606c46af8e5f194a3dfc94087fb20da3574257910c818f03246b1802d0362357c7bf8f3b1aa60b8c72f8ca5250204a46ae8043097e41dc063809506dd04a601681b11abe3dfc79d8d5305c6397c652928100ce10bc0949009012a358417e8613018e0d8625787a685fb06c46d58d5e825306c46af8f731cbe32947bf84af04e5032609485070362357c2af84a31ac2359c0d88d5f00ea141c17e8361209e355432b8f3b1aa608540168f7f05c6003447587950f3a403c3ec87bf05321a6c1e186b30ada142c27f81a901910bf62518d61012a0bf40d88d5f0a0e157e30984aa85fb00b47bf8f3b1aa60b8c72f8ca52502019c17e43619ab6078c1b04507836213446af44a383620dd62518d5e805b0dd40168d6286eb3dfc79d8d5305c64a0472f8ca506ea09a46ad81b11abe01d429f853b1ace358404e8080805b)) (q (ReplayFast.packedGroup 6 0x89411683bf06d627e22e5caff1d9e3c1c3478225045a19dc74789f880fb390c90289871c86194c4258e8d152e2c4c4d28e93157a006c58788ad0e163c1c112822d077e27ec1b1839d066e0d1c30f8a4d07c21b1c38383cb00fa172c7884e939c862c3c186918d22c6144c1628ecf044a08b434789fb0cee3a3e1dc86ef06c53a3622b8e8b9d16458c4d691bd14053a2e8d485a911770ee47b7484b8e16390c54e8b0d13562cc445a884b158522e600d88bb0e160e741da8a531ede187c1a085a907c222e26a5c01b1c6e0cb46a548b98ae6162c09583cb06d6069412290d112b922d6596918d0a9e15242b988b9116a3b3c34c868f1f3e0f8481c907922ee077c7ee4e818a461944721c5f70d5619da6d7cb071f7e2c02291c5231b5e1bd486a8f9e9c7b15c48ce4dc38e3216b457d4daf8a4619446c6c7110d561cba6c1cb0d16662cb467ecd5d1631261e5918b0b124b2c940599162923f2c54443cfbf161d148e17f88870e4a19fc7b38522910f373c39386e1110e19ba476cdc512b520c658a88311665233649e822d12b9231e1fe8dec917b1bcc21dc01b087522ce4598b14916f04f444d48af8d5640fa44dc01b113522a61ff86ad0e5d22862fe850291170ef420b48878d56194243eca990b5a2a5a43bc01b012e33bc01c8f530a3f11a42cb41418036054c0a0406f8bee19fc33b84871b19006e00d806f077e147c03748658bce261a42bc42308bd205621190008eff0ecc104841a80e3067c6d7406f80de01c427385a921010f062ba8f1080e301c41e045a78762452a037c06f0b4d1dee12582dc8b4f360c00d871f0b524112038c3bd003501be00d807100de08242e28dc28a3f171c1e0c01b00e201bc104819a87233f843a090b081bb14f424d406587c63b9c7a6401b80360eac03240738d221ec2032c01b00ca01cc06e83c1118d035e3478ece80e7147c06b807300360f041c8801b076e0f04038806f0b7e0654095913f1179147e039801b0302147c2388f2f0886006c1e0863f227e24948b1891e8a3f035c039801b07820e4689f88ec86ef02dc13940d780360edc039837701ae07f42e2806f00e20654095801b078215c489e8e3d10ad0dde06e851f0035037689f807281af01cc89f807300360f0406b40c5818a01ea06bc81500360edc66d885680e721940398ec510ed01ce1e0801b911622bc039807100de17140cd81eb1152006c721871a8037006c45788a111da16fc1bb812b02a2215c2d3815110ae04ac749401b915e2284445807100de233400d885701ae17146a4819a81af01cc03883e1072221dc1f188871cc632bc0a4877a8037160c45785c506ee04ac45b8cfd115e17141bb801b029201bc038819b1d020f8444580dd01ae21941f1887d0efe32ba740cd49111522de0378071115e17140cd81eb116e222a728c12b1f61233645785c506ae160c00dc07100de006c0cd48bda27a215a457c8a11b06019476288ae803707f400d48b780e622a67288390914b115430248a18c7a191c3258f6f0c9e1bd406e80d700e601bc03288bd116e1784664828d066a18147ad85c1114a2334454489d8d0a4442445c88b113a193c450489d91163efc44e4e7b8bee397e3558d2a913b18fc44e4e5780be45b21eac6f307aa148a334c3f5202a19a212ac71104aa1aac723cf730c65375e2de8dd69c871c0438188649c6f406430f4e2f877a3ee26ebc1511df21bc42cc4dd184da36426e6cb2f21ce26aa6e4c66f0cea0c042914d5587c2187a4f8cd550d6d164e37c89f10b26253a6dbc7911b6311148184dab885e13347b94d858c762b9c2d58adc9af30f5c7e0469f9abe414c29f82e70d6a1a7a6b4c7190da6173c1344d679ea616726b2c4570a352b562ba8ad49ac700d40db4d61951a2bdc1f18ab899bf1a2c66f4d5f8a7e1ad42ac4d5d8b5a3eca32dc3fd1dba196c39741b58be206d2174c089040e042a14ac56b0d9d085610a82e90529356e15090ce9ab3121c7e58392904b026c4124ca187a232826abc0ed00ce0b9c2a28fe69aab143432c4d538b5e16c44db4d5189b21e9a680c53f1a01353e7bd81169a9b024c17090089a97106469dd0df083d0e761fb839d0c3d1c8629a87210a6106d612181b49a7302241464d37880221ca69ac61b0c6534ce91e86ed113d34be2df8ef09a270694660494391223fec4a1459b8e3e16a42cd4cf18d5632ca671c01d2441333604b82d4804f00d4011815a8037006c013806f19c5276e6668786928f276c4a3813114713396030860f21e1338e0ad819899bb03c4188922503e933367fa8116998b15cc66c4cc187c643ba177c2ef05d63a7265ac6eb0dca1bc49424ca5824605a2649c13f029e00e2413c167104d302680a8f9a8ebb077c3ae47638bee1d8a5e6cc0917993236104920e979f14fc853402b8c0600aa012c60300492f2e28691a4889f14f42274b878d164442042c109010925961db896496e71a0c91a4b57874a491a544c03d245929b62e2925a947b19e4875438783a60e1a51ac1cd24991a8633c86a08e7b03f439e44f187fe13c218ec68506391c363868ce4944316f476549f38cf23a8a4b5c0f919fd0e0e07c8382929f01747d5475d81ca1d7208bc1e5022d241615c921e83d301a40f4876091eb016c2188525090123ce180866b1b3d095e12b8d35097612dc2598d3284af) (q (ReplayFast.packedGroup 6 0x2b244d886e314b233ac4358b3a8dc73cb42d483a30ae6162c0958fac88bb0a3c33e867287030e041a08573222219f422e899d0f022b1a22ec3410ae60f8c68289af0bc61b7438489a6870315cc1c086f50ae6142c520870d10ba3b3c18685cd22221a3c2a1867d1f3e295c1f0829122de1a5481c845d20f1148e5988ac3239e26aa1dac357056a1d8c2b983b487731bd454e8a9b15422a3c1dc89e51eb6266431e822d0dc50ee62b983b5239e26621dac23f07710e067968d3107010e761da8523161a2c541ce89fb21b22d5c40089a4873b2c54456839d21b1203e00d880e8a470ed403781ab077e148c595887d141222d44d9822d123e231445c491f8e223c1c59c48b991721cba462c22d07c223140fd922311d7446c81948c59166488a45cc22d1bea3c1c59e86ab167122d65959079033e06944af80b7225d21f659f857311961bec1ce8a5b06823d6c4d98781167a21ae33e91108f03178c8f890e70dba1a3c435452380360ed429188c50f022964389880f87ee203a3c0c71d0b5a2c7a291c52307ee32e434786b9061240ea291d13f2422148a3b1c9a9170e27fa386cf5b13190efe55183bf0e022a62371cf07153d0ed61da83c887973d1c303828f0bbe19c21e4cb150e361c0458443b580de0ed41e583c916462ca45958ac1164e15748b789ff08862e1c4d4830d05223d3c1608d7d0a8e027c8f043c980de0ed41e581ab07922cf488c822515961b8c52d916f0e1a48dc5048df513661d8c2c3835a8ec7089491b8a090ae6162c09588b303fa3c721d0c3a106c51b8e1a083e31e9a3304873828f034a26cc4af85cb8d1602dc16d43c9879218ec38f43c987921036132871a87930f2c03783b5035615cc206855d0b961a2c371868f23060f841e485cc88bb0b0422e8fec87931c7c408865707921b5438d46e39d9e260c4d791190d43089491b45cb8aba1c7c2d686e28abb1984231440da27e142c52b885d0b9645bc52a845d0e22157434786930d2a19844ee91110d161cbc4c683e1061a0a44160840d1fda41e2330ced91a1d157676786b911d626320d5cb3303561c7a1dac3b5165609a42ae8718876b15cc03783b5079619f433087630f021a8459c47818ae61e0443e48b19a1e1c6c2c38e1e90fb006c3d1867d2286460c20091d50b9a13bc2f285308f031aac6e28b1a8ec70f2c33085731e0e08947df870d1e221c14590470d867648dc50446e3a22227f2330c5730cfa1984371870d15961c0c31d87188e1b3d34147913f249e2ce2371ca550d4347ec67846618ae617842e583410f01172e52d86ff0a471c642d68a4e87972a8c43e871e877f22d438c43b596460ed4596867d19e213bc24a43b596661bfc0d5871880fb0bfc110843d243501be03e864b00dd0d5607d81d8834f3b944508a3c80fb0efc03e8b23034e2c2a03ec35500fa0ed45888b1509ee1734369871a876b115c6e98b3d102246a21d6c4f71f9d01f603e806f075a2c547df8b0f0d4238b445884ef07c20a3c2e686db07910eb6037863906aa115c8d491630b950d560378b0d0ae60d547b18b2e86ab2ccc2b98cfd165a47ec35041ab966602ce2d68b1880fb2a745518a9b152e115c43e91a880df01f40378afd152a2be431e83ac80df01bc1aa81ab161602cc1da41ab86aa06ac1e5443f8c7a2c3a0d5cdd303550f2e1aa806f00fa2c4458191630c7a2cd21aac06f06aa2c3203ec07d077f2c1c57c8dc30e022bea1cec01b0e260e7203ec06f00fa2c2c58881ab89ee3d2458441a9835206ac7ef43b5a2de2c9a03ec06f06aa115c8b7807d16790d565978b2304ab15cc7b1406f80de0d54330825515f21b8c57e83ad8ae6148a12ac35500de1b8c33083ad076a2af45868b0f0e16067c04c83bf00363c1c11282551aaa0f2a1dac3ad161a01bc1aa86e3161e2c4c5858661033e48144d28cc1123e3b3c52686db0d1e1c348c143ad80de0d54371876308ae0ed43b1845706aa0eb421f9152875b1d8c22b866100de0d54371819f075a458c56243ad88ae458c8d485a919820eb452a476380de067c83c8b228e1b0f841e5466180de0d54371866115291b8e38586f50bee224c81486f286ab01bc1aa8650834f2cac0d38b1686ab1aac2fb871111263f0481480350de6140c392866e84ab0cdc19d836313f501f68b3914880df0d5437186e90dda1bc412a843d00fa1aac678876300de060c386407d86aa09542b7807d15f2148c54a407d84aa0d5421e86e300fa481445c491fa2c6463428685cc917343547cf8eef109700cc8e54661953a212c54b425586aa1bc437686e90dc61984355843d0ec618cc0c18254916b16b454c46619b5e247c1aa856f1b06115c8b185890b972ce42d68b1a8a472bfc58085e11e0e08941dc89f906761b743828afa87730ee41b58d310d4910fe2d491a8876b458c59243558a4613bc2e5863d06aa2bf424a8af886ab140c21f870b0dea027445a9205134a1c9c3308f9f07c222e455e8cb906aa0ed46a548b99a0a2c4a45ac8b5124a2c8a45ac987116a115c9028e8a916b140c21f870b0dea2cc490289ab116a2b0c3938661117232e41aa4987953a212e3368a9e8b97148c7c2809d0ca217dc3558d2b04ea098c138801b0e221cbc69d86188a47148c7218e81240a01f457e8b0515f2268c58085730b962aec8a985a915fe2be42c5812b1e0e) (ReplayFast.packedGroup 6 0x2c2657e91ad12b52c160a885990b3e1bc42218da506cd2036406841312792a660d5859892b720ac4ad8a9915462c84595857522ed2a6638d86d30e0209a48bb8a9892b7257c762895a96072ccc580cec516312bfe0d2912095fb16f40124afb81b215b2564c319064a037a32dc7130cb52b162cc857f14f12b0e1fb8c0713552a5e2cc859f0afe15f454b4ac19f82076255dce950bb92a8689d80df1166428c2c6482b804a20ac54dc14b03fa16f40ee85dd198e167a415c02502961be40fe87270b7a17746fd82528b3720ac8df455f8b32166c095855e87831c141e04a978902016c53c4a95850605e2547c6ed0de234d251ac02507431ef40a581fd00df224c0eb402580de00941d089c187ea3882443c3f5195e0ecc7c98a351cc5187e19689c08b273ae40db83531e7d0e86037802507ea40541de8f670c3d00961d0864b004a0e8458a8639110d02fe07d80be8037006c2c94a578036359a412c01b1049295600d8e368cd3006c334494f8036253a527c01b1925209e00d88268f7f006c3df461f8036187a520c01b1c11104e00d8412858f006c163481b8036206a0fcc01b03f10bf600d82fc9443006c7fb402d803600b2503c01b2021029e00d80a693f3006c6a049e9803638124e0c01b2159081600d82049363006c8e349af8036418a18dc01b063526ae00d9018934f006c8dd49a3803637aa4cec01b2035263600d8f029313006c72c41438036050a4c3c01b19e9260e00d91d4924b006c65b491f8036270248bc01b1fa923b600d909491cb006c84248d18036413a467c01b11a1231600d8a209173006c69f48b38036379a44ec01b1a511c7600d8cd28103006c040455d803638a211ec01b0479037e00d80de876b006c7ab4039803600e20d5c01b1ea500961d0864b074200940d583b5141222cc59085710aba2cac67b91fb16e5157e89e8a5a8abb20c475243b5804a06ac4768e111b8a27f20d5c1ab074201bc37d8e5b076a20c459085710ab90f2613e86ce876b0ed46e283c88abb163c095855c87931bec72d8afb1dd22044472822523350ed66e28fb30e3a2c6c48b8a4e804b06ac1d0806f21fa07f41da80251cba2c1c41883c90b1204ac2d481dd0bba027c2a38d64804b006c03783a121fa0ed444e855f004a1b7c40c85ed03f1009644a8ee9004a371440891eb134d157e4ff855f13fa16b48d4489d83fa0524386889d1cca0774012923113710ed600d8e5b076a1b7c370802b10320c5451e80df07a63e621e4c8310b1d0e861d0806f07921fdc58a913f0f7629321e4c3a1157a0f240378dcf161a22e44fd88cf240a23144c489a4919f1bd44078af916122c442f18b0b0aea3d648f2819f1dc6293245cc06f16122c4c45c89a5061a2c2c2ba840907c2477c65743c987420f22464c3bb229d0e863fb83a0918b0ff476e86631f3d22e61a283f0916b0d141db8efe915b424489e887d844a04ac42ec3771c1e3c723b1c43b150915761db8e62874301bc0d5885d0ec622b443e8b21163a44fc88c855d149e08941a283a090fb15c445688b51b8a2cf450485e323ca21f245ac01b0ae2142c37d8345175e3d6c6e28b3f15962cf44af89b3061a39b43648b3903d607b43888f43116a162c2d491d50bb922d609586251d820da2456c67d0e4e1bec2ae86fb1b8a233c504913d10fb296c3ddc3ab0f7515762ae8b2090bb006c0d5806f0ec6203c39286e50dbe3adc7a191d50b1a16a442e8025016e45f22c6c01b0b19217600d91d503fa037c7db80ad03ba14d42808758901f3d6c872802a8ec706ac3b18b2115f6115c6e98b1d101e15762ae89fc901f01bc407916316351d8e0d5885d0ec616b45958b0721662cf242ec1ab00de194438886ab207e1cbc1f087630b5a2cfc5658d051365203e1a286fb0e221aac2fb861b0c6609d41368dba8ec7366c6d68b068e431e9c319470d8df63ba2318c5471e9d148e1328718887f1c4c4074381803644c42b086831bde1b3c351917f1bd501be037864b07010ee637586ef068e0e7618a8eef147901be03783810d060e745868b1507722694400911113f50f2e0d28e2d07c223242e743b980de0e041ce8a97077225641e58b0b034a35a458a43b99eb61b7c193837705b2085c1dc83bf856636cc17f872e8773006c1938c0d05b21a0c351829b20fa1b3a1cec3bf070201bc21f85230dc606ac1dc870d07390ee62b08683077216a42ee917d01f21c8431880b88e1b15844dc85730ac21a0c2c4844323f91b8e37d8e5a8c63008c2844523803644c42b086830d463824367445d8bee3f2221fc06f07020efc44e83b507960ee61dc8b2b04d21c621e5c01b2262158434185a90bba37bc85486ce87730ee4662921c877315cc8bb893c876b158434180b7020a0c9c87a8ce6873b27fc89989a887030e748a8839d0dea01bc1c08b13161a0ed44fd8f5b134a08b4783843e876b01bc5c389a5239e2af21c0c39d00de0ee41c083a3076a2c8c5948ac113fe26a41168ecf1bea1a3c593867d07950ed61da8b311362474c50343b58ae60ed422e899d23a627a222ed1cf0ae61c5c4c1833b0c7a26b478887050c610ed656189ab14021734767833b09de1a3c7cf83e11b9a117474b43a38dea3d6a1c0c3b507022c8c5948ac113520e8c52883e31a090e8e1a183a322220d8c33e822522322c9a1c0c5230702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68a18ec32b01760c723d0c94b0f4244fc38d870113fa299431a8dd52425252e89f85bd0f422cd438d86d30e02297c7b18a7090bf0c1439747a18f42328438d47a1a27e1e8442f871b12961c7a42fd13f0f42217a4a5c7010daa252c80e912914c9217e529871b10be278480e4a538e361c7c5298701242645c453247a18b7a1e840a88a3a92cf13b4345863f12cd1e8689f85bd0e361c043d04b7d982e250444f813f029e27a21bfc22522d10936123837e849709348ab824b233e0d8c0a68b7c994b27f438d4ca184ca27f2649c5bd1669051660b8151028928ee51d859e858f026c04b82da849b092c3458369049a1bbc841424d8496455c1b482c70dde093244cc55b0b863f0c0bf88990a652d7e3778349068e18442358479007127ee4fd85b10b5e2842589cb5f0b5e2c4a534c5751a0502ce53480b2981b290436749a9982e08ec4d4923c966b1a1c60b8475247a08e44d44a77a3ea13b244ccf8309d908f644c8a76828b11d40a28b35047a16721eed24d07b92df62358986966707f40ee80b11e3a1ef42de917290bf07f42e2885f198527860958d0e8f43278459987a11a1d04168df898902090cae34280d9065632d416b459b8b360dda5b3c26514e92d5e0798f38828b227c60b8145128108161d38204855f038c15748b7868a22da199c68306652b0e1fa8ac2967703d46af490581c62412547c0f3151d0ca6075832887170e2c6524b358afa4802596c53b19d92c3e1738d0083ef03ac0fb42af80920aba27fc04309fd2c16020873695ab03c4917490b8cfe242a332c0ed20e10bc61788664951f14f48f749afa02a26ba432c70510c9271e3748a8e90d30c64146426584ca09fc31b863f0abe2b542d885af227e21a248dc68b015e32fa159c319056517e621a848580be12121cfc8b303ad099631b8639073e09942fc863f0e322c3c2af881122e2349a350d119102117e61db8a9f0b7a2c1448d439f8c7e1c442fc8263165a0d0c1cf839307ee0ff41f08b350d42271a59ac55f0b5e16c431d8d5310222d64186916f097a1afa596c39f155305447d649c7a3ae1c6436a87011552271c8738b7a8f03304c59645f98e221bec3c08baf068a0edc45b91791b7617e47c38eb90de52b5638c87010e06068c539917110d321a454f8a64919f0ffc4674a7795aa2b4a4d3c3b7130e269a51dc44316651e0638d86d30daa1c04381899114ee29cc3c08a3a96671c6c36887010e06181453949df8406277c727425f81560c94085422384be088a598c3ff10e505e61de81fb02f1269e4d3803311352cbe1678f24965b0ec4594c7111a9522de1db88b71cc52c9e1db820919f52c8e12290ca84470a741114b1f8412170a4a5c9490b5a252a58ec20921b92c5e2b489ab10e60ed2588c32311892c3e5b385ad16f92c3675c83dc94eb1c644fec6ff13f9054e6508ef706c905060a98245046e05020a9c36306d6054c4c341418282261c1b2469f81ea1a7a4fec7010e0629d24fdc9fb0b5a27f211ec57f047928061a0917a8b271c441fa8f4b0b261cba0abc1fd1402055a534c5af0b622d62529ca530b6229a2585c6a90b7a07e2584c7010dfe287a581c503094d2c0637f8b4686370c6c7ff4afd80b201740ee4ac59166077254ec0b703b51aa620086a923052a5e180907e949f091c91b477b8356293a2fac6890ef505162f985f50289293e5279086947b47d42994a358aca037a501c6f9029607f42de859f0bba2254500ccc703b927fe233814293cb007c05e4221844219ca4e0c5bd208926b60d28f5887f7100406f415987f6037a0a2c159028911a64d485990b2e11a452749a98afa06ac52784770b3d26662fd86ed0bf2293c2cc495d9c3616624adc2611269254e69b8934927b11cc7034145828a00e249ac5c5076a2c421a7c34f1e4516362e283b50b191abe35780de84df091413748cd877a1efa462c3bd229522fe1de88c49117082444540b381662c3245dc0b703b1223e54b80b715891efe10191390f7d065e0fe81d70376065a390c72119650e6e688839a9033483452b45c18b8222ea03ec6a30cf201f418a455f8abe192c40c433386663e8240cc55f004a27044ad44138df23ba21e5c1a50ba5009658483cb1666157c0128413141239ac4d98df114b61c4c1fe9183062a1a3c59e8ee1239920362de8819210d104e1e580250b7a232c20943cb8796157c0128b011f4a20347df888f1c5a0ff4587488f8b7a1be444a89ad117e476440cc6e90db9203676289fc8dbb20640fc43cb911e1b7440680250abe0e844668fbf126a2574817822d13520f2c4d6493593ca20044cc48cd927a24d44a988cd205d25764ff83cb1405223e0128e6b0abd1b764068a01146a257454e833b0abe2c643808b23034a0f2c2ba903d165a1b7414785df0bce28f4597480d804a20344478a9f8b7a104a406c80d0abe00940a890870ade3efc54f83e10abe00940a885bd0b3e102c0f585dd0ac2338c2094a9f9c5a2a7c8bb8b24901b00941ab83a10b7a203203ec07d034d2966221812b1e5520ae358872e8abf2bf48d6855f167e2c2438d913f0dfe29644638b368abf2c2c581882b16122bf4012855f17b21c4c1fe91830d1e1adc2a384f11623496406f455f8df22c3c52d8b21141237c4384855f136615bc39382c30cfe2cf2587d2130e352c2e5848fa50049) (ReplayFast.packedGroup 6 0x2a048928a8a8d4329bc5b689c319d62a9a33bc2670d8e217a300c95715a22b9c5498aeb15fe2bd2243c93b12fe25f4736897a888f2e9c5aa8b8b13022e6457f8ab887930f2457840db8072036c603882a87932e4c4bd8ab31a262a0a1ddc66311a50ebe6b086ca84e319c4450867282cf059c13f832b0cfe0ebc2fb87110d5618fc1dd82710e410eee0b3823f04fe0cac33f83af0c6e30b431c863f0abe0f241b1885b0d5633c42fb871105ba112447a8057130e10dc319827707750f260b3827f065619fc1d785f70e221aac31f82750e410ebe0b3827f1949059e0b3863702ce293c65242ab886a111a122c6f10dd646146e4419993120aac356883682cf059c31c81670dc60ebc1db8aa902ce19341e48225048a066438c87010dfe09a45ad8b471caa2de2122c1670cf20ebc1a183b70df635143898ed1079208dc1228b2304da0d3a1e4d237075f059c386832a873b1a8c33c83c9073a0a0c2ec8cfa873b1a8c33c85d507910996768826500660eba132cdbb0cf21a8c1328367029a061c09e86a7090e3a9c15542658dd61bbc1ce416795c60edc5548ae302ce099437d83430bee098c38a86ab1a5618fc30d45ad9a3a2c4a0ccc6a10165059e1db8ae30e3e16a438981670686066437d85ad005e00c430084468b5b2b8c1db834304d61c5c200c9350ca1059e1a1813d02ce0d9a135c713080209841c9419983320edc6dd8ae30e260ff47644199876e2b8c38f826f246e08dc7d6813d044a1c4c1a186fb033200c42d685810de6177c30388e71aba23e20ccc713007210ec5c1826d07263bbc396867682cf059c1a7826b033116b647485ad11f92c8e21d8039170619bc33a86ad05552bbe38086ff16f12b8e19586fb15c60d145d788b7076e36ec54a8ca495c70e541958ca514731c4435585f723222b8c31984030c7e1e9c17f8e42828330ec0a043cb94ce28e41e5894895c71aac38886190e5d2b6e0a88ac79a5e1942469d21b0e5d003e33e87110d56003c469845c952b17f438886ab030609b46954a75a49a3a1a538c28f203d299659e8b0709ee2caa530cb6d13862a9c5378ceb15b9284e05082c091c32acc14889d2910f221c55248dd8292284c0fe8a94910f2b4453189b519d62d4a2e4cb6d0b922a9a2fac24704b105060a082b18bfa0ac435242b38112081c0cd424b91ba08fc1258689110e3bfc1a386eb0de20acc2fa488791c20b5a408c811110e2da252ace5d0b1d23c66608b65034a25a246ec245212d226e4088f0720ea2e8a443c45108aa2d3a408c45308aa2d0a405c847052222221d8c2590cf626246e44395872a0ec23c0d1191e0e2e8a3bfce5d0b150ec660983b11c5e29543758f81135640d2391cb65225a2d0a365ca8d13022e648838ab88d4b14043c543b388ae2dba13dc5dd02121b2c2b6411387620ecc089900d04f6284a1d9c11303f605241d945a7a32642dc1718f04875f00dc1a3889a8227375c08943a98e4633e2089c11307620ea4141811387621dfc8d58f81068e1a942d3811316461dfc7c08349068e0ec46dd83231d32202c1d7865123561e02405c2591312129a3bfc3b104fa452a391cead09723ac235ec30105551a9e3388673013a10ea352c32f0c721a922bdc05f09050ece1d986a70835044e7118112883f39d46c082bb1d39044e08983b305060ea6144836b02fe107a0d0c8110af5044e08991ab164e16a41d4863714ea06822fac6890be90ea635e81a0822710141ab8113048e0ea2310ca6103310ea635e83a883430d5c08984050751054e310861a8227044c0a983b30e46068459385a916cd1c8e12381530d7b1c5c13286508beb0dac0a68dbb0df6092c2fa82d70176036494246a786ca0e2c0c946a58e4610621ddc8f10776387469045c7841e08c42da43f18c8e157a0a9c1530766452c3bf82f9072a2c9c609926482a70ebc3bf83b32296082444383f10abe257c55187450f32054c58389b31f96053414880a111ba361a1f8c77f0766221c1ca83af0b8e0fc43cc880b16510fc61d783b322961dfc1f88887072a171c3a283090d4a2e145a586910a9a1af2352c3af076608248a5877f0b520fc444383950b8e1d1417c86b107661a942b886a720ae258a353c571076635b40a946a596d62d0c34884910a9a3c5c4118f208b8f0f842e345c98522270a2e3c5c722e225ec5598a83220e2e4a2e3c969154e2d9441f917687e316a41d7877f0766452c1048981171617245b743af8766452c1d785c70d4a09ec59343bb9e1212c468d43a98f620eec1d4864f12fe0ecc1048b1f22961dfc5a9815302560fc43248b9e87e3375c5b68da117110ea61dd8dd707e20ea42bdcb3d1a322db21d4c5a907663e8c1d486a70dd60d942bd8b26928315342288f2687e30fc44bf8b6d07662e24104914b0efe172672881539cc60dac0a990471bb90fc62e383f08af705fc88a43f187663e8c3758365029a1a9c71783f104fa09b4141823701723bac8218eb31a46365c2bd8e831da90eee57a8941077617247b749419282191c5774941958e170456d84551f162b9211dc941182e11d43438ebf1eaa016452b823b017203f42848f8e92cf02342ad8966913318fc8fa446f88de3eec7788f5d1131297e89886a903f1294e0a58b3293f340144f0c81b13f1252e1bb85cb05ea4a123d0c6ff0e022b8a195c7a1227e)) (q (ReplayFast.packedGroup 6 0xd16150837c86831fd46de431d85ca101c66e42e98c6e3292159c67b1b690aae30e8f85106d09fe1cd83d884df0a7c1be42658bee1c82126cb4f172613dc5cf42458ce608fe35680de846f016459741c9a1c60efa0cbc3f910e5059e27784a682a316e42374149876a17720a0c1a512dd04f609e8a7b0e0a2a1a09ec7070e122e12060c5ab1f6101f603e80c1068a2ebc37d83b7116a22dc8bc8dbb1cc600dc54a8a74818301f431e807d027a18e4060413d8df601f409e8263076e0d0c70c871507260e540a0834f029209ac31b827f02ce268457888a315262bac57a8151224a2b42060c13d076e09fc03e871506861bec1318e1907260e540a0834f02923564135826f106606ec31b81670182054406a8817108e222449689151262062c0d28291061a38aa0a8cedb1306081c2ee817106c90306131871510be03044fc881b0b0210cc21c863f0c66020c2af868f07723b3c0e489d2829317dc3558d151a5610e42c04141827a01f41db863702ce2a7c2de81511242167c3058e4a827b04f41db8f01029205040cb413d827a01f45c38167072a18dc11b800f047e26844ab8a4915262bac5008af4847f18e400783af048a1a84126823f034625fc6898b96849b2abc4cd8cf3061a157c207824783d6170a11bc13d00fa2e1c00783950c720edc0b38a9f23da211c44488a3126224b41129248827b08dc4b2807d076e08dc1ca885b0256059c123824d027a2a9a126c63714aa18fc041424b8d56494c8c8829b0805091e1db823702a2216a11bc395046e01f211fd1710c7e157a11bc6390df61c9c51c86370d19072635b916f0a9a2d4a0cccb4f16fe2e7c8598b9282830d242eb80db9f82075a03ec8c901b60d148bc80db116a01f406d8345175e0edc45b8365006e29d203ec86b00f9036e06d896501b620cc06d814902ce01f406d8141072a44ec0cc83b706d608943c082448333091c3438b5f06d1050606d896500fa036c1db8140829b1a0c3518ed1146a303206dc07d0dc6036a0a2c3310529036e03e86fb1eb6036a09eca6f11e22b7206dc3b701b60d0c135871302ce053409e8151033207241128144839348dc06d419982ce09bc1a1807d072a1bec1238687033217c44f4892d108e249c4519127126106661558610829b0edc7d680da828b05147838927170a2dac49a8cf30abd0516490840081b7059c06d8395047e04ac0a68145044a06620a6c9a112ae2bc45248af315262bac1a081a51e0e440c0e44145847e059c0a280db072a0edc159855f046e0e742af8883029a458c22a8aa714de344c5b2423f82ce036c1ca870d044a06643408af083330e740cc8f0712f508de5788ae719e62b720ccc39d1e0e05365598a831a262e4a0a2c0db15b601f206dc07d028a1a1c1ca8649048e059c06d814d027a06643088fa913d106660958443033229545304199888608dc0cc812b047e2b9c56e8acb1b0a3ec211fcecf0d1e20dc88984ef051e27d441f858f140a0f2a11bcb8b16de3e2c59f41999366270c7c589ca81b701f434382470df6409412686f10dd61bbc1a3834908d611e41d880da80fb01f441983b711ba01f61db914f00fa0edc6dd8237068a3bfc7318a7503320f741538baf126906661db807d1b76091c1a28eff046e398c53a86fb1dd21942041c811106101f61db914f00fa020c0a8814d076e059c0cc827f047e3bfc12583470c420c7437586770ca20234434893483330664041924100fa05441db8167072a1914132834304d6217c17442658c9a157c09588110c0229543504199810601f40a8814d076e059c37d819906861c4c135885f04ca192404685c5076a17e42768183134d09965278650833301f4041815102ce0e540cc8649090d06660b3807d010605440958447072a059c30088a10d9606843918691156a25f45c28b9515fe2d4203ec6fb137e2324041815102ce04f40a683b70df6066413283430e2609ac03e86510c4224d21cecab512fa0d8e5ca8d13150d09961ce808302a2053409e819902ce0e5409583b707920acc112826506c50ece1d98b5487732e644c08b5513b22ae405081a51ae50d8e30486d70bc2163c5b542b38b8a02341ca83630dd60d1c33b8dff19f60a3415984150d8a1cba1cec083029a054409e8199076e19441dc839d06c5066632485f50e3242240cc4083876e3eb40414441834a16ea174ca4101be15ac1744245848a2bc21b3c8e1173d09164698a828107059c1db885b048a1b1c32586450b820d9c42f864d08fa157c041822511350d9e5a78b9f156625ec5c98aff16fd020e32683b710b60d9c37886eb0dde0d1c1a486770a0a12ac22080390106018c05f828c8d8f09141ca83b710b6059c2e0877f229e121e30084470d42121c44386c711a6115c8b18ab51a262e52469cb9f156633ac4e947238e4616ac76789ca8e472dac2f3872291432ce44d991271679170612283b710b6059c2e0885f153d09161db8fad04891886477892711b619b449042659e0e35ba122c3b7229e228412282650ca2023431048a190b60ee41ce836684cb0edc8a7824510b61714328839d04c9220e4b9896919e625ea122c3b710b61bec2f8867b0bea0914812485f925a205c444884711b6220c48a477f876e398238cc5f5160610c4253470d876e0daa365c77f16ca2db45a1912b16d51b1e51f8a83132e) (q (ReplayFast.packedGroup 6 0x35ec6a48f1c8c03460c30088450d5a01f4519833b124e40f41ad819f02560e7a422c07d146625f481e81a517291806147860100fa28cc891883381ae19fc0c28e6915e518061e28600904302ac1fd4601972a3e9c5c240d780fa28cc06b8b9d005240ba06bc64513aa06145798ba51a0a0f841f18a8701ae460a243c1eb090d0c9e1c083268acf1b7c44a4327970a1a146d48b6b16a215c419386a317463d8c5ca4327864e1a146d486cf0ace15843004185962201f44198b9d005220845438a330672061449388bf0b5a0d72419cdb5172a2e142ba818512fa19ec3438ba316a213dc57f8ab5171e3d2a0c2c7f513aa20cc422818516d521162c188cd0b8a1802419c821150e1d146f88b9c90632e548598b8482cf0a3c0b385d29043249c21f480b8c8a2e723fac07d14651ed63a2802b17391906320855e8f47183c23e478192a204c453741fb8f0207ec0ec80970c3d1e0604c861e8ad715ac4c5415582aa06aa3bfc3f1167e157c31b8fbf166d1dee11287239ea21c6a1a2c6890be20d1412c47198e322c6c3918fbf16411c8e390864716311c86301855e8e3318dc2af443b860610ea38acd3701bd054637c90e502a11c3603680950a824022383c2e31b391b8e04b809d0a691b1e32286d700ba016436346d7842e01f412846c58c9a296a0b0ce450dde058232cc22d0d89111635b84450cb11b2e0a586c783fa0772362c07d13c51a960a5923a8d43431491846818a7614347f146678962199a33bc04300f61fec0758e528ce72e0c2814661901624b231dcb390b562daa319c5bd0ef606ac23685968c63052c23a923a8c433ae492690868c172ce44ea8ba51dda2d42300cb39170a2dac8708b508bf7110c2fcc22504b117de5be837c8777067c44e4395872a1c941dd45f58ade04ac84345ed92fe04c45b645ad96d604c44be456b938604c449d445d8d561172057c0af021511de0aa8e570b3911162a384ef08890eee1318713072a39ec355863f0cfe1e9c4e383ba828711bc0a1847702aa167a1cec34b08e60e7229bc7a7221a14da280d1970b2d11ce1a583fd1b450b2e2b58683015a45f2137c67f02963cc4733847308ce1bb42bf81ab059609ba1b5c0b106d5118e00e803109063ea221dc3071c8d021e04d8ccc80c702c4120808708e60554031434793fe26c217ec1fd21690416082856108c504ee0fe8a03132644c433e8727082217d428086e10bee02b417e4105865619f46d4832b22860dbc2d6871f0c0607f42fa8f1d027610ec082855b068e157a2d6c32b0cfa36a4231855b0a8e1c7c151863b0b5a3d3c410446386de26e438f41058cfa46fc23181048a0319f429a853903ba14042bd4411836604ec0eb42a386de07ec15185f9082217b41448cfa8bf317041b745f78f46412c15480388beb051c8f343cb87963262165c67f076e29e4165843d0ce90c8e19185c1877a4032243c8eb1ef90da62e0898c86cb0d941b48fc0863f0c7c46244798b7a1772231c23504dd0dbe03e913f090e2004195802508c617dc8b48225016a38442fa40b585420dbc05a80af08f2025c48b88cf135d17d640085f5131d17de1958933115e3efc4a64463890e118c012832b0cfa17d46878131128e299c0d2871b207a17dc53544639a1e118c38f812b0b0e110c2d4859f129117de147924e8b830aa44d7425587c2222a012c37d004a09547628b4484ab01f42e08ec5004a0df45bd82550e3517061be80250b8217dc76288f9143a343c1fd812b02622d642de82070b32167c5b885dd0ade110c2e785470386146a2fbcec512d917061be8025077d0fee11f83fb2305009603e8024872b1c4c35582630c7e0992012c025072a17d47628a0c872b01f40128463072a170468781310e361c045a045c1941637145064395927e19844b0402580fa009212ac6d31ec609a2012c5c108c6114c2fa825506fa1c5c1ca80248beb118c6878a590e3d0e5631f83948b83118c12a837d0e2e114c012871b0c7e2c22125c8af049516be326855e84ab095420dc3a504120fdc20d45818d6a1ed228fc3bd041216f44e08cfb011a0cb212ac2550a3e0df4687812b0e3e16a451d42558b020d2412a871e8b0332941de87110d5630446a5451f80fa121e80e871a865b040c2b6431f865a0c7c5e680de876b180c1da42238bf6088a23cc5fd0d4911be2be851e835302440d4431b81aa0c6a223d13b158910ce03e910a882b015c43b4401884a2cb2111c35104450f762578d84879712d464843bb99e2390c39283ba87932f6421f43bfa3f21c6a1dcc90b003e008c1db86ef036e39121dbc50302c10ed6229855e830b16f40a587bf191a3c6c0c28e4e86fb18dc0fc419581be081c0ca41f98c9207e43cc8a9b03f21e641be864503fa1c7c2d4863b104216b431885dc85d32184830868f1fdd07e615982e903f20ebc1da871b0e022c021dac71b0da61c0437f826912de2aac4d68b8083f30ba438f85a90d5207e438d83b18e021bfc47e43af8e260d2c1cec3fd23063834415439b8ae242fa1cac71b0e021bfc50f896f1c222d6a1bec2e9056632e41fb903b05f60cbc31b86b086d7007c0aa8a7886d327941a74365840645921a7c20313be2b02155c5f10556397a1a4c3bd041217140468cfa84ab095489f8a5d0b62292a12ac347227e068c528825514990d1e2d885af1089) (ReplayFast.packedGroup 6 0x3ab467c863b00363ac429e821701c2125c544463b8fea33e46c082170c761fd406a80d902a63ab436c8e4d11ca3a843f0850b0fea360400d8eb10a1e3abc21e8217188a2cec75a880b92e249aa36ccd8119f2006c758853d0b52085c07086d90ea21f844058eab0aa62116285850f10674614757483181c216941bc80a490172a243a1878f0e821f2c01e8513089e16947d888568feb085c07b80f919f23934837801b1d62054c756853d042e03843a0874b0fce15640a980f90f6a3aac72680fb1d42006c7588ead0a7a01b410b86b51d6a138415783e1080e2b5420b888c8f6b03e472680fb1d4203dc67c801b1d623ab429e806d042e038406c8043180201ec30987410e96408c3eb87e70f6a1acc35a8eb50e5a1ac4754865303c63f5c5e58e9d0cd63aba3dac01b1d6214f410b80e10ab103260648ea90eb31cb475a4153988a13540a984aa8daf0ad415e82b91cea3a7403086d68db3085c31d46d78c1e1b5a31dd0231511085e00d8eb1095e085c759860b897a12dc75585fba21a3ab210bc217095e124c10b8eb50bf6347c75545fb80363ac429f80e1097e33e408080f71d42360435a8513130a10b210bc4af00363ac407083a91d5a040407b80ff00da14f42588ea11b023934755808f042e1d3c1e78eb505ce41642d6c1e108fd0f3e0808ea100da006c758853d01fe393407b8d81011e085c1e7874c88ff05ec6f9421780aa10b4285850f1d5e10c410b847f0b2a36fa216c891050639d210bc249098a183c73a401b81fa040c6c08cf91b7a006c75a8103042e33e419385d51d6510ae36b8e9c882312bc2494327898212ec75581251d59085e00d8eb5020e393420887470f121d0c3a787412192040c67c81071c9a03f46c081091d42038406c83271b7e0714262870f03e2241473a82b5080e3a7483f82171d520f0c79e84891c490c9e3a1874f00363ad40818cf901fa360401e81071c9a042475080e108560c9c05190c7120a0ad421644cf836e3892240cd0711220ad415c842d9cea23cc74e442b9d5e10b475684d11d5e10b42158eac885b1d0400d8eb5020633e403380fd1b02023c0838e4d02123a842a083ce88573abc00d8eb5020633e407e8d81024a3aac39091b28823078c15743cf95aa0abe3968ea88037040c67c80fd1b0200f4070801b055e457403d82af1d5a15140848ea105ce040c67c806701fa360404781071c9a03843a0842b0fe2077c71242af855e3acc00d8eab02123a84173810319f2019c07e8d81007a041c72684cf0f4e3abc2a185111fda38942158dbc855f0384084810301fa36040838e4d00363aac67c803d09824a5420887470f121d0c3a7902300ce3a8406c8c45085638940e081df055e241405280a303e2235c7578e9d0a160ad42038545087a41fc7548ead079e10dc2688f7688571d0c3a7874102123a84173810319f2019c07e8d81011e041c72680e108562b543f88ea903c237cc68881bb037a24141e98e9c8857036406a85450a863ab475789831f0910463a1874f1d4239d426290c706f336fc193c1bd0437070410cd24d1c49006e0848ea105ce040c67c806701fa360401e808f020e39340708c45078e3ab42a285d51d6612ec94a87410e861d2456a87f10e9e1ecc75481df03c238946f9801b1cea431c15e842c8037040c083819d0242040c08380d5180a0e2c1c78a07086a086c10c801b1095092624087590a1616946df41db83b60a3c6bb424787c6211211ccaaf16c234b4512421391a2209439741cb99ae28da0c2c6f71eb504ee1958af515160f8c55b40d783c61fc2014c0290f3204ec4be80d716d600a45ce807d146616b448c844308aa237c59c8cdf013e091c0e540d78df2035c55a802900fa28cc5ca89bf0f322e145d18b9d0aea178c8f2865b150d00a609d802900fa28cc2d680d7156a061489e8ec7150d061609d897d13aa00a45b5807d146616b470a8b9d123217ec6654029830a2bcc4ea8213061a2e94405807d146600a48e8421380fa28cc4ea818515e604ec4be8213173a00a4713421384262d4403e8a33124e1a1c23a8239064e0894124887b14ad0c9e1098b7d16a1084e03e89d5030a2bcc09d897d0a161dd40148b9d0c92191430541ad851e0f8471f413b8fea2e5406b8ab5170a15d4461813b030a2bcc54383eb027a2e545c2857501ae06f449188fb06720dc41ad85cd08560d642e78213009606b209dcb95030a2bcc1ab813b16a21ed45ce840b03d60de45d2832700520d6436c860911be114c6138b3886f30614579813b16a21ed45ce840b03d6035c55a83790e4e1be45b588df0ae6366468585a9007604ac31d8411011a18aa1bcc18515e634144ea840901ae2ad433f8ba309ee178c7e786b50cb6145c8e88a87027a171c19c83788f6b061457986f70ffa2e9468291af13a904ee0c28af302762e9468289d506c7102c20481eb06123c7466883768277035c55a83270ffa158409d87b481af0614579807d14660d8c06b8a870c030f8c243436392fa0614579836301af20c44be8601174601f4519833b01ae2d441ad812b0b5a421c5ca856f1359035e06b8327106225f4300807d14660cec894835b16d604ac11d8ac69063035c03e8a33067606145798831205e21f41ad4487890e102a418c601174620c45a846018c020f8403e8a33205e08948e28832908b)))) (q (q (ReplayFast.packedGroup 6 0x12cc0c1850b0a223abc5108fc10a0a0a9c7378dfe830701241bd81c0828f07347268099093637cc08c8049037a000c62284ad0a1602943a9878903e6078c7548f9107160e3c0ac81472362060c44989e0895b07347268099009206f400184ad014a1d343a987d70f1207cc06781e31d523e1446880811d5e456c87f449b893616847568049037a14bc05287530f1218a424fc1fd1c99126e2d487bf009206f424f87d10ea6126c0528ead0a5f142c256c5111f0a3aba24fc1bd1ef21e2408b86291c4a0734726449b884612cc0248c45232a127c24d84c71d62184c06785451d5e176475a8e4d0c521cec3c282b50e9e02140528ea10a160ae48a28e9c86f72a24071837a88cf046403e8cee889f01fc67c443389963aaa1eac50f1b010f3e3e58feb093600540b1437981e6000c1c2850b0a4a3abc29d84ac868703cc01e8a890e861d3c052905f0a1620ca0cdc16b1be501de03b819a865339e467c430f9a9e113a169c0030a16144c168c3851b010b362758cf8855f33943a380eb20d639d210fc05f21d210bc31b84a8842f1fec3a587e70d0204020e0c16d19f1054e544874b0fce054c2d08df302d63934547850f0a063aba0a9c7731511048e6d8853282031e9c75740ff8ff6143421291a70e8503de2d0871881c3134475640d5856a0ae415e8e9d0d8e39d2065c40519f203bc622872700b6000c169852f1cea43b416882cd1d42482c74e40c981d232ac052405d8a7e267475a401b8a2618ba004d1f70149000e00182170036038402e8e4d005a002475580c919f219dc3a3878903e600247558217003601740648cf90cee1d2c3f387470f12000c726802d1d6203840658d8101f63a8459d81f51d6a101c15740cb80ba032c72680d500050326065805d1c9a000c07b8d81019203560e0830f1c49032e02e80cb01aa03dc0ec40d5837a0024755800300ba393401682170036038467c875b0ced032e0de80091d56000c02e8e4d005a1bbc37586f1042e006c75880e101b231140658cf900ce19dc21390231b0203ec3da80ab015a3a841ea8f851d3a3abc29d8d4c819706f4064c0091d56000c02e8e4d005a085c00d8eb101c2040407b8ea11b02144c45587530eae1e243f38bcf1d6a1cb48528ea8801300240448cf8805b078c0f08ea9071637ca004c05d1c9a006c75880d51be60024759802d0dae3ab2016c5a10651002602e8e4d01aa37cc0f0807700ce000c00d8eb101c2347c756853d0db203ec75080092046353474e821f019202540488eaf1c4a049c01640c980ee01747268d1f1d5a1b6407d8ea100ce03546f981e100363ac429e80092046032403b805d1c9a347c75686d901f63a8400d8eb10a7a019c56a87410195035603b806700ba3934001821700363ac4070838b024605a4754834d01aa36fc0ce803f1a3e01ec75687410a7a1b6407d802d1d4203e6757809515a90356001812302d20d0c1c58ea900ba393410b80d500be05c44928eb301f206f4674846708da157a07cc1e300361de4758405d80ba3aac06a80d911ca3a8445c8d8101fe33e400d8eb1108a1a7202ec0d501b2239475088b91b0203fc67c80030dd61bc410b801b1d620384622851301f238942138d0703860ad415e8dbf1cea047402e894f0866108430191b481f3036445c8d8100363ac428980d511ca3a8407f8cf9042e341c00186ef0dd61bc406c8c45056a0ae41ea8e9c819733e4004c21720dd000e0a98eb3001233e41bc8d8101f2393400d8eb101f63a84033821701c20f3c756853d0fde3ad417386b5167632b43ee8003007e1fc46df81df019638923f7c3791b02002467c80f91c9a085c83783791b0203e472680fb1d4203843a387890e5a030c75443cf879e3aac36bc42f09963dca1e7c00919f20de46c080f900363ac407d8ea1042e1ed433b874b0fce2cec3408eb524ba3aba1bcc6d71d560f3c06a80d906f239344728ea1001233e40a98eb3042e006c7588a891a0e1d043a582b5057a0ae43eb87e71cea3a748668d9f1d6a194c3358bcb1d5d1b5e1e780d501b20de472688e51d42002467c869d842e1b5c683442d8a763aba1e7c0d501b20de472688e51d42002467c821700363ac4285850f0a263abc7558f370ca60f3c75a853f05ce1ad454487410fde1a721e7c50b00363ac42878eaf087a31144054379801233e401e821700363ac494a87430e9e0de4755884510610de60048cf9007a085c94a87430e9e006c7588513115616941bc400981ee03fc6c08e4d001206f40e281c1043236fa004c0f71b02006c75883cf1d56144c0048ead02023a8410b88ab0eae1f9c5e78eb509b2124a1e7c0091b563ab2004c0f71b02054c759801b1d620f3c755884500363ac429e80ff1c9a03dc6c081531d66085c54787e10fbe401c3a785a51b7e10b4004849b0feb168424bc16d1be510b607b8d8101fe20c472643cf81fe393407b8d8100363ac42898a8f0fc2401c3e2919524aa37cc0b68dbe82a7054c75687f51b02125c1e78eab00363ac428981011d42085c4258eb5179e1f7c3a7842c909701b400d8eb10a7a144c15780ff1c9a0404750808f15aa1d34216463b8e4211821e7c7f51b02006c7588845092e138c0808ea10fea360400d8eb102a63ab410b863b1cea22443ab87e7179e0f3c75a463b892e138c10b860f0abd125e3fa8d8102a6) (ReplayFast.packedGroup 6 0x17604a853b0a1a3da2029c5dd1d563ac402981fd09b23aac7588eb3097a00146df85870f4e3abc286812315f1015e7558eb100a733e43fd82170e961f9c34088991d5d012626c8958800b015c0248df3000a05ac2ee400581ae3ab40298f7301ae3ab402f8057000a10e42cb816280a7035c070404981ae3ab402f8eab000a000c02980350236389402e807719f2010c0248eb1089e1d1c3c48f730ab617641c28e4d0eba3602024c07719f2014c06b8ead00be3aac62280490a7e0a1475a407780a6023406b8ddf1d59017608f811d006a035c7568c4507dd014e0ae80d71d5a017c02b8005188a017403b8cf900a601f40ad85970dd21bc4046861a80ef015c03b405d80be3aac02b8005000631142ec8eb105a605fc67c805d0092360429f8ec3070a3ad45c390c5104a345c280841481c7010c94a40d780be3aac02b8eb3000a12cc06b85830b2e047c0718df30b42485c3f48feb022e133a071c0d700be015c2c18eab1d6612cc002800302d634447268e2502da33e402180eb00f61d0c3a3878f0f12215c3ae850b05a1035e00280d71b02038c2338df281c7040400280571d66017c75584b30b421c642ad8eb1061e086206bc10100ae3acc02f8eab0966035c758855b01c603da080c003000a0e146c080d71d62015c75980e31be616842ec8e4d0432276c3ae40e380ae3acc02f8eab000a05b467c8d11028d035e02b8eb300be3aac25980050a7a0b4c07480490aa633e43f0816d200e46546f9405f80ae001400186d71d5a01b402f8eb10e7a360404781011d5e15040a9818319f22a2407187410e8e1e242ec8e4d19f61d7471280991dee037c0ac82df01ae3aa20c1c1530dae3ab402f8eb100ae3acc26f816d01ef03dc6f941538dae3ab4002805f1d621cf46c080571d6612ec67c816d02fe0a0c1448df31c9a39d475081e1008e0af410d873a8203017c1278eb080bf1b5c75680571d660014001853d096e017c3f087dd2046054c75781011b022a2467c816d02fe37cc72685a103c20f3a080c5250709017e36b8ead0202060c02b8eb3096e14f40e08cf901de017c2a98eaf0a16140a0e0c6d71d5a04040c180571d6605fc7268a8f0a16023453f4183800a058e03e802680bf03bc02f83d50aa5054e02b8eb3096e00148039023098e16843fa8df319f205ac5448e4d06f23602080c057000a000c0a98035086211bc7578cff1b02143c02e810119f1054e2c18ead00ae3acc25b810119f203bc0b180ef00ae3acc25b853d00be154c6c0850b02a5040675680571d6612dc3fa84e50e31017602b8eb309862a243a587e70e8e1e243a1874f01c600142a9853f0a763ad475781b7013a12047128ea10eba0174726405f800a1cf47588003070a015c75980ef0986046202bc057030617140808eab00be165421790e914fe1a1c29b41018202175475841018b8a015c0c38cf9009214ec080419b84a61c9a0c1c003000a31147618f5b070905c62e287a680af061c67c8ead0b8a175475883a90a7a03bc0248eab0b2a015c285855302c70ca43f0405780923aac0778005000633fc53f8d8108622a24757874b0a1e4a42024c00505a61fec8398fe2800b06f40028d8103a607447268e2503be012475580571d6203cc0f9878720461fec67c8163030e3aca0b1c0051b02015c0e9887080af012475580051b02074c72681d11c4a077c0de8003188a015c67c804301d607cc3c3902300f612bc76f901280af00146c08c45127200146c080570006311405e8895000613a42b64049800a36040e98e4d03a238940ef8057037a000c62280490a56331c44a816319f2137c2b64163988a03ac0f987872046058c73a92431d420e6439341638a5631143504049800a36040e98e4d03a238940ef81bd1d6203cc0f98787204601240b18cf9075241ba0b1ceb100923ab429e80051b02074c72681bd01e6061c75984b702c501260028d8100ae10bc0248cf9099a12a40a5863721d101260028d8103a639340e88e2503be06f475880f303e61e1c811804920dd04662858525085a154a024c0051b02074c72681d11c4a077c0de8eb101e607cc3c484c31d6616541574005837a0124755800519f2046472681831d6205c41a141838306389408c8e4d000a33e40248eab188a066c759859509b61c9c294860d08f9066e04c80e3037a000c1e38ead09762a243a187470e9e1e240f981e31d5223442ae8e9d120a3a820c1c119013e067c0ec41718bba347c1d44119800a012475581bd039a080c712819b0bb233e40718067011e3ac408c80d50a7a14ec7568eaf09961e9a08cceb119f2038c3a6874120be2a2475784af0f4e0ea206ac1e51fd643243f88f6120a20b7c1f6836d0786100c7544005893e001475880491d5603540c38eb3037a046475684b70a7a058e24b81e10c5216841e78782823313340a5821e800b012475584df0bf60124755816d1be606f406a84df02fe393431487850e9e1e1c7fa81e10296000c0c38eb30b42058c00280a50a1611f43fe856c8093012406ac0e5093d012608c8eb302e237cc0c38049088606f40018cf9084e3ac42ed8e4d03c218a439d87870f0a408c3a78a89014a45742859041104603547504171823205c47594119893637cc08c81c1028f38942608a890e8e1e243ae816b1c99046624d8df3023206f400181471d5a)) (q (ReplayFast.packedGroup 6 0x3aac2908eb10a163acc0028dbf002e3ab492a87c10f8a1f2c3f09195151e37cc0b98e4c802f014c0228d8100b202dc0028dbf1d66149475585870a423ac425e859f002e389421b80491d563acc75884bd0a1602440028dbf037e39340b98df300d2079426c8289100e3a845878eb480b300140228d8100a614942cf8eab000636fc00b8e250222142c2908eb100b202e40de8eb31bc21dac3a387fb19f21db43e492551aa23ab202cc0051b7e3acc2c3804d097a008c028805919f239d43fd87430f1e3f4c92a846502723ab411689a50c7e436a029c0451b02007e001801f226a02f200fc01f0a0900d60b98cf8803f31144df4017808a3604759809d0006014c75880df230e0b7c75584bd002e06f40db81b9003e00d409380bb017214246d1850b056a020417c8eb51d4214fc2c0401780a63ac475980451b02461c75584bd000a36fc2c3804d0006027406f808f1be6043c6f087650eda40ac3e587c9232a3ab47c28f830a16117c00b80cd0372073c5ab8e4c819b194c16f83c3054e0a6474e408f808a36046888d89008a360468881cf1c9a06ec09091871d56000c04e80df00a63ac47598051011e142c29380cd0a120a9c1b480810d4d033625e80051b7e161c0268421086e117c75680c98f8a1f84547408f808a360402881bb024202740018f1b0a0a018611f876280a7000c0228d810a420274281825d006a008c2fe8fc1017a08fc54240459d6600146df809f008a014c72680e5038a00240308e25049e3aac2c3808f1e7237ca047c1dd1a2101860298e4d000a36fc0e2800900c21da406b40618f0e03e2029c5d9000a36fc00481bd0386389462281b7006a140c8728508803716740294015878e3ab2004c0c91d42023c67c8015003601840028dbf00120444712810f1be6183c0668851056a0ae421540cd99f2018404c8eb1188a12bc1d484c3085e339475984a91f22164441340c984fa006a047c2830037006c73a80051b7e00240888e250132043c6f98eb101d2011400182891d4205cc15e90c71c9a1d5439d80c70f66033475483130102054a00dc01b100633e200dc11d013e000c476841e801300540648eb1000a36fc022809f0006006c759808f0246002467c837b151221442858743056a3f4c09b81350b060d5c0a3811d083e0bd408a8334828f183c85e4009802a023c0a38015011e0024285918480133ac4756853d00363acc047812301d200146df80450011048e25b83611d59023e00d8eb3002a3ac407480051b7e0114757850f014a1d5c3f3808f19f2048c25b8ead1ee20a240928ea102a71ad475a4123800a36fc0228eb11d5e143c07480a50eae1f9c29d8552811f130c1bd401b9d6203a40028dbf008a006c67c808f1d5e3af482f408f803633e400a81230752023c08fc5d71c99023e75883430029006e2d4801508863ac407480051b7e0154271818d1c9a05ec6f9801b1d5a023c757843103c201143128f390a1615da047c0e9008a143c05280d30ea23fd443785a30b11006e00a818d1c9a05ec6f981e11d6200146df812302a5005675880051b7e01147558427115633e43a8874d0ed23fd43eb8015095e12c425e8ead1d66006c24987a7026e04d475a8eaf0b0a2f2c32a818d02f639346f9884323ca21ba00aceb11d5622ac3a88769084e33e40028dbf008a047c75980150b06006c09a808f00a63ab2047c8ab0ea21f14803874d0a26023c036842304f2118439882291e0d006e0028dbf021e11fa00ac8ab0ea21da407480450036005409b411f91561d443b480e90b0e378400a801a81933ac407480051b7e011408f8eb301923aac25e85871156006c3a88015036103263598eb101d200146df80450192056a0a3c4cd0f4d03260648361028e33e426686391da5051e0028dbf008a0dec2858f848193047c75986b31d6200146df80451d5a12dc29e88450191047e08f86b31d6203a40028dbf008a051c75684d70f4e056e757850f0a7626140524159831a39320a3c6b31d6200146df80450a7a051c7558513096203220a3ceb1023e00146df818d1c9a05ec6f981e1028e054e757850f0c49051e0028dbf023e05ec6f9810f031a39342718055008a10c4322824909061d442c181b0823f1acc75880e9000a36fc0228cf9084e3aac08f8a8906f61d2c28787e71d5e048c756853d0ab1048e26487a6823f3ac467c84271d561acc07483a906c210bc757899520be143c4c2411d99f239d43608ea08237176c75941018c7212aa06bc0051b7e06fc0888eb31bc2035a07cc003144200146df877d091203e475088ed05f21cca07cc1df01e207ca07bc2fb060e3a840498ea881af093c755409381e24292006c0051b7e000c0638407063a36040fa82b5001a03e43c140779d620a2475080f5050601540298ead0a7a01dc04986130c6e11f4241850b0842154c7b5849c8127000c3968ea9104a3a8407a8e750a7a01b474e8211056e024c2a9850b08fa07e4323860d05ae26ca049c09305ca1f7c3f287dd201e1ecc3f8829307ce0c4203bcea11d623ad435a877f0c8a1b3c341847c80a71b5c0298eab1d62035c03b818d19f1035e0298eab1d62393406b84d70f4e11fc7558eb11d5e143429d809501e600146df800300d207843128d81012e36dc0de8fdd01c30b7c06f40d799f201de02f81711d5d017e3fd90730d01) (q (ReplayFast.packedGroup 6 0x31470040019be6000475880138012176472640018a1600146df810f002e3abc756842900da002472680950006143c2868d811d56016c4b590ed070606f471281e5002603bc07a8cf91d42063416482cf1d663a7473a85a10002084473e401383ca3ab40048e4d002e3abc0098ff50e1a0b7c45c401383ca151c0028dbf002e3abc756854100da002472680951c021684759818d19f20ea401f807b019603543a0400d837a36da005c7270a5a094c74a4009802e3abc00485410a763ab4758800b078e3aaa005c00d002e3abc00485411d5a14ec75885431d6a104475980051b7e002c67c803f252a1d1c3c487430f1e1d0481580cf0006161c212845f0a1614442798d81012e209406f80a71d3a03dc75081bd1fb2379473a400b802e3abc00485411d5a14ec75885431d6a134c249400980263ad40068eb300120c9c67c8053095e005475481e3002e3abc04a800300163aac88688251d5a3a74177806d0ec21ecc14182891cea2ab4750400b80263ad40068eb3001212bc25984931d5900260098eb5002a3aa40f180171d5e02540028dbf0006002467c803f01d6006c41282ee8013005475480530016002417280488017003475980171d5e00146df8069001601b46f98ead00a23ac46d58eab0b0e143402c405180da3ab475980051b7e0f1c2698f731d56462c2c388a68013004c75a80151d52078c00b8eaf012a000c82c87610fe21d3c3d987830012360404b805100ae06f405c82b501be0bec7fc8ea080af078c00b8eaf012a1fc43c18093009100260f180051b7e0714004870f012607c415a8ea1080a021200dc06700ed004e00d8d81001200146df81c501ca004c75580151d520bcc0f180171d5e02541e38ead00da3f7200dc0131d5600340018c4500ae12bc00d8eb10336331a02bc0151d520bcc0f180171d5e02540028dbf00ae33e4033803f01d601de7e2929480af004c75580151d520bcc0018c451b563ab403680571d62331c26f819a80af078c00b8eaf012a000c0798db91fba1f9c0de811919fd004e00a8ea905e6078c0068eb3002e3abc04a80051b7e110c2c3801f19f2004c034800b00da37cc756805700b21434758859f09a6229a02cc0171d5e10940028dbf009a117c3e3876b026e06f40df8d111c49015e22180568027005c7578095001a3acc00a8ea903c60bcc00f8cf90886004c2598ead00af12bc754800d1d6607ac00282890b3e3a8420b84ab080e18f41ee4013802e3abc04a800d1d66005475481e305e6007c67c801300a703c40244013802e3abc04a81e305e6007c67c8425000a36fc2c3804d201241646a187690f8a403c3c1845f0a1614446c080510f223c6c0de82b5012637847508013211e363c74e401f80ce13040758fc501c5005600681eb000a06740028dbf001a3acc00a8eab0b0e005c7578003003e3ad441a80811b02026428880d30222389200fc0051b7e0054755804d0006007c4688e9d03d6005c75782ed00a6157404c80971c4a07546ee8d810ffe14447f64053802e3abc74e86571d5600146df8003188a3a8427482831cea08447ec88c10f5236043ed80750a16014c2b64015803e005467c84df0006234474e8283051239d4750875901e2084400b8eaf000a36fc0018657094a230435987971b01005600f800d1d66015c25d801480af03ac0028dbf007e000c00f88d11d3a4a543a1874f00ae36040e280a3120a107c13e8ea080af1d0c7e98741205600146df803f0006234474e80171d5e025c663873d0102037c2ae82b5037a3ad48ad82df1d42363c14b8fd900261e4a00fc00d1d66005c75780051b7e000c758800901e6360404b80811d6a007c67c803f00be130c94a8cad1d561d043a586b500b640ac3f38ea1023202f48478237056a3a7473a82111b1d007e0048d81001a3acc75880f3002e3abc0028dbf0036007c75680571d561434064805880af139402b40598a1a495202bc289001a00246c08eb10036000c04b80811d6a3a8435a877f008b19142af401f8006025c0408eb5002e3abc02280df11a20b7c17c8e9d1d422cec35a87e508021fac755869b085e13346fb401b9d6612bc305400d802e3abc04a80051b7e006c756806d0a82007c2ea8eb100120ea407984b11b0216b47558289050605ec7508e751be6043c0068ea9106a3ad417386b5091a1244523400d81e60032022c017000620d4468915a805b220456a87aa803f17540028dbf00ae33e401f80eb00f61d0400d8ead0012360400f8df303c2016200fc0450012360402d8097003e1c6400d8ead002e3abc2a08429000a36fc02b8cf9007e03ac03d87410f961274382806d0b520254622805903be00b40f18e251d5204847c8838f086a00e410685790e61016604b80171d5e15040368095000603843f84057808a007c2ea85bd00ed00260028dbf038a0022022ceab002e3abc00d8ead0a8200146df85d51d6203cc286805f0aa633e43ef87e30e9e1e242d28d811b6e06f40bd86291be5007e2708eab002e3abc2ea8eb100be0b3200dc4d5000a175468f8f730872006a00bc01f1b02005c72680051b7e07140228008803f007c2938c450e4d014e44a8f1a802f175c00b404985123a82022c5d5002f00146df80451b023acc029850b0a4214947588eab002e33e43fd87430f1e495402b8eac802f014c0228d810a4a) (ReplayFast.packedGroup 6 0x19142d74135839a04d20cec0d9123d04d60db8b11033a2cac0db81b103760704112813515620cec1ad81c1044a19fc57581351562070c14781c705ba378c54081c912ee04c46d48b648393245441041c7922a0c947a683fb1501070e09a8ab10cfe2454879832507f6378c54041358c922e4c15088af0ee23b7405a83190272099c4578029016a2d34150891522c619b42218b650b7e04d41dc41c1a05e070c1508ab0837706740db81b1037607020e1d02f21222ac476e8a8083831e645c98f07005240bc5589091118e2a020ddc19d172e2cac0dd828f038d06ee0ce8b2b0f322e4c1128b970bc618fc01491630d221ae44f88309202e2d320dbc19d036e07045958649033a274457581bb03622e4c74f89d1045a035476e41c1836e06ec0d881c91002070c0e0868f0c923b3c57441c183820ff48c141c19002192489f8a7c837706740d881c1037619244e88b9315622bac116830d21222afc7838a81172e0e5401441bb8362070432481c9100206ea0e6c2690e35072676289c4838f407c07f41c1833a07020e1c55f1f7e18dc59241b7836206740db81c1965604742af41b78c9206dc5c981bb8c7e3efc5c641b7836e0a8c4e8822d1e0e03fa0dbc3a50e2619a40db89d122662ac20dbc8010c7e3efc4e641b1833a01f451581b10e02286a0d8c07d033a1c6c515419d8c9e0fc20cdc03b17d1060e30e865082ef115c250860882e33c1c31c802882b345840ac416d861a05ae76b9112801b04ac0064163888611120acc63700510246048871b0dfe23ec31b815901221c6c380807d11ee2004426415981221c6c380882d0122058c38d86ff11f60564239839482c7024489f80910e361c04433415981220556001871e812301f40e38dcf012102562dc83468123244c0aa8091012a05620aece4506a601820aac6f502aa1c9a0adc387157505662e98575120d055603e81c682a71bb42bf857d02720edc1b58038828f2fcc5f386b517ed05063419036827300dc33f85ff027104f604d813682730a7c09bc5030ce904d62cf8597232e0552094c59f00aa2a62093c4d11479048e23e848300b609ca090c06b243103de327877e81671c6c391901c8007000c20d831f0005005e4d48631002d000e059832b0b52000c5018a5f0049000e090807d01660cac76285a90246025c04e90fd109e2f6440488ff120621fc8178003044a20bc07b80250ede351c47c412381660cac762871b0da61bfc13485cf02461c54103811508f203f4365802482470ebc55583a10281048619580b31d8a2b9444b8adf0e361b4c3d08f630e2a2b3c08ac2070ac611e2059cec500fa04741958121022a02cc47c871b12a62bba08ac115109e27ec38d89531611045638d911922de343c37f82250b0e04544718b5b07561c541318ac91a71048608e8b7b16ba22c43d8411f8e8a009208ec74506f9005e237823b08ea1a1c0a78016823716a43bd80f6823301f400a4115942220044db41119346037c39782f90d9d03fe31f802881f319fc06540f79a660df2049c1e30125004607e801081c7130407140f193fa04f2077c2350445005600a8a3681c3083c2d340d78b8a259a06ac28f1e8d034e84d8028819f01041c88706819b2b2c18689b2819745ac22985df05d1032653883d6818b1c2c1ce40bd845a3bf205dc59b10ba110c0958e84816f275c34889d88147014458b85dc80ef28ac03b8a2480e701cc51b407780ee283a029c053132d023e44f837c80ef42cc3d8406980fa282202fc34b04fd01663c089e280af17cc30840538cb22a0a028c20b032e037a024cd630a0500d61218344802b288c00a8dc5142d005600a88530a4600d45168849004a1a9454d844304de45bc3d84035806a148c31a8848806b3efc518401b847611d434385bd029e11bc4d480178a1204a200ac52302a22122009c6a90d0628d4367400d816e076c2e5400b806e008c128400981da3f6402090d6800b15bc2e94003861a0a4435c82bf0e361afc34986950da21b54364865f05820f340238e408003000c0008433000a36fc00d8eb30b0e003467c80171d5e0004001803f095e03fc2688eb08007000c00a8eb100263aac0068cf900123934260811a800700146df800d19f200fc03f80171d5e000c0098eab084a00146df800d19f200fc3a1878f0c75000e00a8eb100023dcc01180131d56005c7578003188a14440058d80802b005c75780131d5610940068cf901de12fc28687212369004e8868000801b00046d5800109b200146df8eab009a005c757842500263ac428680151d66161c25e845f0f8e1dac0048e4d006a2be40b985331be6043c0068de0806b0054002859e802b00240ac40019d5a012475980150012393400080171d5e15042ec8eb1096e00d40048e4d002e3abc0028dbf007e03bc02f807b1d561d2c3f385530a16143c4b58d8080930024726817700010056004849e80033ab40048e4d1be6005400085a1031a3aca000cead002e3abc6f980010092131c0048e4d0bb2175c75884b71d6501260028dbf002e3abc2148541000631143e687d10fb23de427e81171d76194c7128ea9013202048ad837507a61cac0e440159be63ab400b8eaf000a36fc67c803f0092014400a84c680a333e475680091c9a0ea425d811a809337cc75685a11d66006e004811e802b1f443ea8f790e96))))) (q (q (q (ReplayFast.packedGroup 6 0x68e13e82c683370a1c0ac809b0e4a1b8404e86750dca3adc04b801d005e1bdc37a86fb04a231545e98c330c7e198415d8fbf107505fe20487b882b3056449a417382e61364275817f17fa31d463d85a10335058614382891775057627c8bea804f009c2bd41598dbe0be417d872e82271be408840cd976a2f0430a8bc880d331e425c8c74808b0fc40348155008901a62af80450236011403e85f100d227740f9811080d344fc022c0690abe1e640898acb008a1dfc4d9815d019a058411281f5167a29940ac4161808a1dfc0898acb205e341415f81ad154505763a2855e8227044c504816112be068c58a81311efa44f40ae8aa28347232c45f416182c20acc2af4161967a26f455180450efe157c3cc8745165626cc5838a65069e027c14882c10a2e128c34f8f5e82bb0f2452d411f81ce0af418840b184ea31ea04cc09b013a1e2a030c2a10cfe02c416d8d5b064a09040308161013a0572030c2a10cfe02c416d82411ab60c9404c80608163025c05580b102ba01860d980608223046c08e811f0222068c87e832b04961e6438b8651065619fc0fe89350b861ab414d82708347068c088840c83471c6c08d832b023a1c043818a4513fa26448ed8d8c8223047c097811b023a0cac35183151da219e408882711eca084c10083550529047e08d811f06de0efa088c67d0d4615840a083310221058e231855b0dc504be6fc807d0e16035c0978a0f144a09240b18a2f21c21924504416381ae01f4385812f141e1c44014866d049104be0b186df21c9035e6fc80d704ba058a06bc1630dce035c097856113e60532097c0d70c9a1c2c0d182490abe020c7c540d79ece1c2c388802904921c4c0978a831d9a458c33689970886035c531412f843e092425780f703461c2c6bf87110052058c37e86df21ca0ce4111866d17422474578837106b617a42f58133025e073c84889bf1fca274c364806509123e9a111cd0d169d068e3858d7f0e2200a438986fd14f634345bf41638346058c10fc7130691068e0d187130656093c7b341a382c619340d185610d061ca470941a38e260cac127855f0e161c4401482370492020c3028f8b16fd058e389832b049e1c2c6bf8711005201f437e86df043e1acc0b18a2f14561ec44fb80731d9e262c7ad83ad141d058e1958029046e058c1b88a8282c70cac01482371a1a0cac0d18a8114921a44767912b22c6265c0b18a62843f1b7c1318f5b0e161c443898249065635fc1278029046e087c2af88a516fe16ac7d7421f84921c2c389832b049e088c326821e84470cac03e822284c71c2c389832b049e092403e8263044728bc111801484c71c4c195870b049e098c2b38ba717420ecc8b742638e161c4c195824f043e1c2c389832b049e092413181a3150645c436242638e161c4c19587110052093c11b8d7f1a05087e5d0821f1519093e322807d0e161c4c38880291afe093c5d38015236e2a32127c745049e1c2c13182678f32275a131c70b1afe1c4401487130dfa098c1338a812256298a133c5e706e1098e348807d04c628aa127c70b0e2200a4322807d049e28ac03987b10e8a098e6378a0e849f1c2c38880290e26093c0d18a8122561d14531424f8e1635fc388802904921c4c37583390e8a3ef45a9824f069217140468af51a0a44a41ad83e1027625fc09583d903fa06cc315424f9712438459e42498e161c4412786451bf200a45b08b6f04c62db4432824884c7093c12ec6df1b8d094e1048910849f01f438587130e221bf46fc80291afe28645378d0d16d109263248b14847b23545a642378bc2179c5cf42239c621ec210fcdf113b1086e15286a684172e844978f0683ff2acc11689e6823b047410540ad83fe3e5405689c88417046c10541239c92048a0cbc19707ea405418d80de8433065c4c142178e5e0ccc4d5420b85460efa0fdc1fb0b8107e61de861f248907d612c8ecf0d1e461441b41c78e0a0e6a009c6cd0d86004a062c0c515ba046c0fc40c5818a18f456c40c583f207d40e381f9018a07d608d8adc818b01f44f681f50c2607e410580c50435082e03e89ed15220cec569823d233907e610c8ad703f22b7410b820b15b201f41d189ed04373b344cf421784162b6410c8ad7042e2af446a8acc843307e43238adc841718f410542178c9e082e56e81f9a27e290a0fac63915b2192c7df8adc838f191c56b409383c60b940498789038d07ce3bd808e82371c6c38f86fd0e021bfc001807d03e6046c50f81f51439046e38f8003023636341fe839483eb36343a286ab0dee20dc15583890ce5046e38d871f00061bfc38086d507620fec06c811b16b616c438c858d225225ba08dc71f03e61c6c08d8aee83e701f438d86ff0e0207cc50f88c70e361c0438f800300fa1bfc1ca8a1e83e707cc463871f00060e540f9c71f0e361bfc38086d50da20d6c2d4812b0c0a110c2c3859f16b507c60cf8efa82431b8437b8d9081230244090402d812200b200fc091003d07a60488f8c83cb02447ee41df8122355a0eec09103d1076e0488ad483a7024424741d1812246620e7c0910e71006604880188393024439841c781221d7a0e1c09120b107060489008837702447e641b781223fa20cdc19b18f5059e0d28167207904d6098835c81ef04d40e681b701ee2e620dbc1cd0b5e190c3208b2a8363) (ReplayFast.packedGroup 6 0x545b78ba1045a3d14068866d0aa9021e37a86f717421be439286fb23ba207c6398539076501a606780070c4601a2042c0410dea1bec35a801505ce1bdc37c8f45045a04445d0407f9f9e08ca034c63f04ea01a203ac7ed187901a60348044809f19ac10e401f926e48545e1400b976600745dc8ba9057a1c9416e86f70df2430c37a86fb19d200942b58baa800f01d42738075095e001c005801f187e13742688c91009e02c4628404f993220543968ca2803f021403a80070016007c04384dd009e01fc2ec84af013a1d043e58fe1012e12bc00e809118ce310c6328423014d02462578767018e3124211849d0a8a1cb4629407f801601d40038085003e021c26e804f00fe09d40488c1f01d631d46398c010a8a030e3968c7c813b007494a90b11839024608388d080ff02443a0807e8123137425787cb012e024462b8c59084612742a2872d18bd025e2578c39186e108c24e85450e5a3102048c7cb00ce12bc00e82110122319c6328423194e07242d0810d17f60e340b44091895e1bd400486530c7e000c014408789a201d200fc00b000e01d439685470ab615a446887250dc219c400f86f7003a0b5c1f086f50df21bec00189ab1afe082c35b80b71a0a3e5a042c0070e5a01d42688085019e0332042c0750dea1be431f8111005101d6003800b003a1bdc37a80450baa1944309808517722f1c5d98087177e12cc5e0861d0c462f245da87670b8e1e545d487d9012e03f4224856d1786142c03a8bb705fe037a043cbb3003a2ee437b86f90e4a11f4295850b08c62ea444885630ea2409c06f876706062ed2042c6f70dea002c2ea86510c26011404880870dee1bd400585d50ca2184c048910d008a001c2ea86f70dea002c328861301221874311809d0982021462487671fc21d04921409d803a31b46518c5101c2171c3ca8bdd0fb203f42248ca90ada3274648850b00ea234462e4091808a007437b86f90122027406140cf84ea2eea003c5d5000d031e00e8c670ece312a03cc01d18ce32046128ffd17ad001e003863f00f101fe257807e814f083c8c7407980f2001c309800b003a1bdc37c80450122029c5e380c398da326425a8c9108fa14ac5ee8c7b0b8e09d462840a7808a007437b86f9013a2ee45de8bc105ca01b42598bbf08fa1474295850b17862ea42a0804701ce0af44bc81e30bb22ec204ec045003a1bdc37c84c10976322c633847d0a56142c5eb82bd068102465d98c39097630fa043cc3f0982443461b4085803a2ee42608c6480f3001c36f861d0e5d007e3728eb7003a021c37b86f50df21c940b190fd004a217a003c09d0dee1bd432885d90ab6001a008c22d13ed001e005804f0dee1bd432884af09a2139c042801d0022001c00f8bb1177a2ecc6ca8bbb04ea2ed403c87af204e4a2c0b78bac80f30b947fc811f056a48e45d4401f8dea1bdc32884d1095e151c076807b0e921ecc00f8c39186a30640f1888103be1ada00fc6f70dea194425780ed00f61d047f0801f1842307c13a8c1b251605bc5fc401f8dee1bd432884af01da01ec3a387890e823fac26886e5003e31fc640842318e209d462380cf05e20b8c0e98c89021a05bc5ff81b702be045c2a08c0f19061fcc6bc401f81da030a008c011187e2f1c6438c2b05ca101c0638cb10cca01e45ee4011803a107402786f9003e00445df8bb10b0e3654062401f803a107437c8c37186a30642c3840701890046076803b003a107400f8c23184a16842118c1f17f209d40088c1a803f03b403d87490f661d0c3a786f9098a02442c3801f018a101c640409198fe2f5439b8ff900f306f415a8b74803f00ec2d080ed0df2108c2c380c5080e2ffc6388275188e004606781d306da04340b44007809e2f8c5f68bef17d62f845d58bf505ca078c203801f0cca01e42a082b5057a06f45f88011000d021600e84e709a212bc0058c6518ce2ee46368c1d18c630c421180eb01c6078c3a087cb1fc2318413a8c43041e4a2c8c7809117f6126401d816f17cd013e0428bbf009e2eca04ec6f70dea1374328400b850202746398bbb0dee1be437d84dd0f463924285809b00160ad41a0408b85c6022c858409d977602741368001014e134402284c10173175463d40a7803a31840768c7d0dee1b8436f86f51ba231d425782f0813b0074136802f0dbe1b946308bbb000231d40768043096a108c02290b10c7e139c3a1872d072631c404e87f318aa442441e8373021a05a45fe409d98f62eec00e8c6101da31dc27f85a117fa1764602402f8dee1bd42688182803b0584017801d159100be04e81590e4a1e9c0538537195214c47b986f70df6002c01740a782b21bdc37c847d050e31cc0ac8045013a208c14384bf18f102761438c75050e056402284b918f2056400e86cd014e207204dcc730a562f4a017c02f078e02140ac8f730046042439282870d9a124c4118537017206f404e809b0406307a04dc1090dbe026a04ec1090dbe07dc202809b83161cba042c043008230da017c01d02b21bdc37a82870d9a194440e8b29010900760ac86f70df21bec017809b003a00c404b84830336094404e81ad03462f520d6c1590df21bdc39284630dea044404141a3986e0aec62b409d83361be40ac86f70e4a026c370809d0cea011441c884122e220a20cdc7250345056639281590336)) (q (ReplayFast.packedGroup 6 0x142c03380070d66490c01687410e9232143eb87b301020c1c27e82f7015e194c1568c5a808330a400e8c6b0dee1be421889370af639245ed810b17e630f404081c5160a3212009cc9f000e1b0c65185650dbe1b9437a86f90222085c009872f119e186431c8c510c2a00a201fd267079500f6080800680771934003401f9916323c25c8bbe80170b8c0678bb4801300742d980f51771001e01d803d02ea060400f800b0012001c37c8041022200fa020c01d0b662f940a38bdf0e5a057201fc085003e001c0048091001600ec01e81eb031e05d401f804505fa1bd437d80410d6a29b4186801d0b6641b43a387c30df215ac02e80430b6d017600e872519460a040084043800e024402282fd013a161c04880450dea458c07f4041803a16cc6278c0309f2102a01fc0070122011401d83ab077a0bf437a86f90df6044c4fb8d8b227a292201ec091000e42d4022403b803e0074003800b012201140428009051a18fc00e85b320da00ec20c8c790d6a030a01dc7490f66089400e85b300761bd437d800105c60c4401e803f1f7e27da01fc6f70dea1c8c8e98af0807b1bdc37a802922d22bb201dc7411fc2089437a830b007607ac000803d005244fc12d403d9f7e1bdc36f86e50dea1bec2058f0707c228bc1c99091150500ee18687490f6631e460f86b51ff2025c63e401f803a001c00585b3010a0024048801f007a0b8c83687490f660c4c15a86f50df61bdc01d403d803a16cc6278c1b007e010c01e8c4917a224dc8368c4d0e9614ec0d7403f80f61d243a587b30fce2204623872d1676314a00fc01f03d60074003800b0b66024402280850012017431f806b007e01ec7a2874905ca1ecc2058316807f00fc020818117c501ae37b86f50df60ad4035803b82262e84497803a80d71bd437d80150dee30bc1168ba11f7e2e6a02ec281003d00ee37a86fb002a1bdc5d0803b00ba37c4045405d807e240201dc6f70dea3c1c5d0401f8dea1bec00a801d000e002c2d98091010a002437b86f9051a0004171906d0e921ecc18982b502222e84043820d1be2495a005c00b00ba2eaa005c00b003e063c5dd400b8076002c5df86f50df22f1c2c3804d82222dba00fc00b177e001c5e28091008a01342868bc30c7e007a026c091000e2ec4022804d178213542ee404d812200ec0038bc500122ed4035808500162efc07a853d0cce00b43f08bbd21f21cb45e4403b80162efc0428009176a01ac0038bc501ea007437c87250df61ad45e4803b178614c429d850d00ba2eac0268bb10e5a2ef420e8d950126031409889ea809b002c5df805d175601340038bc500762f0c286842500122ed4035809117760a040c7817517662f1c5d6820f0b0e043c0f4405d800e002c01d8bc3010a2f145df8009176a0b8c03580f501222eec0c0816f17622eb40f0805c808f04443cd403b81220114003863f0016007e53b80910b8a0112005c5150015004641282d6801700240488045003a132c00f80cd176a2f0430a8007178a14f4270828d0c7e2ecc04282e300d603d437b86f9002213bc49b87f3086226ec5d48bb70462011c383803b0f5a1f7c0e1831107d6154c5de850b060e1214223800a8077083c807873f00fe0852008c007178a14f45e3808500122ed4171806b01ea02445e18429014e00ec06e8bab200e06040b780110381029e5e385a1014e2eb200fc091008a00242658bc1176a2ecc10780850b6a171c3ce8ba90faa007a048c0850012001c00e86f70dbe1bd42578091178a2ed407a82e301622efc063828d1766194410786130b6a171c7e88ba919522f04090853d096e2f1c396817d177a07745d640c781221452058c0910a2a001c0488bc509622f0437b86f5095e194430e8bc90a7e184c25e8bc7010a03d40048bb5003a0a345d9817d03a22eb40f0818f1761024600380b1095e02441408c7881231bdc37a80070ca2184c0048c4f003a16cc0428091187902c6257808500121bdc37c84bf097202c46248c4b08fa32a467281250a162f446178c5305ce1ad44a140b1897212fc058828118e61be46728c748163021426184bf095e001c37b86f50ca202c403a8c371a3e30fa058c613003a16cc048c1650ecd01a637c86f708fa1c9403440858012001c00e86f70dea1be46358bb9188616cc04287411fc2024425784bf097231946338ce5024a1944618878d241102460488007003a2ee40048c43003a31ac2d98c61031205bc0c08c6d17f6307427c81e102fd024600e8be702260244003801d1772002462186f90df61bd400e85b318c20ef46c5840909f22fec0be80a782ea177204ec6f70dea1be49158b688123001c17e8044810b41b400e87fb18ca1bdc37c8725095e12e423e8c6700d332a429b4011975a07845d84009800e002413a8c78801309d4136801d000e033c2d980690dee1bd432884af00221e7c6308c3318aa02140048c7d0ca60c14358401182361bdc37a86510dea00a4619801d18c2098425786f70df60244053809d061a004457840a7803a1fe204ec01d18c21ad463e86f5005212bc619848b0e921ecc3a1874f0dee1be404e83210162274c39689c3014e2f4c3368890814f00740538c6081630074630872505ba1cb4053cc71080e22e460f409d803a318435a8c7d05ca025e3968c708123122c3a587e700821bdc37a86f90df6) (q (ReplayFast.packedGroup 6 0x1bca01dcb9f145e25ec5598c6913a500de4a8870912e500c601b80310c6500be03e802f044a02ca017c027065617c40478110804f0444013836f029616f43528a5302ad009e89f80451b2629ca00bc001137d001e3fb81cd000d004e1ca8a3880131d3c0e1400781ee004c0038b931732005c5a68453001245bc07c8b968027005c5a680071726114c000800717263ba48b78b96801301f4515800700262e4a003c0070d12005c5a68009172e17c432481b50c8a011422182e91731002600480070c6e00a412186890d22426c147915f05ad001e4e886451732001c575830d002e2d344e780f6800f07ec0034017802e1d14000807d1eb627445158b931d9a37d4014800f172d005e0008007101e1d145c94007800e00fc07b4007802e1fdc0e68007172619ec6d44007802e1fdc0e68027173225dc0178007017a274433f803b169a032c07b403b8fee073400b89150005005e01787f7039a00ec540833912ee2e5c8948b65002e2e4c5bb8709008744f42fa82c2802f07343fb802712ee00bc01d8a81067244a45b285bd172e2e6400b8b4d227a03dc095908724762ddc2b7844323ca418432a886080831534022403b839a1fdc48a80f7007600f401fc1cd0fee2ddc4bb802f16ca35fc2d58cd8807b0eac2de811508d20d3413580de807703dc01381cd0fee2e6448a8977005e2d342a683ab00762ac40dc8f7d1a5a04ac5b2908724761bc4221826b0a36027c06f82071bb900ee01381cd0fee03dc5cc8b4d0a9a001c46383af08e63d3c4e8402f80fa07343fb8a2a804f073403e864b14560734325802f122a2c2c3268045039a192c5bb803b005e0eac3228b9312ee01f45b2813108aa16ac6e580271e1d00ee0e6864b0c8a2e4c2de85c516ca00ec022402f839a1fdc5408639005d00ee6798b76805f19140e687f7172603dc0148df113a223541c08b4c800f001c0e687f715d500b622a80448043000472d401f82360dba00ec0011eb5001e8a8811d000e245421f4013a3a62742003c11d22a2001c5c98a8100fa28ac5888e90800f19240034011825e19a2003c045023a45440038b4d00fa28ac4bb8c9316ca2ddc09880c0800f454408e8977000e1e644e886b300162d944a086490089002e285851e800f4544005800717320dbc5c84007800e0044009915116ca45444bb8cdb1501004e008800b000e0dbc53e897519b62d8a008c11d001645445c9915101ee18e473f823d0051002e8a8811d001319145cc400780fa45445148a2b06de191451340038b7a11a401980210cfa045411f821b01bd0006001808d000e011400480010006007437b86f918fa3184173801118f2004c63a84b318e6002c141847d0d6630cc28589430135004e001801118f2040c0008c7d00121b7c37a86f90e4a09dc25587a704ca31dc0d0865718aa1b7c1094011808a002425b84bd18ea01a463940098012000c145817b18f5002600480110002000c00e872509d6002c2ea86ce8017000400186df0dea002a008c00100061bdc37086df0dca1bd437c872509ae347c3d380450baa19bc298819104ee0e5c195881118e5002e13b81208013000c1458c7a80030004003c28b000500060058045003a31840048c7901ea001c00186f70dea194413b82830c2618740008c3318ea0b8c107853d096e06ec63d818d02f6307c0f08bfc8017002400184eb02e61772004c00309d2000c0818007003a318437b86f5008a15b4141802f0ca230cc63a82770c2600042e3809b096602e2003c6c30006001c2758009092631d2004c01d0006001c275804518c231e407a86b30dee1be4392806d0a7a12c4639862d031a0154241850b183e10c42ab85350fba20d40ed8c70800f31e463d8009000e31d2004c003024a136463984bd0089001e25b81b0800700ec01e8009008a000c25d84c10986001c00f8561192d000e0058009008a001c37b86df0dea1be43928011177e12cc5e086c309561e9c83d826516e6000c40840118016001c37b86f90ac211f2005c009008a001c00e87250d9e2f1425b84bd178204945df400980262f1c0168bc1008a00245df84b10baa2f12004c013178e00246ba8bac80131bdc37c847d002600745dc80070e4a00fc295805b126e1b3c5e28483001214540058bb3178614ec00e8bb9000e1acc0088041176e0bdc39687b303ba2ef2020c037000e0c0435182ac80230074392891b002100fe00986f70df211f4285801d1772001c3598ba9007e2f2417389430a2a2eca01fcba90dee1be423e850b003a2ee400386b30e4a1b0c29a84311c92048c5d9894305c60b845da804f176d00b6003801d0e4a175424986ce802700f402286f70dea1be4009801f0e3e204200fc0450dee1be423e801e80270114009803f005a12fc25a85d5192d00b6022801f807e175400f40138a16007437b86f90df6004c64c8c67005a14ac5eb8341056a0af439a8c38805b001c00e87250d9e1be437b8463008a175c612802d192a10c449b857b1c92042c5eb8bef00ea02040e28078805b175c6128c97000e007439286cf18ce03b428580670d6614ec7b887dd03b61cb464040138dee1be4392846300ce0114003801d0972004c2b085d7028201042f28c9b006e10842a0802d008630f2016c0371852007463580070d661bdc37d91dd015e00b40408c84808730a400e8c6b0b66) (ReplayFast.packedGroup 6 0x6c28f408b803e022c03e87b100ae25fc09a8b6c8117007c02b808700ce2bd403e87b1125a089421f8349008a2e240458b6d0bda0302045c64516fa147a043c01f00ce2bd403e87b10032021c1168b1113ad021e00f801900ce2bd4496843f00d20d245c480451e0e33cc0148b6d1382086428f4069803e05c2033c08700d2022a02fc3fd23060d2c38983d909e2017c75c80671055022e00f807d0f62015c4bf8a8b0116336c5b64091803e0ce46fe80188117007c545808b00322e2438480070aea015c03e87b10672021c496835b1e2204ac0148df10e22275c2de908709e203bc5a481290329022e00f8007171215d402b897f00fa1ec44958645174e022c5a9808f04cd022e73b823a810f007c0038b890aea007c02b897f000e45dc55b4083900a0d9202bc01f0116015c57a8745010e020c1b2801f01262db4003808b00ae2bd43a28091010e020c1a78f1b01523a5407d8f9d083a16a41fb90f7025605e2049c0830741015e00f808b0c8a2e9c04389d701062adc186805724962a2a048c01f011619145d3808713ae07ac10186c915e9022e00f8083156e01f43d8808713ae44cc00c4087803e001c03e87b101062adc19d892d064606743cc8af50032121c09d871517120f040144083810e1e640414087803e275c0038b890aea020c00f89bd15ea01f43d880070c8a015c5d38a8b06720d6c09585cf1c6a1b22041c01f00fa1ec40348a8b003244f4095801f000e01f43d88339125a2e2438485751f4e3c440cf802916620e7a02bc069003e2adc00f807d0f621e64322800713ae2e9c1868d051efa04ac364805703d6067c1e28f0d03a901a60038ee3033e015e00f8fa7171100be343846b00ad009e1a5803e803f00bc324801f02360efa012c08d0b8a2c7200fc11b022200942be86ed00d2007c195836f0cfe04f40a940258236021c00f8069004a04443018027065624f409c8082810f007c1bf82c70cfe0552041c603012a009a038c30b2091007e00f8a9b022101a608d810480bb1144022403d8b56011201dc1510ca1006601e806912f601c400c807d145e2da46ec864d0105006603e8a2f00762bc4003805d15662da42b98131169e24745d091291bb244f419b833f067a11642258a8300320ff48c187db0d1e3d8c0cc80971796368c35d89d280e301a44bd8007007a2d3c01d8af100fa28bc48e8b7f0aea01c44e98087011e2e82043c08b173e021c559807d145e24845858a151019022e01e807113a6001c5bf857500d225ec5a7807d145e00ec578891d0116023e09680a1061a341448686c90eea0bac10881ef03da08ac27a85cc80e3001c5bf8575007a01c2043c06912f6001c5bf8575007a26b45a74071800e005c12685cc80d3001c0de806901262a6a034c921007a2da40348087009e0934038809d0d1901c609780070dba264c041847d0a0a35ac0388f0a80d30244559403d807a007454d8021025e274c01d8af11742341443180a6807b001c4908b7f0aea01f4517803b15e225ec01e8b69025e04c400e89d300d22e84682912919b244f41f083370b562a0c84e895b008901a64bd807d145e001c01e805d15662da4098812f12421b74024c5a921ed00f60038b7f0aea00f4559897b22ee001a01ec5bd0c422484234897b00fa28bc01d8af1003a0d4401089d317420c34682803d07c22a0c1ef913d081e0a3c0e282c0807724845888253009200ec4bd8a9b025e402c05680de8077094c559805d000e094c0de8049162201f44908003007501265888253041207ec4bd804907ee0e9c0478417017e06e46b84049809201a2047c07d145e0f24047406983f625ec490805d03f22aca02ec07d145e34b45b440498a3e026c33c807d145e01246d480d68093026c31c80290cf21a8c326804500b62dfc2488e130956248418a83f507f226ac0a6871d044203f40348b4f009210f44bd90e1181601745b4813f029e1a9a04dc639065e01f45178921005208145418b7f173e179c5348006812725ec049814b0b7201145bf8575003a2d3c04d805b174215340438b4f173e09347ac81f10a2d026e5a7804512420dac04d8a79013e39ac00b8ba1049a32f204dc0331031024e4bd8921015e166404981510286026c44740af829625ea04dc29d046a172a048cb69025e0244578809d2016080c00390790776080c83c87a5033e16a40eb81d90a0e056a048c12f124206f4202809b07c21cbc347809d0122029c18a82cb1345029e4e98ecf174102760038017003a093404b409b80fa28bc2438af080cb01948174097892a2da2034c069009e480c34640939242054c0cc409193a62d3c57883e315061c4c1f383e507c20f0c48e872f0d1e02445d086c90d76153c2a481e481230c547168b9f06ce034a047cf7d1565021e003806113a601f40438af116fe28bc0348ba10d9207ac7d3819f1dc628540eb408b80d22e82043c2092346248430f408584ae13b402240818fee2b9c040802f823600ba040cae7112e0204042815102360cac1378a9a810b0444573400da05e3df4112800c81032b9c040801f15c1020603e89ef15ce04443bd85f68003000430d407f800222f203dc00104f501e6000894a80eb00042c9406d8002203a035c00121c901a60008ee880cf0004313405d8002486a02dc001112901560008434809f0004393403f8002)))) (q (q (ReplayFast.packedGroup 6 0x17c412c80d90402461411086750d7a00cc06d40498566023400d4005807603e400a809502460c3402480290cda458c7838ecf0d7e1a640688443076a113422d850d044e1a5c2a78007228206a40024049807603e404a84050786001c0099125003500ee3018125009201dc01d80dc80ef002c10c89c080770f0c30180490076006c04a8007020a15d400a84a30292014638880288077054433e82b11ee601dc01d404981a2180c092812f000e04b40a480dd004a002c10c8051009217720a4c095000e173c2e6819f09de0524347817522ee3e640494175824a084c06f877701a633ac00d867d04890526767801480f7006c27b80d10ae63d640cf9161005218dc03d8018826f0acc023412181c2376c06540b7813604c4058406d825a45da02ac68f0d5e08fc0148c6f0035011e03e8001009e015c0368007003202dc096812f1152015407c80d1008e46a42d48e3b02562a8202ac04f0002015c036812100560064116909100aa0332090cedd07fa198c8c140b780022a6a055c0f902be0d6203dc4571c763bd428c403980720aa409b406b82f63d3a031c07d01b900ae000806300d60064015806d80421a34027406b800e000404b857500c6006c3a28f6301f5018e031819f0002001c7d3809680cf342401440638002018c03580fa80c700044de80c3000e142c03180cb00ce04ac0eb917503d61674719840a80cf000403e8095227a3b8c054406380fa02542b980631c762464033801880c704ac3e94057800219f402b40619ec6006a02ac06d045a42440bb80fc8047029c00a81432121000603080010e260d2c771819f000e3b74147801d02ea0a745ec8063004601540d58e9a80c700045ec83fd1dba0a744c680011dc6007476e828f000e1e640108061033e05d41fe8ded00c61942000c01d016e0ffc3cc807d006a048487e80df015607640d983d307a200042ea8dfb030e097a000c0df01561cac3968021029201ec00082d515fa194440d8dd08243175c4598aa11cee04820bad0790b7603fa05bc01d016e018403e80350f32001c00c828f0bc635f427b80f181fa470c07b40b78f32006403085e307b60f5c0cf80070de21bac05b82d90e5e1a3c89690790f7a03fa05bd01515910186030801a811b1a4400f4073a232006a02cc56f1eb2001a005c00b005200642f0807d163e0164092843f020a03c40b486050c2e00b4039800301a1016600c802900162c4458f8f07045a01f409a85e1087e025c07881690c0a185c01680b700060232005c07d00520164092843f162201f40148059012a009400c81750cda002c0bc4059804a00645888901018210fc588805882eb03ec48080f8823704bc3974113820e028601e8fb0811300947be40598032178402c801900a6181a01bc03701790166012913c806f028405f402584121fdc01281fb02560ef45888113000e15cc02c81310236022c21f803d006e187c4458ac3011233840c9405980fa05d40fd83bd1f26049404980d7087e016400391070c3e0952089c8c502ea044c30f4025825600920bdc015008203e20bcc0d11be203320bac3bd0256106c2de87cf229905ce0b886c9012905c6003801d012600d406b81a501f2005c3d89121020901162a5804482df154402241698922011202fc47300bd01d60cb80748063008c018416580420eba03bc71108b901d60b18074806b007403b8165115e19fc01a80290032458c6d4804682cb22bc0148185016a332400c41638d561c4465d4161a27a03f20a2c8c7005103561168ecf0d1e0354928412780fa024a046c01d019501a607c8ecd01f5016e19d833901650086010805b0fee0234322801900fa03e407d822d00d1023604681270fee001c00d813d89ee04f42e641278fee191400c80070a1601f46d486790d0a006c2f18f630ade1b6c2ba80771ce2025a046c6a30cf2142c209812f034e05141094085811a18fc04290db024e008c71c415f81f208b407d415da2de006a0adc30d139e01120acc6370031007e31b80288033007c00c4037803e00da0abc01f03fd02de00f80b680b3007c02c4053803e014a03bc01f00ed01ce00f807282ab007c2b54153803e1e020a7c01f039500a600f8028829b007c11c414b803e34920a3c01f1de5050e00f892e8283007c66b413d803e35fa09dc01f0b9104e600f8d8a826b007c913412d803e20fa094c01f11b5049600f88588247007c42a4121803e21e208fc01f10e9047600f88128237007c40b4117803e2422089c01f11dd044600f8930821f007c451410d803e2d82085c01f1715042600f8a7a820f007c5574105803e2892081c01f1525040600f8af681ff007c5a140fd803e298a07dc01f136903e600f8a0e81ef007c5a540ef803e2b42076c01f16a903ae00f88d881cf007c4b140e3803e2602070c01f1275037600f89f681af007c4f340d3803e278a068c01f1431033e00f8a48819b007c53740cb803e270a063c01f13b1030e00f89a08183007c42340bf803e2a9205ec01f133502e600f8ab88167007c51f40b1803e2a9a057c01f111102b600f88848153007c4cb40a7803e2a3204ec01f12ad026e00f8954812f007c4e54095803e262a049c01f1289022e00f8972810f007c4b440678c92017202bc01f00561d1400c401b803e021c322806715ea015c03e87b1125a10fc54583390116) (q (ReplayFast.packedGroup 6 0xcc00d8649007e089412c8443007100fe015902f006100e60038147235100ce01c80c3094600a46fa8158801300ac018805b000e15cc0048035006633ac7de80290c6e00642f191e5012d00de016916e806702a414880331e8d00d600e801280670ad4251801f00a500262b9802b0026142c0de801b0066047c01a828f207a3a5c0cf81e707ca00dc01c80a9061a08ac1608f4f1d9e03a4052853f001100e60068012806f488c7a3812b153a02a201ac013205e08942e580a902da014a019c013003619f41f190911e9a44f40388d0500960a3c70b924f00cd00c60158021020602e4059803106ae06f401980bd006a006c84881570c6e449c0144035817a004c33e803501aa056201ac0bd016602b40148ecd003219242048ecf0d7e0fa41f5869702de07942074033915a004a018c01306120c3405e8da706ed00ae015803100fa035a018c02b0003013c02b8000805701f406e80d307c643bc0cf8f4d051e00ac00988bb05b207ac6e0402b81ba034c010801507c6341404a40178026008402780750d0e002a009c0210026042c0108013000201f400a8f7d0042004c00b803901d9005e0098021000e15d4000917701c5004e00b8b11002e004c00d80010f32006401580310102006c3cc8019000e15d40158f63000d00c600384f700fa3f3c01383e12166174408281a5090e022a015c0ef000201f407c802b205e3df41178229025601c401880330c0203f2019c00101d604a4003871500521a448b191611e521ae421284fb01ea06a47d380f6806308046fd402b80fa03e409480070002039c7be81a5025601bc660908700ba03f437883ab04d5005e009801700020f0c00d8007005603ec01880970aea26b41d080e0806304f4003402b8056001c00d8001052240f469e83e1004e3d7c32e80eb01de13ec1f2890d0d9247047f6402b80fa0374003801b01f213dc00083c30296025432e8d0507c2009a00bc013002d009e347869100a21cba00bc00100fa006c0038017052200ac07c80270882024a013c001078600d200bc025000201f47be8094800b008403e800501b9004e00b8013004e00ae0448000804f00041e1807d0042001c159800b1b1a48fc1f080d321de069401a80928027004c000807d004203740028019012a19240354013804e004c018802b01dd00c60098031061a19ec487800107863df4817924b02560894324815b006603f2018c0fb0057012435b86490081004e00083c300fa006400980291d9a01a48b18f7d0cda110c1da812b1e5e032a013c001078601f41598019002600a47be902f0256057c116812122c6110c91d4001800e00c403e802b012600dc03e80f90002009a015c0550062000401b802b01c2039c04590b3003600fc12980291d9a006404e864902b500fe0b186ab013a34141f09190805700dc09b801b005600a42f380550d2231bc32d80f0805700dc09b801b008e015438885ef005613dc7b190b30ba215bc0968117033e00fc23b891708da3c7a015c037000204dc015812901ee01ec7d380d90402067c4368c0923b603ba02ac031006e0084076810b01c615d409b8060806300dc01881bd0f7500c602c807d000200c404a80dd01f204142ba807d004200541868a13051e17347b184ef0036129c72180190052458c2868f4e806301640008021006203f405480cf014e042408f8575011d00c6000807d00b20ce40de8021006204a407680fb01b603bc05586c9227a00640f5812b08e211e457d805c806301540418001067200dc010835b025600c484380c10dd2017c02e408380aa01f40008059067206f4010811b07c20d6c0a781551a0a04e202ac07d0002016419c81bd00421a3c041805506b6053c0aa81390d761b242a3804103d642d202ac1bd00b21a3c0418001067200841ad812b0062030402a80d900b900c6095923b088637c47938019006211c402040838002008407680fb01b603bc35d86c90a8e07ac23c407b8e221abc06f805f87fe1cba02ed0870afe008406f8935013d01661298037800e02fc00080bd00fa02bc01080b900b2026c01b805d00be19242dc801902ae3c1c3ba8029061a028c081405f80823c9c28b8443076a13bc27b80190036129c12c8a97106d017602c8007017e01f406b80b1016e04b402f805d0b1d017e000805900fa02c404d80d7017a332c324815680b302fc00080bd004202e401a81031a0a0f840ad83a102361a3c35d854705f900d61de8082804f001c03e8021002a04dc54d807a8003005c00080bf0036001c85981068003000400d8021004e017c03e8035024601f401a913d01fa42cc0034043a27a033a013c0ff0036009c021812b0002001c6d484f70d1200646be828f210e1bc4586404380fa00d407b80fd0e1236a402186890031009e00d80211dba0a3c013814501d9009e00d8ee3033e1c4c02c80270bbe196a0a2d01f028903fe07f8006824744f408440ff800201f401a801b0042017c09e80db80de058204fc2070b7a11e4196862a811b01f4068406f81fe04c40734039800e142c037801b007213dc36586a5013e3a22037c12b03fa04dc046804d00de1ef2046c573025607f48ef81d68073006c026812b01da07f48f190aa806303b40958357022206f40a78031210e48ec2b786ed0afe001c221847b1bd213dc00d867b02ce00e405c403387f6) (ReplayFast.packedGroup 5 0x3619d835b004a0002004c1fb0001001e01080130e8a004c03e8001009a0064027801d0cfa050c00d9075163e00b2000c03500420004003804d0232050400480190216192405040098042001c00080c701c638540264007800e0034061801f0002027406280091bb2385466584430bf20062006c01f06ae0004003813900123df408184730085001e000800d023a007c009850b000e00d4070830d1a0a1b240f18015045a00ac00c4015a05e424400a400d8012007c00381311bb2110c1af8929044a096400c802d0b52000400640078012001c0138029044a004c05a80cb025e10244318ece8053009c003801f0002021c0049091019a11cc71380ca804f001c00f800906120c3406584730ee2369c06640078002021c058806d000d007e0468001024e018c03e801f020a15c4013800102e5007e004800102e2004c097800501ae041409280a1115224d2004c00100fa007c06881050ae20024050858b0b1e16a401740098012000403e801f012603440b881050ae202543648027837e173c003401f8036009c2f180190bce007a013c001004e021c003812d021a4794066803122ee02c2013c0270db615c41ad80010262022a013c001004e04c404591e502a600c404d81c7005218fc31b803d003200b42c4403187fa0d2c00d88c7019200a2013c0010b16163c2d48443004e022c00680a0804f01f400d8009227a00c40a6810907fa004c00e80271d9e025a018c58f0b1616a400080a1005f110c006c0130ab6007404285c2801301f400080dd013a0314667800900fa000409c80c5010201f406e810f0ae202848f280cf12a60592004c07d0002037409c8f7d020500060098023001200041b681bd00fa04bc00680d7020600bc1b183e10062380c378833706b20e5411280788063061400c80291e0e089405d402f80fa02c405e830d015a035c2858d050d92078c00a8157005718dc32480290d323d3c079804503c900560f1835f057e0b1409982eb01ca02941f987b70e990036027867d0d161a1c00d800500320cec89980cb001a00da002c0050e8a0062006c0190c7e025c71e80288013008403e8013002a008c05c800d0011008e02b804e8013008403e8015205e008403e804d002600041128143003200bc32486370052004c34383ab0222042c255803d02d23c542ea8cd5124a09ac7c48fb501bd000600483c300010026018802b0042004c0048101014e00cc00c824706ae008a019c0a70202004c0c28065018d002600980310056002406280cd048e032c1868f4d1be20a3c09d816b00310026015801300620024019800d018500ce0158009019e024400480310056))) (q (ReplayFast.packedGroup 3 0x1c6a38fa8800f16f438886af1332037c21d9190800730540014005802601f4003800501ad0026009800100161b9c006801900160004374801b001239ca006c0990005002e00586f10026008c75c83d91d6e0ffc0008013022a037a005c01300020064004859908de165c4ae813f08860574000801302a2008433e800b1c161942005c91700fd00262de8000800f001c31b807d0026000400e8021001204d403b4009803201cc009801d000e058c00740079c46004c0008c930015000601a8009000e1acc03e8013001a000406b400d8e8a00ec00c400180020ef400840098002009400680090026005c58f81130161) (q (ReplayFast.packedGroup 1 0x324c01080010026054432880090002004c0a880190006003c002801b022a16f423780071bea0302001c01900261a2c0008151022a16f423780030036) (ReplayFast.packedGroup 0 0x3fb80130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35638 : (runProg 6 (evenMask 217) (s35638,get4 s35638 0) p35638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h111 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z799 112),Z5357,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u127 Z1597 127),Z6210,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2556,Z7243,Z2556,Z2556⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4399,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5486 u109 109),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1761,Z6574,Z1761,Z1761⟩,⟨(R u126 Z2809 126),Z7516,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4610 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5658,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1903,Z6813,Z1903,Z1903⟩,⟨(R u57 Z3021 57),Z7722,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),Z5054,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1373,(R Z5807 u107 107),Z1373,Z1373⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6961 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5386 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z6314,Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z7313,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z267,Z4462,Z267,Z267⟩,⟨Z1058,Z5529,Z1058,Z1058⟩,⟨Z1790,Z6686,Z1790,Z1790⟩,⟨Z2852,(R Z7578 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z4688,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5678 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1954,(R Z6843 u28 28),Z1954,Z1954⟩,⟨(R u116 Z3117 116),(R Z7762 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z602,Z5245,Z602,Z602⟩,⟨(R u76 Z1423 76),Z5860,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2198,Z7012,Z2198,Z2198⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4240,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5431,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z6398,Z1706,Z1706⟩,⟨(R u116 Z2703 116),Z7378,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z298,Z4499,Z298,Z298⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5590 u109 109),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,⟨Z2907,Z7608,Z2907,Z2907⟩⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5708 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),Z6870,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7823,Z3351,Z3351⟩⟩,⟨⟨Z654,Z5274,Z654,Z654⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6002,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2284 76),Z7101,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4328,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z5460,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1735,(R Z6494 u28 28),Z1735,Z1735⟩,⟨Z2748,(R Z7447 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5619 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1858 116),Z6775,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2951 121),Z7668,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u12 12),Z5002,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1328,(R Z5759 u107 107),Z1328,Z1328⟩,⟨(R u112 Z2070 112),Z6895,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R Z5318 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z6110,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7162,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3938 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u76 Z803 76) 112),Z5361,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6238,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7265,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4416,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5503,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1766,Z6598,Z1766,Z1766⟩,⟨(R u126 Z2816 126),Z7533,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4616 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5663 u107 107),Z1182,Z1182⟩,⟨(R (R Z1923 u103 103) u109 109),Z6821,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3034 57),(R Z7741 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z588 76),Z5204,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1378,(R Z5812 u107 107),Z1378,Z1378⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6975,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4216,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5394 u109 109),Z873,Z873⟩,⟨(R u1 Z1672 1),Z6330,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z7326,Z2655,Z2655⟩⟩,⟨⟨Z284,Z4474,Z284,Z284⟩,⟨Z1067,(R Z5553 u107 107),Z1067,Z1067⟩,⟨(R Z1815 u107 107),Z6717,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2860 127),(R Z7588 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4711,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5684 u109 109),Z1222,Z1222⟩,⟨Z1962,Z6850,Z1962,Z1962⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7777,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z615,(R Z5250 u109 109),Z615,Z615⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨Z2242,Z7022,Z2242,Z2242⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5441,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1715,Z6418,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7404,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4507,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5595,Z1105,Z1105⟩,⟨Z1846,Z6747,Z1846,Z1846⟩,⟨(R u116 Z2916 116),Z7618,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z478 76),Z4956,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R Z5722 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,Z6880,Z2033,Z2033⟩,Z3357⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5282 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6026,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2288 76),(R Z7132 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5467,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1743,Z6510,Z1743,Z1743⟩,⟨Z2758,Z7463,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z4572,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5626 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u116 Z1863 116),Z6788,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2956 121),(R Z7691 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5019,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1339 u94 94),Z5777,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2074 112),Z6910,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z5340,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R Z6130 u28 28),Z1558,Z1558⟩,⟨(R u57 Z2521 57),Z7195,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4107,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5373 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z6262,Z1637,Z1637⟩,⟨Z2611,Z7272,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5511,Z1032,Z1032⟩,⟨Z1773,Z6614,Z1773,Z1773⟩,⟨Z2826,Z7547,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R Z4638 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5668,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,Z6831,Z1931,Z1931⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7748 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5213 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1388,(R Z5825 u109 109),Z1388,Z1388⟩,⟨Z2164,Z6987,Z2164,Z2164⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4222 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z5409,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),Z6358,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z7346,Z2659,Z2659⟩⟩,⟨⟨Z290,(R Z4479 u107 107),Z290,Z290⟩,⟨Z1074,(R Z5564 u109 109),Z1074,Z1074⟩,⟨Z1819,Z6724,Z1819,Z1819⟩,⟨(R Z2874 u103 103),(R Z7592 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z459,Z4724,Z459,Z459⟩,⟨(R u84 Z1227 84),Z5695,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1971 u110 110),Z6857,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3317,Z7797,Z3317,Z3317⟩⟩,⟨⟨Z625,Z5255,Z625,Z625⟩,⟨(R u84 Z1431 84),Z5970,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2256,(R Z7058 u28 28),Z2256,Z2256⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4283 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5446 u109 109),Z915,Z915⟩,⟨Z1723,Z6434,Z1723,Z1723⟩,⟨(R u116 Z2713 116),Z7417,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4530,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z5606,Z1118,Z1118⟩,⟨(R u116 Z1850 116),Z6757,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2939 57),Z7637,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4964,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1279 121),Z5745,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2049,Z6887,Z2049,Z2049⟩,Z3375⟩,⟨⟨Z683,(R Z5290 u109 109),Z683,Z683⟩,⟨Z1485,Z6050,Z1485,Z1485⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7145,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4355,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5473 u107 107) u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1752,(R Z6534 u28 28),Z1752,Z1752⟩,⟨(R Z2767 u125 125),Z7470,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4590 u107 107) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1873,Z6798,Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z7705,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5026 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1355,(R (R Z5790 u107 107) u109 109),Z1355,Z1355⟩,⟨(R u57 Z2086 57),(R Z6922 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R Z779 u12 12),(R Z5344 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1578 u63 63),Z6146,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2538 121),Z7210,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4190,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6294,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z7283,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4438 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5523 u107 107),Z1049,Z1049⟩,⟨Z1782,Z6638,Z1782,Z1782⟩,⟨Z2832,Z7556,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R Z5674 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6835,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7754 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z596 76),Z5223,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1392,(R Z5835 u109 109),Z1392,Z1392⟩,⟨(R Z2185 u110 110),Z7002,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z5421,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7364,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z294,Z4491,Z294,Z294⟩,⟨Z1079,Z5584,Z1079,Z1079⟩,⟨Z1825,Z6730,Z1825,Z1825⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7599,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z464 u12 12),Z4932,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1239 57),Z5700,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1976 u110 110),Z6864,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3323,Z7804,Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5269 u109 109),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u84 Z1435 84),Z5986,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2279 112),Z7075,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5451,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1730,Z6466,Z1730,Z1730⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7437,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4545,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z5612,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1854 116),Z6771,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2946 57),Z7660,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4992,Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5755 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2055 u48 48),(R Z6891 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3382⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5310,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6078,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7153,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4364,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5478 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,(R Z6550 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2800 126),Z7495,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4600 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5653,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1883,(R Z6808 u28 28),Z1883,Z1883⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5042,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5802 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2099 57),(R Z6936 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3441⟩,⟨⟨(R u76 Z795 76),Z5352,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1588 127),Z6174,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2547 121),Z7222,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3923,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 Z800 112),Z5358,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1600 u79 79),Z6214,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2560,(R Z7250 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4408,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5497,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1762,Z6578,Z1762,Z1762⟩,⟨(R u126 Z2812 126),Z7517,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4612 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5659,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6814,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z3022 57),Z7723,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z585 76),Z5196,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1374,(R Z5808 u107 107),Z1374,Z1374⟩,⟨Z2136,Z6964,Z2136,Z2136⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5387 u107 107),Z859,Z859⟩,⟨(R u1 Z1663 1),Z6318,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),Z7314,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z268,Z4464,Z268,Z268⟩,⟨Z1060,Z5530,Z1060,Z1060⟩,⟨Z1791,Z6698,Z1791,Z1791⟩,⟨(R u127 Z2853 127),Z7581,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4701,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5681 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1956,(R Z6844 u28 28),Z1956,Z1956⟩,⟨(R Z3120 u128 128),Z7769,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z603,Z5247,Z603,Z603⟩,⟨Z1424,Z5864,Z1424,Z1424⟩,⟨Z2204,Z7016,Z2204,Z2204⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5433,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R u116 Z2704 116),Z7379,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4502,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5592,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1836,Z6742,Z1836,Z1836⟩,⟨(R u116 Z2910 116),Z7612,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z473,Z4947,Z473,Z473⟩,⟨(R u121 Z1265 121),Z5715,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z6873,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z7829,Z3352,Z3352⟩⟩,⟨⟨Z657,Z5275,Z657,Z657⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨(R u112 Z2285 112),Z7112,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z4332,Z87,Z87⟩,⟨(R u84 Z952 84),Z5462,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1736,Z6498,Z1736,Z1736⟩,⟨Z2749,Z7454,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),(R Z4556 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5620 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨(R u121 Z2952 121),Z7669,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u12 12),Z5010,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1336 u94 94),(R Z5762 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2071 112),Z6896,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3390⟩,⟨⟨(R u7 Z713 7),Z5325,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,Z6114,Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z7163,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4064,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u112 Z804 112),Z5363,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6242,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7266,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z185 76),Z4422,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5504,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1768,Z6602,Z1768,Z1768⟩,⟨(R u126 Z2818 126),Z7540,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z386,(R Z4627 u109 109),Z386,Z386⟩,⟨Z1191,(R Z5664 u109 109),Z1191,Z1191⟩,⟨Z1924,Z6822,Z1924,Z1924⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7742 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z589 76),Z5206,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1379,(R Z5814 u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6976,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4218 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,(R Z5395 u109 109),Z881,Z881⟩,⟨(R u1 Z1678 1),Z6334,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,Z7332,Z2656,Z2656⟩⟩,⟨⟨Z287,Z4475,Z287,Z287⟩,⟨Z1070,(R Z5554 u107 107),Z1070,Z1070⟩,⟨(R (R Z1816 u103 103) u107 107),Z6719,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u127 Z2862 127),(R Z7589 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z440,Z4713,Z440,Z440⟩,⟨Z1224,(R Z5685 u109 109),Z1224,Z1224⟩,⟨Z1963,Z6851,Z1963,Z1963⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7778,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5958,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2244,Z7023,Z2244,Z2244⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5443,Z908,Z908⟩,⟨Z1717,Z6422,Z1717,Z1717⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7405,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4508,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,Z5596,Z1108,Z1108⟩,⟨(R u116 Z1847 116),Z6750,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2920,Z7619,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z479 76),(R Z4957 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),(R Z5723 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2036,Z6884,Z2036,Z2036⟩,Z3359⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5283 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6030,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2313,(R Z7133 u28 28),Z2313,Z2313⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4340 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5468,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1744,Z6514,Z1744,Z1744⟩,⟨Z2761,Z7464,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),Z4578,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5630 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u116 Z1864 116),Z6789,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5021 u107 107) u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1340 u94 94),Z5781,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2076 112),Z6911,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3417⟩,⟨⟨Z758,Z5341,Z758,Z758⟩,⟨Z1559,Z6134,Z1559,Z1559⟩,⟨(R u57 Z2522 57),Z7196,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R Z5374 u109 109),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1638,Z6266,Z1638,Z1638⟩,⟨Z2613,Z7273,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4430,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5519,Z1044,Z1044⟩,⟨Z1776,Z6626,Z1776,Z1776⟩,⟨Z2828,Z7548,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z395 1),(R Z4643 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1205 u20 20),Z5669,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1937,Z6832,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7749 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5214 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,(R Z5826 u109 109),Z1389,Z1389⟩,⟨Z2171,(R Z6994 u28 28),Z2171,Z2171⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4223 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5410,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),(R Z6362 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7347,Z2665,Z2665⟩⟩,⟨⟨Z291,(R Z4480 u107 107),Z291,Z291⟩,⟨Z1075,Z5575,Z1075,Z1075⟩,⟨Z1820,Z6725,Z1820,Z1820⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z460,Z4922,Z460,Z460⟩,⟨Z1228,Z5696,Z1228,Z1228⟩,⟨(R Z1972 u110 110),Z6858,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3318,Z7798,Z3318,Z3318⟩⟩,⟨⟨Z631,Z5256,Z631,Z631⟩,⟨(R u76 Z1432 76),Z5974,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7061,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4304,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5448,Z917,Z917⟩,⟨Z1724,Z6446,Z1724,Z1724⟩,⟨Z2719,Z7418,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4531,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5608 u107 107),Z1121,Z1121⟩,⟨Z1851,Z6758,Z1851,Z1851⟩,⟨(R u57 Z2940 57),(R Z7646 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z483,Z4967,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5748,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),Z6888,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3376⟩,⟨⟨Z689,Z5301,Z689,Z689⟩,⟨Z1487,(R Z6062 u28 28),Z1487,Z1487⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7146,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4356,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5475 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1753,(R Z6538 u28 28),Z1753,Z1753⟩,⟨(R Z2769 u125 125),Z7478,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4591 u107 107) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1874,Z6799,Z1874,Z1874⟩,⟨(R (R u121 Z2964 121) u125 125),Z7706,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5027 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1358,(R (R Z5791 u107 107) u109 109),Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z6924,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5347,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1579 u63 63),Z6150,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R Z7217 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z5382 u107 107) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6298,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R Z7297 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5524 u109 109),Z1053,Z1053⟩,⟨Z1787,Z6654,Z1787,Z1787⟩,⟨Z2848,Z7557,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4684,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z5675 u107 107),Z1210,Z1210⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6840 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7755 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z597 76),Z5233,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,⟨Z2186,Z7003,Z2186,Z2186⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z4236,Z35,Z35⟩,⟨Z897,(R Z5422 u107 107),Z897,Z897⟩,⟨(R u65 Z1701 65),Z6378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2700 116),Z7370,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z295,Z4492,Z295,Z295⟩,⟨Z1082,Z5587,Z1082,Z1082⟩,⟨Z1827,Z6733,Z1827,Z1827⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7605,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),Z5702,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),Z6865,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3325,Z7808,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5271,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u76 Z1436 76),(R Z5990 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2280 112),Z7076,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z5452,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1731,Z6474,Z1731,Z1731⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7438,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5613,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1855,Z6772,Z1855,Z1855⟩,⟨(R u57 Z2947 57),Z7661,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4993 u107 107),Z491,Z491⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5756 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 Z2067 112),Z6892,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3384⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5313,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6082,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u112 Z2498 112),Z7154,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3670⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4379,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1008 84),(R Z5479 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,(R Z6554 u28 28),Z1758,Z1758⟩,⟨(R u126 Z2803 126),Z7505,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4603 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5654 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1885,Z6810,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7713,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5045,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5803 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2100 57),Z6939,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3443⟩,⟨⟨(R u76 Z796 76),Z5353,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1590,Z6190,Z1590,Z1590⟩,⟨(R u121 Z2548 121),Z7232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),Z5359,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7251 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z182 76),Z4413,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u84 Z1013 84),Z5499,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,Z6582,Z1763,Z1763⟩,⟨(R u126 Z2813 126),(R Z7525 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4614 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5660,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1921 u103 103) u109 109),Z6817,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u57 Z3032 57),Z7729,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z586 76),Z5198,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,(R Z5809 u107 107),Z1375,Z1375⟩,⟨Z2145,Z6965,Z2145,Z2145⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4211,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z5388 u107 107),Z864,Z864⟩,⟨(R u1 Z1666 1),Z6322,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z7322 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z269,Z4470,Z269,Z269⟩,⟨Z1062,Z5540,Z1062,Z1062⟩,⟨(R (R Z1813 u103 103) u107 107),Z6713,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2855,Z7582,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5682 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z7770,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,Z5248,Z609,Z609⟩,⟨(R u84 Z1425 84),Z5866,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2210 u47 47) u171 171),Z7017,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5434 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,(R Z6410 u28 28),Z1713,Z1713⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7383,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4504,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5593,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6743,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 Z2911 116),Z7613,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z476,Z4950,Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z5719 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1996 7),Z6874,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,Z7845,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z5277 u107 107) u109 109),Z663,Z663⟩,⟨Z1461,Z6010,Z1461,Z1461⟩,⟨(R u112 (R u76 Z2286 76) 112),Z7122,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4334 u107 107),Z88,Z88⟩,⟨Z958,(R Z5464 u107 107),Z958,Z958⟩,⟨Z1738,Z6502,Z1738,Z1738⟩,⟨Z2755,Z7455,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),Z4566,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5621 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1860 116),Z6786,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2953 121),Z7673,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z5012 u107 107),Z519,Z519⟩,⟨(R Z1337 u94 94),(R Z5766 u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2072,Z6897,Z2072,Z2072⟩,Z3412⟩,⟨⟨(R u7 Z716 7),Z5328,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,Z6118,Z1555,Z1555⟩,⟨(R u57 Z2515 57),Z7181,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4076,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5364 u107 107),Z811,Z811⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6250,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2598 116),Z7267,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4423,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1017 84),Z5506,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1770,Z6606,Z1770,Z1770⟩,⟨Z2821,Z7541,Z2821,Z2821⟩⟩,⟨⟨Z387,(R Z4631 u109 109),Z387,Z387⟩,⟨Z1197,Z5666,Z1197,Z1197⟩,⟨Z1925,Z6823,Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7743 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z590 76),Z5210,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1384,(R Z5823 u109 109),Z1384,Z1384⟩,⟨(R (R Z2160 u58 58) u170 170),Z6985,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4219 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5405,Z882,Z882⟩,⟨(R Z1680 u161 161),Z6346,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2657,(R Z7333 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z288,Z4476,Z288,Z288⟩,⟨Z1072,(R Z5556 u107 107),Z1072,Z1072⟩,⟨(R (R Z1817 u103 103) u107 107),Z6720,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),(R Z7590 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z446,Z4716,Z446,Z446⟩,⟨(R u84 Z1225 84),Z5693,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1966,Z6852,Z1966,Z1966⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7782,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z620,Z5253,Z620,Z620⟩,⟨(R u84 Z1429 84),Z5962,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2245,Z7026,Z2245,Z2245⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4279 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5444,Z909,Z909⟩,⟨Z1718,Z6426,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4514,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,Z5598,Z1112,Z1112⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨(R u116 Z2923 116),Z7623,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z480 76),Z4961,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),(R Z5730 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,Z6885,Z2042,Z2042⟩,Z3372⟩,⟨⟨Z679,(R Z5287 u109 109),Z679,Z679⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6038,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7136 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5469,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1746,Z6518,Z1746,Z1746⟩,⟨Z2764,Z7468,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5638,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1866,Z6794,Z1866,Z1866⟩,⟨(R u121 Z2961 121),Z7698,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5023 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1341,Z5784,Z1341,Z1341⟩,⟨(R Z2079 u103 103),Z6912,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3420⟩,⟨⟨Z761,Z5342,Z761,Z761⟩,⟨Z1564,Z6138,Z1564,Z1564⟩,⟨(R u57 Z2524 57),Z7208,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5378,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z6270,Z1640,Z1640⟩,⟨Z2632,Z7274,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5521,Z1046,Z1046⟩,⟨Z1777,Z6630,Z1777,Z1777⟩,⟨Z2829,Z7552,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z396 1),(R Z4644 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),Z5670,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6833,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R Z7750 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z594 76),Z5218,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1390,(R Z5830 u109 109),Z1390,Z1390⟩,⟨Z2177,(R Z6995 u28 28),Z2177,Z2177⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z5413,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z6366,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2695 116),(R Z7355 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z292,Z4489,Z292,Z292⟩,⟨Z1076,Z5579,Z1076,Z1076⟩,⟨Z1822,Z6726,Z1822,Z1822⟩,⟨Z2888,(R Z7596 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z461 u12 12),Z4925,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1232,Z5698,Z1232,Z1232⟩,⟨(R Z1974 u110 110),Z6859,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3319,Z7799,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u79 79),Z5266,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1433,Z5978,Z1433,Z1433⟩,⟨(R Z2266 u12 12),Z7062,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4305,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z5449,Z935,Z935⟩,⟨Z1726,(R Z6454 u28 28),Z1726,Z1726⟩,⟨Z2731,Z7427,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),Z4539,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z5609 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1852 116),Z6759,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2941 57),(R Z7648 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,Z4977,Z484,Z484⟩,⟨Z1282,Z5750,Z1282,Z1282⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,Z3378⟩,⟨⟨(R Z699 u94 94),Z5305,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7147,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4361,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5476 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1755,(R Z6542 u28 28),Z1755,Z1755⟩,⟨(R Z2770 u125 125),(R Z7491 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4592 u107 107) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5648,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1876,Z6800,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7707,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5030 u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1359,(R (R Z5793 u107 107) u109 109),Z1359,Z1359⟩,⟨(R u57 Z2095 57),Z6925,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5348,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u127 Z1583 127),Z6154,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2542 121),Z7220,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5384 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6306,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2645 116),Z7300,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5526,Z1054,Z1054⟩,⟨Z1788,Z6658,Z1788,Z1788⟩,⟨(R Z2849 u63 63),(R Z7568 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4685,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R Z5676 u107 107),Z1212,Z1212⟩,⟨Z1951,(R Z6841 u28 28),Z1951,Z1951⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7758 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z598 76),Z5235,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1421,Z5855,Z1421,Z1421⟩,⟨(R Z2187 u110 110),Z7009,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4238,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5427,Z899,Z899⟩,⟨(R u65 Z1703 65),Z6382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7371,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z296,Z4494,Z296,Z296⟩,⟨Z1088,Z5588,Z1088,Z1088⟩,⟨Z1829,(R Z6738 u28 28),Z1829,Z1829⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),Z7606,(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z469 76),Z4940,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1244 57),Z5703,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1984 7),Z6868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z7818,Z3326,Z3326⟩⟩,⟨⟨Z652,Z5272,Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5994,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z7089,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4321,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨Z1732,Z6478,Z1732,Z1732⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7439,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4553 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),Z5615,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u116 Z1856 116),Z6773,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7663,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z493,Z4996,Z493,Z493⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5757 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2068,Z6893,Z2068,Z2068⟩,Z3385⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5315,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6086,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7158,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4386 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5482 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1759,(R Z6566 u28 28),Z1759,Z1759⟩,⟨(R u126 Z2806 126),Z7506,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4604 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5655 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1894,Z6811,Z1894,Z1894⟩,⟨Z3018,Z7714,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z582 76),Z5049,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1370,(R Z5804 u107 107),Z1370,Z1370⟩,⟨(R u121 Z2117 121),Z6940,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z5354 u107 107),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u127 Z1592 127),(R Z6194 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2550 121),Z7241,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 (R u76 Z802 76) 112),Z5360,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1614,Z6234,Z1614,Z1614⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7259,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 Z183 84),Z4414,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5501,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1764,Z6586,Z1764,Z1764⟩,⟨(R u126 Z2815 126),Z7532,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4615 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5661,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1922 u109 109),Z6818,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5200 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1377,(R Z5811 u107 107),Z1377,Z1377⟩,⟨Z2151,(R Z6972 u28 28),Z2151,Z2151⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4214,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z5391 u109 109),Z871,Z871⟩,⟨(R u1 Z1669 1),Z6326,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2652,Z7325,Z2652,Z2652⟩⟩,⟨⟨Z270,Z4473,Z270,Z270⟩,⟨Z1064,Z5549,Z1064,Z1064⟩,⟨(R Z1814 u103 103),Z6714,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 Z2856 127),Z7583,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5683 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1960,Z6849,Z1960,Z1960⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7776,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z611,(R Z5249 u107 107),Z611,Z611⟩,⟨(R u76 Z1426 76),Z5869,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2212 u47 47) u171 171),Z7018,(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5439,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1714,Z6414,Z1714,Z1714⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7384,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4506,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5594,Z1103,Z1103⟩,⟨Z1845,Z6744,Z1845,Z1845⟩,⟨Z2914,Z7614,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z477 76),Z4952,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),(R Z5720 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6877,Z2030,Z2030⟩,Z3355⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5279 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1464,Z6014,Z1464,Z1464⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z7131 u28 28),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4335 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5465 u109 109),Z969,Z969⟩,⟨Z1740,Z6506,Z1740,Z1740⟩,⟨Z2757,Z7461,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4568,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5623 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1861 116),Z6787,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2955 121),Z7677,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z522 76),Z5015,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1338,Z5776,Z1338,Z1338⟩,⟨(R u112 Z2073 112),Z6900,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3413⟩,⟨⟨(R u7 Z719 7),Z5338,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,Z6126,Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z7182,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4086 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z5371,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6258,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2602 116),Z7268,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4424,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5509,Z1023,Z1023⟩,⟨Z1771,Z6610,Z1771,Z1771⟩,⟨Z2825,Z7546,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4635 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,Z5667,Z1202,Z1202⟩,⟨Z1928,Z6824,Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R Z7744 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z591 76),Z5212,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1386,(R Z5824 u109 109),Z1386,Z1386⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6986,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4220 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z5406,Z884,Z884⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z7337,Z2658,Z2658⟩⟩,⟨⟨Z289,(R Z4478 u107 107),Z289,Z289⟩,⟨Z1073,(R Z5557 u107 107),Z1073,Z1073⟩,⟨Z1818,Z6723,Z1818,Z1818⟩,⟨(R u127 Z2869 127),(R Z7591 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z450,Z4722,Z450,Z450⟩,⟨(R u84 Z1226 84),Z5694,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1969,Z6856,Z1969,Z1969⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7787,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,Z5254,Z621,Z621⟩,⟨(R u76 Z1430 76),Z5966,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2250,Z7047,Z2250,Z2250⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4280 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5445 u107 107),Z910,Z910⟩,⟨Z1720,Z6430,Z1720,Z1720⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7416,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4520 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5599 u107 107),Z1114,Z1114⟩,⟨Z1849,Z6756,Z1849,Z1849⟩,⟨(R Z2928 u128 128),Z7636,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4962,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),Z5741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2046,Z6886,Z2046,Z2046⟩,Z3373⟩,⟨⟨Z680,(R Z5288 u109 109),Z680,Z680⟩,⟨Z1484,Z6042,Z1484,Z1484⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7139,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4354,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5471,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1749,Z6530,Z1749,Z1749⟩,⟨(R Z2766 u125 125),Z7469,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4584,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5639,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7699,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5024 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1352,Z5786,Z1352,Z1352⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,Z3422⟩,⟨⟨Z772,(R Z5343 u107 107),Z772,Z772⟩,⟨(R Z1577 u63 63),Z6142,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),Z7209,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5379,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1653 u94 94),Z6290,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7279,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5522,Z1047,Z1047⟩,⟨Z1779,Z6634,Z1779,Z1779⟩,⟨Z2831,Z7553,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),(R (R Z5672 u107 107) u109 109),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6834,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z595 76),Z5220,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1391,(R Z5833 u109 109),Z1391,Z1391⟩,⟨(R Z2183 u110 110),(R Z6997 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z5415,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7356 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z293,Z4490,Z293,Z293⟩,⟨Z1077,Z5582,Z1077,Z1077⟩,⟨Z1823,Z6727,Z1823,Z1823⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7598,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z462 u12 12),Z4927,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,Z5699,Z1235,Z1235⟩,⟨(R Z1975 u110 110),Z6863,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3321,Z7802,Z3321,Z3321⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5268 u107 107),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5982,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7072 u28 28),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5450,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,Z6462,Z1729,Z1729⟩,⟨Z2735,Z7428,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4543,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z5611,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1853,Z6760,Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z7654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z485,Z4989,Z485,Z485⟩,⟨Z1288,(R (R Z5753 u107 107) u109 109),Z1288,Z1288⟩,⟨(R Z2054 u48 48),Z6890,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3380⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5308,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6074,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7152,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5477 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1756,(R Z6546 u28 28),Z1756,Z1756⟩,⟨(R Z2771 u125 125),Z7494,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4599 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1879,Z6802,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5034 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1361,(R (R Z5794 u107 107) u109 109),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z6926,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3428⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5350,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u127 Z1586 127),Z6166,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2544 121),Z7221,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5385 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6310 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z7301,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z247,Z4455,Z247,Z247⟩,⟨Z1056,Z5527,Z1056,Z1056⟩,⟨Z1789,Z6674,Z1789,Z1789⟩,⟨(R Z2850 u63 63),Z7572,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5677 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1953,(R Z6842 u28 28),Z1953,Z1953⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7759 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨(R u84 Z1422 84),Z5858,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2188 u110 110),Z7010,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5429,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z6386,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7377,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z297,Z4496,Z297,Z297⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5589 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1831,Z6740,Z1831,Z1831⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7607,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z470 76),Z4941,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1245 57),Z5705,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1987 7),Z6869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3327,Z7819,Z3327,Z3327⟩⟩,⟨⟨Z653,Z5273,Z653,Z653⟩,⟨(R u84 Z1438 84),Z5998,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u76 Z2283 76),(R Z7097 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5455 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1734,Z6490,Z1734,Z1734⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7446 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4554 u107 107),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1129,(R (R Z5617 u107 107) u109 109),Z1129,Z1129⟩,⟨Z1857,Z6774,Z1857,Z1857⟩,⟨(R u121 Z2949 121),Z7667,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z509,Z5000,Z509,Z509⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5758 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,Z6894,Z2069,Z2069⟩,Z3386⟩,⟨⟨(R u7 Z707 7),Z5317,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z6102,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7159,Z2507,Z2507⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4388 u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),(R Z5484 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1760,Z6570,Z1760,Z1760⟩,⟨(R u126 Z2807 126),Z7515,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4608 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5657,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1895,Z6812,Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z7718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z583 76),Z5052,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1372,(R Z5805 u107 107),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6953,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446⟩,⟨⟨Z798,(R Z5355 u109 109),Z798,Z798⟩,⟨(R u127 Z1594 127),Z6198,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2551 121),Z7242,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35638 ok35638)
