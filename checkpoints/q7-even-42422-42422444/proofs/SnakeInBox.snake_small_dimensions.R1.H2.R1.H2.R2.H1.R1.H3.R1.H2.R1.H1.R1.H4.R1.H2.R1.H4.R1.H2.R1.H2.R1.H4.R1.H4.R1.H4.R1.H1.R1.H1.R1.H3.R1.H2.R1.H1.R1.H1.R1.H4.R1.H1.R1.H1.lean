import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37904 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7010528444612839030810) (lf 155653)) (node (lf 6644080675) (lf 116559775957020) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289221) (lf 1116994970223067194) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927759) (lf 134700912541728) (lf 7449927759) (lf 7449927759))) (node (node (lf 1663115) (lf 837768490630152203) (lf 792724799788285990) (lf 1663115)) (node (lf 6862972516324592599178) (lf 15704211484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 13422510152) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528440295513) (lf 2056280) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 945853788618670227) (lf 963886877818667092) (lf 127557308317776) (lf 945853788618670227)) (node (lf 12282388627) (lf 7379517383576880857140) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 1117015860944044122) (lf 14430134423) (lf 14430134423)) (node (lf 3195157) (lf 9127526408) (lf 3195157) (lf 3195157))) (node (node (lf 837756402512576650) (lf 7896017195049270280216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956079) (lf 9150422830154240180278) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018337) (lf 1130514566540247052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 909818389160312852) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 837753102903230488) (lf 909811793030365210) (lf 1335443)) (node (lf 12148056227) (lf 954863182198259740) (lf 12148056227) (lf 12148056227)) (node (lf 117661570236610) (lf 900825487046672448) (lf 117661570236610) (lf 117661570236610)) (node (lf 860241) (lf 1130525563267301412) (lf 860241) (lf 860241))) (node (node (lf 253969) (lf 864791188308672523) (lf 1071947978161979430) (lf 253969)) (node (lf 846773498580123788) (lf 112162267037748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 126457528238170) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1130534361105285182) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546404981246148614) (lf 136348770959450) (lf 8191291221909447508030) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 9150422829054728552500) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 15705358438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 8265096208204882935862) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564941984) (lf 134703730999316) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162443) (lf 104459510726676) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 116553869918219) (lf 10738139168) (lf 11074084997)) (node (lf 15503646887) (lf 954868679756480540) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123517960) (lf 12885639232) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023651) (lf 1130534359494672422) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318986) (lf 963872580610506763) (lf 114361021104176) (lf 927837191354318986)) (node (lf 12819243183) (lf 1116998272247857216) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1053959974776651860) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 138003608223832) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 1138814) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 963882482523619380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224209946) (lf 1103473177297993736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 96766418878476) (lf 3227943) (lf 3227943))) (node (node (lf 18144022470681) (lf 900803496814116888) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744817) (lf 136351656640566) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012188368994) (lf 1103489670912180246) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3178841) (lf 738672808166719510) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10268778629) (lf 98967589650443) (lf 8560289137286418513952) (lf 10268778629)) (node (lf 127554490237064) (lf 1671196) (lf 127554490237064) (lf 127554490237064)) (node (lf 12175256455500754599946) (lf 13691846728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 1008911876090232839) (lf 122058542137406) (lf 10805715081)) (node (lf 12953460909) (lf 1035945573582946390) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 1117009264277127252) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 82472499068936) (lf 3260681) (lf 3260681))) (node (node (lf 87971199107208) (lf 810742501127651352) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224218816401005428890) (lf 1116991671688183860) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 1130531058946473992) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424565) (lf 1071933684510818316) (lf 3424565) (lf 3424565))) (node (node (lf 106113677910169) (lf 1008889885857890328) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 109963645616186) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 1103492969715548186) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 8191210135125922136086) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 792718202718519322) (lf 286727)) (node (lf 12013838499) (lf 837768490630152220) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 1008908579568877626) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411994799) (lf 1103509462792863776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1206973497100812292) (lf 963869282075574283) (lf 114360350015526) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 1035951066443415580) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1008916276150272072) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 16846225512) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 46731190542357) (lf 14228217940) (lf 15972810840) (lf 46731190542357)) (node (lf 169328347856932) (lf 8264961099116549947444) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 16643981402) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 7453340364479616499720) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 8486313005409049673752) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 105565330604086) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315872) (lf 1103509461450686476) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440961) (lf 93464394285076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 10201686040) (lf 1071941381092212762) (lf 1089541)) (node (lf 99517413499013) (lf 128655074705436) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200178882) (lf 13691781184) (lf 126458200178882) (lf 126458200178882)) (node (lf 974947) (lf 1103478676869480486) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 954863185889493046) (lf 11409227818) (lf 647215)) (node (lf 3288719403) (lf 864791195556511798) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 128657894506592) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 1130534361507938372) (lf 1810621) (lf 1810621))) (node (node (lf 118207768879251) (lf 15033524320) (lf 8560226109981379395658) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 7822284277342989189172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865689) (lf 1917054) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490077) (lf 84671790792716) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 7822284261949826400280) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299262110) (lf 117659958689846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 134705744510996) (lf 1859683) (lf 1859683)) (node (lf 3457359) (lf 122052099637268) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 6040027147) (lf 7453340377673756033056) (lf 13221798021)) (node (lf 11208532105) (lf 1035933474257109020) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 8486511185782886891584) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 1130514568553513002) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 12483387450) (lf 7453340386469849055280) (lf 3288473613)) (node (lf 16040452267) (lf 1117002670294368328) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 14227816532) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 1103509466953613406) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233367) (lf 94568200765464) (lf 48930482233367) (lf 48930482233367)) (node (lf 32439015923739) (lf 8265096207105371308084) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 114358605185036) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 954846689926742040) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 128655075295286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777063) (lf 137998776336406) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 765694405930991638) (lf 3342681) (lf 3342681)))) (node (node (node (lf 110511187435657) (lf 109962706640968) (lf 114360215797796) (lf 110511187435657)) (node (lf 10994520702000933650442) (lf 1008922871206674460) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1053955576194228362) (lf 954873078205808712) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8523800631) (lf 1103509463866605616) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 128655745875979) (lf 114362363281476) (lf 14027071633)) (node (lf 864788446912544912) (lf 15704883290) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 117656200626262) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7010456377123196321800) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 900814493675225112) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107373) (lf 1008905281033994292) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664121374) (lf 1130485979237498892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 82469277843476) (lf 3359031) (lf 3359031))) (node (node (lf 123705863905425) (lf 123155503644696) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 128656552181818) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 1103509462390210586) (lf 15638257865) (lf 15638257865)) (node (lf 3424615) (lf 8781559988681230073878) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 10335485978) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 98962086723612) (lf 15235080355) (lf 15235080355)) (node (lf 15503794371) (lf 12483280954) (lf 15503794371) (lf 15503794371)) (node (lf 131407076245678) (lf 1130500274499485732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 12080021515) (lf 130853024677926) (lf 112711552868493)) (node (lf 95119232770189) (lf 1916956) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 13422805064) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437736) (lf 1130514569895690302) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46732801187861) (lf 1008923973604081750) (lf 7453367415764194721854) (lf 46732801187861)) (node (lf 103915996995749) (lf 7084387492795500675124) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106603545) (lf 136347898544218) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 8191264170624869285896) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305586188) (lf 6863008534118911098904) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96114251527134608588390430) (lf 7822320307239519846454) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212065) (lf 134701180551188) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 13153894420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 100059182235655) (lf 747685504979615776) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 112162668757020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 12214951990) (lf 7453340383171314171946) (lf 1433745)) (node (lf 3154468903) (lf 100067101884470) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 16644669560) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640414) (lf 1130525565817438282) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 123154631475296) (lf 1044949469739286608) (lf 118209782145171)) (node (lf 105015642742935) (lf 8486367063997741006900) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 136355146350712) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 87970325725196) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 9150449835259330035736) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 128655075000374) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1130491477466808342) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 7010456384819777716246) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 123154631229468) (lf 882793493800976416) (lf 319495)) (node (lf 15637733513) (lf 112163608395804) (lf 15637733513) (lf 15637733513)) (node (lf 114912455598217) (lf 136352327729216) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 1103509463463952426) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 900825483422728199) (lf 999895880608448560) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 136353133461624) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 9150593983432754987092) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 1103512766159634536) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 900803493189877784) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 954862085505450036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034767) (lf 1103489669972656136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 855760900920426508) (lf 3326251) (lf 3326251))) (node (node (lf 35736342700049) (lf 1053958871238475800) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620096835744) (lf 7822284280641524072506) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504007335) (lf 1130491477735243802) (lf 15504007335) (lf 15504007335)) (node (lf 3490139) (lf 107762206408726) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 11543863386) (lf 7453367401470543560740) (lf 1138699)) (node (lf 102816082665643) (lf 1117009263874179100) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 16443228222) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 112163608944712) (lf 130855037943876) (lf 1543675923)) (node (lf 3557187603) (lf 1917100) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497220) (lf 15705227350) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326221) (lf 91268592222216) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 11543969816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787683500) (lf 12080627764) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123160269340878) (lf 1130494775330652172) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 909811792090447892) (lf 3359035) (lf 3359035))) (node (node (lf 1008894837821472912) (lf 126454038577176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953868501719538221060) (lf 116560715481146) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129207851638955) (lf 1130496975696117792) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391859) (lf 87971265249306) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 9328361479) (lf 7453340374375221149722) (lf 1597573)) (node (lf 1351717) (lf 1116991671687872540) (lf 1351717) (lf 1351717)) (node (lf 14430101699) (lf 7822320312737077985344) (lf 14430101699) (lf 14430101699)) (node (lf 909361) (lf 1103489671851704356) (lf 909361) (lf 909361))) (node (node (lf 7527046280383705464964) (lf 98964502642695) (lf 909818390100131878) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 126452293746716) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 1035944476218802260) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 1130525565012131902) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 117656200593419) (lf 909831584239665214) (lf 1237015)) (node (lf 134153036538020) (lf 8264979113515059462196) (lf 134153036538020) (lf 134153036538020)) (node (lf 66526426882121) (lf 15033417824) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 9395404812) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 7084387477402337886232) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 900819989488533558) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890896033) (lf 134701985955860) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260741) (lf 14898937876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 102258473926667) (lf 104464342564896) (lf 2483200005)) (node (lf 11745419427) (lf 12482723868) (lf 11745419427) (lf 11745419427)) (node (lf 57730333810761) (lf 954868682575216704) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007267) (lf 134701315194918) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 100064887291958) (lf 999892582073565226) (lf 1695883)) (node (lf 7449468967) (lf 12483657786) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 963886874530332756) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018081) (lf 1130525566220091472) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386017198226) (lf 1917067) (lf 1071984262045827160) (lf 963870386017198226)) (node (lf 855784546461073558) (lf 8265042163909842763828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905947) (lf 1130488177992351752) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227941) (lf 91268860657676) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 7896107267041817853976) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 8486511180285328752694) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1053968771877191842) (lf 1130500273559961622) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3539285) (lf 87970996813846) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 15704612892) (lf 8560199065293870940192) (lf 9740205138888510980100)) (node (lf 15637815433) (lf 1117002666804314140) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 1116998269160849472) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 16845766704) (lf 2007221) (lf 2007221))) (node (node (lf 9731940489) (lf 954868683447631936) (lf 107764890763326) (lf 9731940489)) (node (lf 1369129474381430800) (lf 14228488276) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 9126969352) (lf 3383707) (lf 3383707))) (node (node (lf 87971199107208) (lf 1035911484024258584) (lf 87971199107208) (lf 87971199107208)) (node (lf 102816351084699) (lf 8486466143189543338036) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701903) (lf 134699301928968) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 8191264172823892541452) (lf 3260721) (lf 3260721))) (node (node (lf 87046200935750735069642768) (lf 8265105198911463276568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644392003) (lf 8486367067296275890234) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394278) (lf 1130500273828397082) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 127553416003606) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 136350985707640) (lf 93469628776486) (lf 614411)) (node (lf 129205167038635) (lf 1035945568885194780) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 117661166649416) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 16845979722) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 109960491941960) (lf 127556905664586) (lf 12013723795)) (node (lf 12148170915) (lf 136355146727544) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1117021364810612822) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 104462731952136) (lf 3260687) (lf 3260687))) (node (node (lf 102815008776339) (lf 6862999526919656341528) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 7896044233139708969014) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926440472734) (lf 16442818572) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522875) (lf 87966836064276) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453030032) (lf 9150620972045170425880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747289283) (lf 963872583295090746) (lf 117111747289283) (lf 117111747289283)) (node (lf 1126029114627145898) (lf 1130507970812559392) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3375481) (lf 7453223280784909303834) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 7453250302382673575962) (lf 286725)) (node (lf 2886000675) (lf 1409052) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965122) (lf 102263037837370) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523735119) (lf 137999447425056) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 864790088797028363) (lf 104464745218086) (lf 1155085)) (node (lf 8633913991695816810634) (lf 136347495645212) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 990906280989720716) (lf 109959619231816) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1693419988264484952) (lf 16443490398) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 29139004465171) (lf 116557561413716) (lf 130855843250256) (lf 29139004465171)) (node (lf 12550824099) (lf 918834391621746740) (lf 12550824099) (lf 12550824099)) (node (lf 16577716439) (lf 123153758814298) (lf 16577716439) (lf 16577716439)) (node (lf 3227925) (lf 122054918258696) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 810731501850624024) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 837769594705231926) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 1130517865075179532) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 91265370996756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 864774695634010119) (lf 936833390794637338) (lf 1597587)) (node (lf 12148121765) (lf 100061598367772) (lf 12148121765) (lf 12148121765)) (node (lf 126457663258818) (lf 954875284074168384) (lf 126457663258818) (lf 126457663258818)) (node (lf 860209) (lf 1103509463061299236) (lf 860209) (lf 860209))) (node (node (lf 385041) (lf 864791193341919286) (lf 7453277332776530870314) (lf 385041)) (node (lf 846771849111306380) (lf 954862088592457780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827023) (lf 13691240538) (lf 1827023) (lf 1827023)) (node (lf 2105533) (lf 1103496271069052996) (lf 2105533) (lf 2105533))) (node (node (lf 84023517546408279848181766) (lf 8456454155) (lf 999903577189843006) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 837768495193604148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 136354877866086) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 675616915825278988) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 1053944577587101720) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 116560447045686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9445746397716005126304) (lf 134704133701652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195211) (lf 1071961172301299732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 116557561364508) (lf 122056528871456) (lf 13221568645)) (node (lf 127005875364007) (lf 105559156588572) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593320968) (lf 1116998268757950528) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2023635) (lf 1130500274902138922) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 102260621656075) (lf 11811881008) (lf 1187857)) (node (lf 16040468655) (lf 105564660023360) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 9150548947436481200212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 134705744511064) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 136355146457208) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 13691682868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 1130494775062216712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7453277316283856453644) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293663) (lf 1008918476918358040) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557105825) (lf 12214845494) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798886) (lf 1130514567211335702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211609) (lf 91269531746326) (lf 3211609) (lf 3211609)))) (node (node (node (lf 110511187370117) (lf 98967590363188) (lf 91270471270436) (lf 110511187370117)) (node (lf 127555161342088) (lf 126457528238108) (lf 127555161342088) (lf 127555161342088)) (node (lf 129206509478091) (lf 1035940077903855688) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147447) (lf 134701986283568) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 1008911876090232843) (lf 127556100358206) (lf 11879456905)) (node (lf 11879686289) (lf 1117010366875762774) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 14362034262) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 10738671752) (lf 819749700382408728) (lf 10738671752) (lf 10738671752)) (node (lf 9224227823600260169882) (lf 98964502954036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 1103512759717183496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 693636807732150292) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954585) (lf 10201284632) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 112162669019194) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 882787996242837526) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 104463939911706) (lf 286739)) (node (lf 15235063971) (lf 864790088797028380) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965060) (lf 126456320278586) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407344877774) (lf 1130534359092019232) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1206980094371930122) (lf 98962086723595) (lf 11140792358) (lf 1206980094371930122)) (node (lf 103915728511147) (lf 1117015860944044060) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 126457259802696) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284712) (lf 16443621486) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46732801155093) (lf 1117009265149542484) (lf 127558247841886) (lf 46732801155093)) (node (lf 169328347856916) (lf 100067638165556) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348821) (lf 1032282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 855758701897170952) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635348) (lf 1053941279052169240) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216672815) (lf 1053947878135300150) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 1130534357749841932) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473729) (lf 11811553300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 83571339624459) (lf 738678305724858400) (lf 872488965)) (node (lf 810742502000967812) (lf 1116992771199516700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 112163071967296) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 100064886997046) (lf 122057199960106) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 12215222326) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1117015866581385312) (lf 6510223433) (lf 6510223433)) (node (lf 1153058959936684220) (lf 1130517869235929162) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 100615985504407) (lf 128657893974112) (lf 8781587038866296668234) (lf 100615985504407)) (node (lf 105015642841255) (lf 864790090541957172) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 16644030584) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 7010456379322219577356) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 864774697379168280) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 963870384271835190) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 138004279394324) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 127550328864788) (lf 3244369) (lf 3244369)))) (node (node (node (lf 882795696314450053) (lf 9328869404) (lf 7674701306558673305632) (lf 882795696314450053)) (node (lf 15637733541) (lf 128655745875996) (lf 15637733541) (lf 15637733541)) (node (lf 15638077641) (lf 9150593972437638709312) (lf 15638077641) (lf 15638077641)) (node (lf 2056371) (lf 1130517867088445482) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 128655343173639) (lf 909823887658270768) (lf 5435957261)) (node (lf 12819226791) (lf 116561924161620) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1117009263874228308) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 1130531064717836382) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 810731499300290584) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629418) (lf 116560312827956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 16442785800) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 9395961868) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732817) (lf 8265096191712208519192) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231151776) (lf 1116992771602710582) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 1130525562327777302) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 7453277321781414592534) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 13691617419) (lf 11006574628) (lf 13490069641)) (node (lf 1342097980609806346) (lf 14227767324) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1053955576127045770) (lf 8265096218100487585864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798679) (lf 1130531061630828592) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 1116998268757737479) (lf 13154058308) (lf 14027202705)) (node (lf 1466419) (lf 15033794656) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 123159664394326) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244301) (lf 7453178234893030866952) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 954857689203769368) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 126455917625396) (lf 12953559221) (lf 12953559221)) (node (lf 105785658223678075989245982) (lf 1130488178260787212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 1044917583901540372) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454617) (lf 8486511163792654336024) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 1130534358689366042) (lf 16712016073) (lf 16712016073)) (node (lf 3285391) (lf 936831191771381782) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 122056126218266) (lf 1138821)) (node (lf 12013887651) (lf 1008905279020367900) (lf 12013887651) (lf 12013887651)) (node (lf 14430101705) (lf 1053968769124974650) (lf 14430101705) (lf 14430101705)) (node (lf 1076488969238724782) (lf 16443015204) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552835717) (lf 12080734260) (lf 7231979452087373643814) (lf 112711552835717)) (node (lf 103915460059277) (lf 16643981340) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879407095882) (lf 1117021363871088712) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140754200461544) (lf 1130517868430622782) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 46732801122309) (lf 14362001419) (lf 882809986475393086) (lf 46732801122309)) (node (lf 1098981675319574692) (lf 7379535397975390371892) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348809) (lf 126458870415456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 8781559980984648679432) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 8265042165009354391606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490641) (lf 134701314785300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 13556596756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 100059182235659) (lf 7453250305681208459296) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 954865381221548060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 116561118134336) (lf 57730333745221) (lf 57730333745221)) (node (lf 1666396739890462770) (lf 1103489671985922086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 128655075401782) (lf 855777393594843178) (lf 1695889)) (node (lf 4228243499) (lf 864793394579767354) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1671294) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640382) (lf 1130534361910591562) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782210711) (lf 15435874315) (lf 1071971067906162768) (lf 118209782210711)) (node (lf 135802505322663) (lf 9150449850652492824628) (lf 135802505322663) (lf 135802505322663)) (node (lf 103971162662587912732344344) (lf 1103458883646619656) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277089) (lf 7453205258689818394636) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 864774699795087384) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1116992771199811638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 7453178242589612261398) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 229387) (lf 7674755349754201849888) (lf 1122313)) (node (lf 11879620745) (lf 954873077803057180) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 12885934144) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056518695862450) (lf 1130531061228175402) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 112163071459339) (lf 1044931877553242160) (lf 3288604689)) (node (lf 1450033) (lf 13691617406) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1008922873220038740) (lf 6107586579) (lf 6107586579)) (node (lf 3449251) (lf 1130534363923857512) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 954846689523630104) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276715) (lf 963869282344288308) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 1103492968507588616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 8781505939988143390732) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293657) (lf 9150539907251877609496) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 864793389076840506) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1130493676758532122) (lf 16577847527) (lf 16577847527)) (node (lf 3539291) (lf 111060741341206) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106507) (lf 123156846174304) (lf 909817290588504100) (lf 106507)) (node (lf 129204361732267) (lf 116556688949276) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 954873080621727816) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 16845881406) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 954873077803057159) (lf 114362765934666) (lf 1812111379)) (node (lf 3959873587) (lf 16644407416) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 136353804124246) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 7453232278088559411208) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1035922482496585752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1116991672091082804) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 1130496974353940492) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 84668301131796) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079192) (lf 15704719384) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459212463387459588) (lf 9150539925943575281722) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1126030764498763978) (lf 1130500274231050272) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3424627) (lf 7010483408616565243930) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204363) (lf 105562444922887) (lf 855768597501820954) (lf 1204363)) (node (lf 1315079680977813508) (lf 98964502642716) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15503843523) (lf 7896107289032050409536) (lf 15503843523) (lf 15503843523)) (node (lf 7449944145) (lf 1130514568150859812) (lf 7449944145) (lf 7449944145))) (node (node (lf 918828891648401546) (lf 98964502642699) (lf 8191264187117543702566) (lf 918828891648401546)) (node (lf 103915460010125) (lf 136355146301468) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 14362968150) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 1103509464806129726) (lf 2056413) (lf 2056413))) (node (node (lf 47832447000599) (lf 123154631229530) (lf 8191264200311683235902) (lf 47832447000599)) (node (lf 1499191) (lf 102266661453876) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1035951068054077536) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 855760899175251980) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 7822257240352062128152) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 112162400583734) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345375905) (lf 2007060) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342661) (lf 15570108436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 105557411463179) (lf 107762877497376) (lf 4630683653)) (node (lf 12282290339) (lf 1116994970222805020) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852041) (lf 117660629778496) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007251) (lf 137999850078246) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 864793387331960843) (lf 1044928579018358826) (lf 1433759)) (node (lf 7449600047) (lf 128655344107578) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 8265105231896812109908) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018049) (lf 1103509466014089296) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386419859607) (lf 16643981323) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1107989974220161190) (lf 109963242962996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1130491476527284232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 8265042148516679974936) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 16442900502) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7453205264187376533526) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959388) (lf 8781559994178788212768) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 109959619084316) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500754599946) (lf 954875284611039304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 1130507971886301232) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 963875879145439243) (lf 111063425695806) (lf 10805715085)) (node (lf 11879702701) (lf 1035944474071318612) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 14228111444) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 909801896485748744) (lf 3178761) (lf 3178761))) (node (node (lf 87971199107208) (lf 128653061226520) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224227824150620029098) (lf 963869284760207412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 137997836812296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 8781559983183671934988) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 117657945423896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1614019) (lf 1053947878403735610) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 16442933274) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 130851950936086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 11543863422) (lf 7453250308979743342630) (lf 1155211)) (node (lf 102816082649251) (lf 1117010363385823260) (lf 102816082649251) (lf 102816082649251)) (node (lf 990906280989769924) (lf 1053959973971345480) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577650871) (lf 16443375696) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 116561923440651) (lf 130855440597066) (lf 14161207443)) (node (lf 12148170899) (lf 15704883326) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856315822162) (lf 1117010363788755030) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455))) (node (node (lf 86871821664394) (lf 7084360455804573614104) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356211759) (lf 837769592289312822) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609909481630) (lf 16845471756) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211583) (lf 11006148628) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 1035911485635477528) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 1008908577555562554) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224444022773874507946) (lf 1130514567882424352) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3408249) (lf 91269800181786) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 765696604954247194) (lf 548869)) (node (lf 11208532131) (lf 136350985551900) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 123157785346106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 1103503965234642976) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 112162266054667) (lf 107763280150566) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 8456454172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 123158724870216) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 16846143582) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122323) (lf 1008922874092453972) (lf 14898937944) (lf 46732801122323)) (node (lf 12550824083) (lf 7822239241346715402292) (lf 12550824083) (lf 12550824083)) (node (lf 14967038103) (lf 15435874394) (lf 14967038103) (lf 14967038103)) (node (lf 3277077) (lf 127552476479496) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 8264952076524132401176) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 7822284278442500816950) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 134699570364428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 11408850964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 954846693215076376) (lf 999883785980543002) (lf 1597603)) (node (lf 11611185285) (lf 1008906378532012060) (lf 11611185285) (lf 11611185285)) (node (lf 126458200129730) (lf 112163071672384) (lf 126458200129730) (lf 126458200129730)) (node (lf 663601) (lf 1130534359360454692) (lf 663601) (lf 663601))) (node (node (lf 385031) (lf 900819990360948790) (lf 792726998811541546) (lf 385031)) (node (lf 846773498580074636) (lf 12081004596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1958095) (lf 15034056800) (lf 1958095) (lf 1958095)) (node (lf 2007261) (lf 134703328460868) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279781031942) (lf 9329164378) (lf 1044939574134636606) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 7379562419573154644020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 15436071014) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 9150422813661565763608) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 9150539923744552026166) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214564843680) (lf 138002668584980) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244363) (lf 111056580591636) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 117653515763723) (lf 127554087092256) (lf 11074117765)) (node (lf 1035927981531652258) (lf 1008911876090232860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399365) (lf 105561572720704) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 16845717546) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 102263910252602) (lf 122057602613296) (lf 1140957193)) (node (lf 11745452199) (lf 954873083708735560) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 963886876946251860) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 134706147213400) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 15704612990) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 7896161325630509187124) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 1130496974085505032) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 104463000387596) (lf 3309863) (lf 3309863))) (node (node (lf 18143888220177) (lf 13691453464) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197630113) (lf 1053968768856539190) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257891) (lf 1130517865746268182) (lf 15638257891) (lf 15638257891)) (node (lf 3227993) (lf 7453232285785140805654) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13490004101) (lf 100067101990966) (lf 107763145932836) (lf 13490004101)) (node (lf 127555161325704) (lf 963886874261880860) (lf 127555161325704) (lf 127555161325704)) (node (lf 129206375243971) (lf 1117004871196672072) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523800679) (lf 138000521166896) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 12885426187) (lf 130854635290686) (lf 14026940553)) (node (lf 106114751766673) (lf 123156845822042) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 128657222484054) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 675614716802023432) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 837764098891923480) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 123157382692916) (lf 12953559227) (lf 12953559227)) (node (lf 105784551419033653416149022) (lf 1130534357481406472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 720658405899026452) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454623) (lf 128653061734424) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 13691732026) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 1130517866014703642) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 909809594007109654) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 111061009776666) (lf 548883)) (node (lf 11476983971) (lf 900818886352863260) (lf 11476983971) (lf 11476983971)) (node (lf 13893181635) (lf 15704997946) (lf 13893181635) (lf 13893181635)) (node (lf 131407344877742) (lf 1130494776941264932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743109) (lf 1008905281906409524) (lf 122056931524646) (lf 95117487743109)) (node (lf 97318390292621) (lf 123153758814236) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 15705112648) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284712) (lf 16846274670) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465157) (lf 116556688949259) (lf 130856782774366) (lf 29139004465157)) (node (lf 1387137825643986964) (lf 9150404814656219037748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 128658296324186) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 8781505937789120135176) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 9150395792063801491480) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216672799) (lf 9150449851752004452406) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401054597152) (lf 137999044263956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506497) (lf 96762929217556) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 11543863324) (lf 91270202834976) (lf 1409359877)) (node (lf 1368103) (lf 100064014286876) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 7896161332227578953792) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 16443031590) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 127554758180906) (lf 1187979)) (node (lf 4228259887) (lf 1035927981396901942) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 15436709990) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975096895) (lf 134703731114058) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 118208171548823) (lf 1117015862219309152) (lf 1044946171204403274) (lf 118208171548823)) (node (lf 105015642841239) (lf 8265006135112823734324) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 1117021365884354662) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 105563317338136) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 1008906378532306998) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913024035) (lf 138004682096660) (lf 6913024035) (lf 6913024035)) (node (lf 3260753) (lf 130849266401300) (lf 3260753) (lf 3260753)))) (node (node (node (lf 73735) (lf 123151744991239) (lf 855771896036704288) (lf 73735)) (node (lf 11879637129) (lf 1116998268757737500) (lf 11879637129) (lf 11879637129)) (node (lf 14027399305) (lf 126456722931776) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 138000118513706) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 128655343837242) (lf 8191264192615101841456) (lf 2214731785)) (node (lf 16040452263) (lf 1671340) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 116556688998484) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 1103512765488545886) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 837753097467166744) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 8486457135990288580660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 16845438984) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 127552744914956) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777233) (lf 116558433779736) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595480224) (lf 7379562422871689527354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257831) (lf 1103509462121775126) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 792716003695263766) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490135177) (lf 116559776407636) (lf 127554355527716) (lf 13490135177)) (node (lf 1342104577880973322) (lf 1035944469373550620) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724082885) (lf 116561655005256) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 1103512762401538096) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 105561572507659) (lf 122058944790596) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 1117015864433901664) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260685) (lf 87970057289736) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 963864888458526744) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 15704948788) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 1130491476795719692) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 10334978068) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 9150593950447406153752) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 954865381624414266) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136355080093896) (lf 1130493677161185312) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 1044917583902081046) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 127553684439066) (lf 1204357)) (node (lf 15235113123) (lf 12080021532) (lf 15235113123) (lf 15235113123)) (node (lf 15503843529) (lf 128655343730746) (lf 15503843529) (lf 15503843529)) (node (lf 909417) (lf 16845668388) (lf 909417) (lf 909417))) (node (node (lf 774698310208405636) (lf 1116991671687872519) (lf 7453340380972290916390) (lf 774698310208405636)) (node (lf 103915728511141) (lf 1032220) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1117002667207360584) (lf 14027448523) (lf 14027448523)) (node (lf 2056427) (lf 134702925807678) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 14362435670) (lf 8781532989073698357310) (lf 83417800140907063963435012)) (node (lf 134153036538034) (lf 7822257255745224917044) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769431) (lf 15705309280) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 1044909887320686600) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 100065759117336) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 109963377180726) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 137999849668628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195205) (lf 13959299092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 100064886702108) (lf 765699903489130528) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 102260621656092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 1053958873922830400) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 1130514568285077542) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 909820589123387434) (lf 1302667)) (node (lf 7449468971) (lf 112162669690938) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 128658297159782) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563509310) (lf 138002668650576) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003801809042) (lf 15436177510) (lf 8560289163674697580624) (lf 819742003801809042)) (node (lf 135802505322647) (lf 864790092957876276) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297584074776) (lf 1130480481410842632) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178789) (lf 720652912099065868) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 918844285347495960) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 100064014581814) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1130494776001740822) (lf 15772442819) (lf 15772442819)) (node (lf 3424597) (lf 693636811892932630) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9739988966106397196292) (lf 1138716) (lf 909815091565248544) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 1008916274136809500) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035209) (lf 1053968769527627840) (lf 128107132035209) (lf 128107132035209)) (node (lf 2040053) (lf 1130534359763107882) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 112163072073792) (lf 1071953475720118320) (lf 5436088337)) (node (lf 4362477615) (lf 963886880033259604) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 126458065109076) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 7453115184498247565320) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421454856) (lf 1008889885857382424) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034719) (lf 1130514566271811592) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 7453367388276404027404) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293649) (lf 954846692342661144) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 8265006138411358617658) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 1130494776270176282) (lf 16040911015) (lf 16040911015)) (node (lf 3211615) (lf 114359276273686) (lf 3211615) (lf 3211615)))) (node (node (node (lf 221195) (lf 1409035) (lf 936838888352776228) (lf 221195)) (node (lf 102815948431523) (lf 1008923970718318620) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 963880277460566088) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 16443277380) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1008916274136809479) (lf 13556711498) (lf 1812127763)) (node (lf 12282405043) (lf 1409150) (lf 12282405043) (lf 12282405043)) (node (lf 134155184283844) (lf 14362329174) (lf 134155184283844) (lf 134155184283844)) (node (lf 3211535) (lf 7453250292487068925960) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 1116987275789402136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 7084387493895012302902) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 1103478675124649996) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440955) (lf 10737680404) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079184) (lf 136349643374616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1459212463588810756) (lf 954865384040333370) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1126030764498763946) (lf 16442982432) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3539315) (lf 7453205266386399789082) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335435) (lf 83572212072472) (lf 8191210137324945391642) (lf 1335435)) (node (lf 160531180961796) (lf 837769590141796380) (lf 160531180961796) (lf 160531180961796)) (node (lf 15503909059) (lf 900825484630753344) (lf 15503909059) (lf 15503909059)) (node (lf 7449944113) (lf 1130517866685792292) (lf 7449944113) (lf 7449944113))) (node (node (lf 139275) (lf 98965375664180) (lf 936839987864404006) (lf 139275)) (node (lf 846773498580123812) (lf 15704506396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695947) (lf 1035945575730430038) (lf 1695947) (lf 1695947)) (node (lf 2056381) (lf 1130531062570352702) (lf 2056381) (lf 2056381))) (node (node (lf 84022336846697872777953286) (lf 737291) (lf 8781560010671462629438) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 8486340042399976734772) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 128657893867616) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 909804095509004300) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 7896044216647034552344) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 13691699254) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942032) (lf 2056212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424585) (lf 15972810772) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630814725) (lf 105562444922908) (lf 111061412429856) (lf 4630814725)) (node (lf 12282355879) (lf 102263037575196) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874249) (lf 9150548936441364922432) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007219) (lf 1130525563401519142) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 112162668757003) (lf 1071950177185234986) (lf 1695903)) (node (lf 11879702699) (lf 102266125140026) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 117661971955796) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248821441) (lf 1130534362313244752) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870386419851410) (lf 16644137080) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1107989974220161174) (lf 9150485879449511854132) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275530) (lf 1103472077786349576) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 126456051843126) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 16845553686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 720658409657204758) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 8455946251) (lf 8560226086891635212320) (lf 9740205143287027277830)) (node (lf 127555161342116) (lf 117661435084828) (lf 127555161342116) (lf 127555161342116)) (node (lf 1486230763019452426) (lf 112163608543304) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523817079) (lf 1103489672657010736) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 105559156588555) (lf 114361960628286) (lf 11879456909)) (node (lf 106114751783085) (lf 1117009267364134996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1035944470984310868) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 74772696432648) (lf 3211529) (lf 3211529))) (node (node (lf 10738671766) (lf 1116976278524887064) (lf 10738671766) (lf 10738671766)) (node (lf 9224227824150620029082) (lf 1008905279020679220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1130525561388253192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 936825694213242892) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 9150548914451132366872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 16845586458) (lf 8121032807) (lf 8121032807)) (node (lf 3342687) (lf 7453340372176197894166) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1269899) (lf 819754091852234763) (lf 96768163708966) (lf 1269899)) (node (lf 129205167055019) (lf 123151745499164) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 9150548940839411433544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117028512710705334) (lf 16846028880) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013756563) (lf 13691347034) (lf 13959364688) (lf 12013756563)) (node (lf 12550856883) (lf 6863008549512073887796) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 15033172058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 111059801817096) (lf 3326223) (lf 3326223))) (node (node (lf 102265185853578) (lf 7379508360984463310872) (lf 102265185853578) (lf 102265185853578)) (node (lf 35738356211743) (lf 102266795671606) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 90165859352596) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 1116976278928293912) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 12482986042) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 1103496268653133856) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 7453277323980437848090) (lf 155655)) (node (lf 11476967587) (lf 819754091852234780) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 9150593969139103825978) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411994831) (lf 1130525562998865952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9887580933094851559428) (lf 954862082686615563) (lf 111061815083046) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 15033171996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 9150593976835685220424) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 16443572328) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29139004497941) (lf 14227767307) (lf 15570108504) (lf 29139004497941)) (node (lf 1482805) (lf 819754094268170292) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 1917018) (lf 16577650839) (lf 16577650839)) (node (lf 3326229) (lf 130851011411976) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 98966247473176) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 864791190053584950) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1130525561656688652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 909820588183601172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 873787397950750852) (lf 10200743947) (lf 1044919782925336602) (lf 873787397950750852)) (node (lf 12148056197) (lf 12214255644) (lf 12148056197) (lf 12148056197)) (node (lf 126458200178888) (lf 1008918479602712640) (lf 126458200178888) (lf 126458200178888)) (node (lf 7047094321) (lf 1130496976098770982) (lf 7047094321) (lf 7047094321))) (node (node (lf 647199) (lf 112162400985142) (lf 111062083518506) (lf 647199)) (node (lf 1433647) (lf 837769597792239670) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1035951073288568928) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 1103509465208782916) (lf 2007229) (lf 2007229))) (node (node (lf 100615582834835) (lf 15033171979) (lf 1071961172301512766) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 918839889179967540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 16644915320) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 837753102030815256) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 954863185017077814) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214430625952) (lf 16442392596) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342667) (lf 114355115524116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 6040027143) (lf 130852622024736) (lf 13221601413)) (node (lf 11879637157) (lf 12885426204) (lf 11879637157) (lf 11879637157)) (node (lf 15638012101) (lf 123158187999296) (lf 15638012101) (lf 15638012101)) (node (lf 2056419) (lf 1130507971483648042) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 12482723851) (lf 127555160834096) (lf 2214731789)) (node (lf 12819226795) (lf 13423181896) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1008922871206723668) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 138004682096728) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 136348771008632) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 954862083089530932) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1103478674856214536) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 111060070252556) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 7896161310237346398232) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305052832) (lf 1035927978309894198) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040927463) (lf 134700241453078) (lf 16040927463) (lf 16040927463)) (node (lf 3277145) (lf 7453250300183650320406) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10268844169) (lf 102266125246522) (lf 111061680865316) (lf 10268844169)) (node (lf 1400875) (lf 116554273030172) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 7896161336625625464904) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800663) (lf 1130525564072607792) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 12886040640) (lf 111063828348996) (lf 11879587985)) (node (lf 12953460881) (lf 1409114) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1117010363385856086) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 8559964864919107715080) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 864785696656195608) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 9150593965840568942644) (lf 12685107381) (lf 12685107381)) (node (lf 105785658228184424664186910) (lf 137998104690700) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3522869) (lf 10066509844) (lf 3522869) (lf 3522869))) (node (node (lf 106113677861009) (lf 83571340165144) (lf 106113677861009) (lf 106113677861009)) (node (lf 1859779) (lf 1035940076964331578) (lf 1859779) (lf 1859779)) (node (lf 16712016103) (lf 1130525562596212762) (lf 16712016103) (lf 16712016103)) (node (lf 3539297) (lf 8191264178321450680342) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 114359544709146) (lf 548899)) (node (lf 12013854883) (lf 954862082686615580) (lf 12013854883) (lf 12013854883)) (node (lf 14430052547) (lf 136351925076026) (lf 14430052547) (lf 14430052547)) (node (lf 131407344681134) (lf 1130496975964553252) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112709673787525) (lf 12080021511) (lf 127554489745446) (lf 112709673787525)) (node (lf 103915460059301) (lf 15435874332) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 136352864600136) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477940) (lf 1130511271360757822) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46731190509573) (lf 116557561708628) (lf 130857453863016) (lf 46731190509573)) (node (lf 169328347742228) (lf 819754096684089396) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882133) (lf 15704506458) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 7674755336560062316552) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 810731504266543128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 864791192469504054) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212113) (lf 137999446966292) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 12751192084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 98959536390155) (lf 7453232291282698944544) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 864793387331960860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 954868680159297600) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 16845684774) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 12214255627) (lf 7231979454286396899370) (lf 1302673)) (node (lf 7449485359) (lf 128655075672118) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1917132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 138002265997386) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782161559) (lf 123153758814219) (lf 1071967769371279434) (lf 118209782161559)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1117019159881777254) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 693631314334793740) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 8486367048604578218008) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 12214550582) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1130488178931875862) (lf 15772475619) (lf 15772475619)) (node (lf 3342673) (lf 84672461881366) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 123151744991243) (lf 8191210140623480274976) (lf 188423)) (node (lf 15637815463) (lf 105561572507676) (lf 15637815463) (lf 15637815463)) (node (lf 15638012041) (lf 15705047104) (lf 15638012041) (lf 15638012041)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 102263037575179) (lf 936845485422542896) (lf 3288473609)) (node (lf 16040583343) (lf 126457528811622) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 123159530176596) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 1130534363252768862) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233365) (lf 864774695634042904) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 9150539922645040398388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 1130507969201946632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 8486457120597125791768) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 918839889582620730) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911075) (lf 1130534358420930582) (lf 16040911075) (lf 16040911075)) (node (lf 3440987) (lf 104463671476246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900803498022609028) (lf 117659288035414) (lf 855774095059959844) (lf 900803498022609028)) (node (lf 10994520702000933650442) (lf 128657088217116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 1053958874459701320) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 1130534360165761072) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 105562445430848) (lf 127556503011396) (lf 1204243)) (node (lf 3959857203) (lf 15436447846) (lf 3959857203) (lf 3959857203)) (node (lf 134155184283858) (lf 126458199326806) (lf 134155184283858) (lf 134155184283858)) (node (lf 3293453) (lf 7453205256490795139080) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 1008900884732313624) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058221) (lf 136351522422836) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162911) (lf 1130493675819008012) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 855768595756695572) (lf 3522871) (lf 3522871))) (node (node (lf 864779649745617040) (lf 1008889887871205400) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1459205866317692932) (lf 8265096210403906191418) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407411765419) (lf 1130494776672829472) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359091) (lf 1071939182068957206) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 7231979445490303877146) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1035926877187244060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909065) (lf 1116994970625966138) (lf 15503909065) (lf 15503909065)) (node (lf 909393) (lf 1130507971080994852) (lf 909393) (lf 909393))) (node (node (lf 918813498284261508) (lf 1116991672963498036) (lf 7674755353052736733222) (lf 918813498284261508)) (node (lf 97318390243469) (lf 1117019159478976540) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 14228750420) (lf 1712335) (lf 1712335)) (node (lf 2056379) (lf 138001460691006) (lf 2056379) (lf 2056379))) (node (node (lf 83418980732527781374738436) (lf 1117010364661170262) (lf 7674755366246876266558) (lf 83418980732527781374738436)) (node (lf 134152566751396) (lf 837768492777685044) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348761) (lf 136354475212896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162395) (lf 675616911396077580) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 9150485880549023481910) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490593) (lf 138000118136852) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227973) (lf 720916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 102258473926663) (lf 7453277327278972731424) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1008908577555300380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056437) (lf 1130517866820010022) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 100064014286859) (lf 936842186887659562) (lf 1433739)) (node (lf 4228243495) (lf 102266124845114) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 126457528434790) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884026638398) (lf 1103503968455868496) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 963857191877664914) (lf 1916939) (lf 1044957166320730200) (lf 963857191877664914)) (node (lf 135801968320663) (lf 7822320306140008218676) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048137830297449857048) (lf 1130485978969063432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195173) (lf 738667310608580620) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 123157516910646) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1130496975025029142) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 8191048005539336503318) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 15703703563) (lf 8191264183819008819232) (lf 79791760533807327459983364)) (node (lf 15637717129) (lf 13422362652) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 128655746383936) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007253) (lf 16443113520) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 954868679756480523) (lf 8560289146082511536176) (lf 5436219409)) (node (lf 4362477585) (lf 1008922876307046484) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 15705210964) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 693629111150739464) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929289) (lf 10200776728) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 117659824472116) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1130517864806744072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 7674755338759085572108) (lf 3244337) (lf 3244337))) (node (node (lf 87045020344130017658339344) (lf 963853889181499416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5570650179) (lf 105565599039546) (lf 5570650179) (lf 5570650179)) (node (lf 16577781927) (lf 1130496975293464602) (lf 16577781927) (lf 16577781927)) (node (lf 3244383) (lf 10067050518) (lf 3244383) (lf 3244383)))) (node (node (node (lf 352267) (lf 15704883339) (lf 999889283538681892) (lf 352267)) (node (lf 129204227498147) (lf 14362001436) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301325) (lf 8265105225299742343240) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781975) (lf 16443326538) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 13422911560) (lf 122059347443786) (lf 10403111059)) (node (lf 12550840499) (lf 128658296897638) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1035945570495938646) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7453277314084833198088) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 94568201568280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 7822257256844736544822) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 1130500272888872972) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 909815090625380372) (lf 3506491) (lf 3506491))) (node (node (lf 8265006124671624741008) (lf 10201579544) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853827) (lf 117660227125306) (lf 117111478853827) (lf 117111478853827)) (node (lf 1126030764498567338) (lf 16845635616) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3252619) (lf 720660608680460314) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 94568201674776) (lf 8781505947684724785178) (lf 1597579)) (node (lf 11611185315) (lf 864791188308672540) (lf 11611185315) (lf 11611185315)) (node (lf 15503909071) (lf 109964048269376) (lf 15503909071) (lf 15503909071)) (node (lf 7449747505) (lf 134701180977188) (lf 7449747505) (lf 7449747505))) (node (node (lf 139271) (lf 837769590141796363) (lf 1044926379995103270) (lf 139271)) (node (lf 792728653582860428) (lf 136347898544156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1671258) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 1103512763341062206) (lf 2105589) (lf 2105589))) (node (node (lf 84023517438318590189256710) (lf 15704612954) (lf 936853182003937342) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1053944579466149940) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1117015861346893920) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 76971719688204) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 837753099614896152) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 954863182601158710) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714698912) (lf 138001460477972) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457353) (lf 909831583300042772) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 13690437643) (lf 114359947362336) (lf 9463472261)) (node (lf 15503581351) (lf 900825483422728220) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 1008911876090445888) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 1130531060959739942) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 954865381221548043) (lf 111062486171696) (lf 1695919)) (node (lf 11879702695) (lf 12886310976) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 8486466160781729382484) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303889002688) (lf 134705073340504) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1253401) (lf 1032203) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 900818889976905780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275482) (lf 1130493675550572552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 765688908372852748) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 9150485864056349065240) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 15704965174) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 1130507970141470742) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 7453223278585886048278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731907717) (lf 9329164316) (lf 1044923081460219936) (lf 9731907717)) (node (lf 1044931881714614408) (lf 123158993305628) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1486237360290619402) (lf 1008918480139583560) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8121147495) (lf 1130514568956166192) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 105562445135936) (lf 12751405118) (lf 14026940557)) (node (lf 12953460911) (lf 14362706006) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1117021364676395092) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 1044909887320129544) (lf 3227913) (lf 3227913))) (node (node (lf 10268885128) (lf 83571339657240) (lf 10268885128) (lf 10268885128)) (node (lf 9224227824150619963546) (lf 12080332852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1103509461182251016) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 999876089399148556) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972785569808) (lf 963853891597418520) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 864793391492759610) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 1130507970409906202) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 855766398478565398) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1400971) (lf 819754097556504628) (lf 7453277330577507614758) (lf 1400971)) (node (lf 129205167022243) (lf 737308) (lf 129205167022243) (lf 129205167022243)) (node (lf 990906280989769868) (lf 963880279876485192) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 2007128) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 13691347070) (lf 122059750096976) (lf 14161240211)) (node (lf 12282388643) (lf 7084369478396991160372) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 128657893621850) (lf 14967038163) (lf 14967038163)) (node (lf 3178773) (lf 114358336749576) (lf 3178773) (lf 3178773))) (node (node (lf 102264984453258) (lf 7822230218754297856024) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823350956087) (lf 1053944579600367670) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 1103489670241091596) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 11140382740) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 98967589650460) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 128655343435834) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523735143) (lf 1130517866417356832) (lf 8523735143) (lf 8523735143)) (node (lf 3449251) (lf 747682206444732442) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3792004ce8d252e1b0c934923d05961a5c74481ad07520eb41988e591af60ebc00484850916124491180c101d207b42bb8eb8a4471a5443b4e8985961a7434c869707a20e941d4831b066206ec0d98e5900ee36f430e922304a23a22004c0770192002294bc6c324d248f4722529580aa000408e5293810a0b64374929190121d5293cc08124ef125406046c3a4f20b2c03d92771d1a1a7434c86970d86064c0dd81b7036606b41e883a5063609246de8e59251e488a3adc75b01554a2e3fb870ca5031c3493fc7f70ded488e6a6804f055e033c6fb8ddd24fe051c07a875b8df2467408e46c38596488c93c807b24ee3a3434e86990d2e0ea41d680c1075e0f4419892390d851b46368875a8d871b0c9458d6122ce4a040ce861f1b894a0630f8de49ac335846f381a51b5d35860ce81a11b951b0e72c928f090a00240678249049618746b04009855e0b6491887530012013c36192811b6d4a3e03a80771bad49e6165807b24ee3a3434b927907520eb41d783312446030491c8e451b7a39646ee82b5033a01d4242804f2462035c946c4971cf94a2e6ec819d1b714a264038708a4f3385493c8e58a4af013c92b5287809e00bc0668147250b0154917c0ab245e1b6a93cce8d059601ec93b8e4503fe06b40d981b70376064c05e869d053a49e2941c2d90ea61b0c940c74704d549fe6de8e85009e1244055527980f61a5430f8dbd1cfa013c93c92431cf149f630e8e52a4f71fac38e5279856a01dc34a848f15d209ac3a486c70dea02ac0698dd10a76381a911c69d0d321a5c05780db244549de34b8695041a0a1a93ac3af06360e92925d24b0e7948ee91692311d7a48ac91d5273833a0472938c2cb067d49be16c91a9045d49b6403873ca4d7202438c52698d3a1a5c34a82a1054a01fc1639264a4cf0a94932c207050d498e38c926190121bd292fc1ad0d2e0b0492ec3bf0751496e39681d88d9703d402786caa4b348bc396525781ea02ac365c6f30dea1bdc36186c70d961cb438c870d03b205cc2a7811ea4ab011404a5253845e494638787eb0e85493e08e8055249b1c24925c8070db54926397924790121c02922c44d00dd48f634b869500fe48f2921c46f08d1464e0409192a4831b443a2523f8e8a02ac36886fa83031a5c0c0523d858e0a0a91dd1671d9d48e634b923780fa05f291ac07d030148ce101822e830303dc0c0523185b202ac3a9922f900e1bca916c69501ae0b643a986c30de602ac24392289b5b060c6d6522b8d2a1234914d1ad1d65489e057922581620eb2911c3d10751488632e86b3243f4534341521d80fa06028dcc1bb094615ea8a8c65d22a10e9e2ee8aee874b0e9c05d83a48edf14ac25585e3237113b632b83fb0a9613b236bc6d70edd47868f087708d1f195c347521b841e0844329521989ca1edc34386d58daa200a90bd1ef0db31b64406521580ce0582909c1c90b1148461a686310a7d483e097833ea41b05ac0c5520b8f6e0bbc36a87650615482632e86b4a39347243b85207861648163fd875f90161d7a8ffc65923fd1b4e3fe86d324071e241da46d98db21fe4343520185a60ed28ffc2f5062947f605f8578a3f719d48eb51f98c620c2a8fbc65d0d0d47d636c8784a3e71ed427251f1899614fa8f7c6690d6947b61db832523d71e143b4c80f0ed1476e32a91daa3d3161c8f3c7b310161f7a8f2c4cf0a7d478e40691e1901e1d728efc2ed0615477632b91db85ee0c528ecc11b0649475e35d91d58caa1a3a3f9c7f30c65474e39387b58ffe1ed28e8c7cb101e1c8a38ac6d50e29473e3d891cd901e1f2a8e5c7cb2393203c3fc51c78da61db419251c58f621eee40787baa3871c9c3b0c7ff0ec1470601080230b7146fe08d84fca37b0b1c14051bb8996134c1f680110f26201c36051b98d0646de2c384c58ffa1ffc3f044bb897602cc26251b58412081c8d351b3840e0a3c14051b18a0a13fc08051af8d421aa42a381f303e206b41e4517387c645ca8d6c081093a0f8c23551ab9962177465646938d721a4a8d4c73d100e1d4a1b0c69706d20d828d3c69706c1469625181b90a0a15ca8d1c36d0d55468605980bd03e1467e2118677084146763f5870e8b97108c2e2c5c50b96194a8cdc36705ee0c4a8ccc1af0aed465e05c8026841708241058652a32b12742105193893e11aa8c8c0e10356055c0f7518f894e03028c6c54908fd462e320864d0a1146260d78572a30f1aec34951858ce21a428c1c0e10356055c0f841f98a92120a0f9c1f9015e07ca560cac106d22f728c0c6550d2545fe2ca8499098545f605d81f4a2f71a5434b8c14a2f30f0c8bbc0e705d145d61618610a2e7020424e8466a2e31a6434d85a6a2df166c2cc86aa8b27164c2c786aaa2db355429d8d5ca2d7142433b9168a2c302041ee9160a2d3125c222857587b6108a2b8c575017a15c28aec49722b9459e0d78595093215da8b2c497089a108a8b1c0e508a201ba8b0c46d092a119a8afc497089a10828aec44d0985456e10682808c77192431d91598a921aaa8abc6510c86090419f51558abe151424786b0a2a712cc25c80c0a2a31a148a7c6b3229b1fe48a5c80f10194526330851d0d0d451e07f817aa28b198c343514389ae136401351418c5a0c2289fc2f306ea0d2a89ec20d058a091289dc54f099e14f2655c4ab1955) (ReplayFast.packedGroup 6 0x51c066935f032602f405d804d0d2a07f4927929505721f6c6f5874504654de60c9938326f2051c066804d266a1c2440386db26fa35dc0158054a707051c06682ab249d4df6026814703264cd438787eb0e861c2440386db019a02f405d869526fa493c02a82b9000600bc9bf8233846616ec3095381830a02129bfce55267a38929bec147032603349bdc2b1249d4de6026814703264de499a8709100e1b6c38787eb0e86051c0668193017a02ec0268695249e015415582b10572000c017926504664d2c2dd86131ca94de60a380cd26be064c05d924f05560ac46ec934b1bad4a160269284a6ef0acc1548e5aa6eb02f405d8695091e3b3c9b9c5d50c25363634a8d8ca6e30aec72a536f8d2a4db68d68e90a50f4a1c7075297817602d434a8697246608bc94b8df0a49f013494a87db0e8a08bc0058003249d4a5602686e30e224a529b5c491245549fe93f8234a6d3183c70553678d2e2ed41bc8b7aa6cb46b46fd536381560e449b0c6f90eff1fac3bf4ded9be24cf46f65259815649640ee535f82ca05f29aec60f1b9d4d6e9a58d68a6b31a5424691ad1b854d5e24680aaa6ab396c18f8db8a6a74a2c38d5351a6022f6a9a7c7db0e9d499634a86971c22390c03f9264a69b4d346f5533d840e4cf29a6c3471ca91e060cf80750f011e5e3fb8796a69701ec34a8697051a0a0a9a4c695090a4b5c72093478586183a3c0c38f02e21e043ed871ea53f4a7c05553458dea02aa931c3470156498c0b853439c860d1c72d534180fe274299fca6f077535ee0c292551af54cf634a869700fe0a24142533ba5b6075a6adcdc91ab54bae323863f0d2a4baa99cc04d018a021402b9337a5b21baa99ac0f502394cce1a38268a663133c2a7853ea65f0b041d4532d80ee09a2995c3790769274634a869713a14ca6408877390161dca993c04d019a065c0eb811d264b4a2c39853238fd61d32990c7af0f061bc298fc085263b1d3c3ed86eea63719742a9876ea4ab01ec06e829724a94c660f585a694df1ff43c449d1841a0b14143495b92b6041c0858a6e92b72744088895a9c071f6c3674dc99b9236c40a98d369b93052c0a48d3a9ab7372470181471ab54c5e265852924311b5636a87b6a62b13142c453138cba1a12988c8110f9b202c3e647fd8ffe1ff25e4c6fb01551efe3df87e510291ece40587b2955f0bbc185417d955e2f246ee817d1ce547d63078ea083030a1c723417d830247d434e86990d2e4c44989817d25f94c4e325863f06794c46325863f261b0cf4980c3af0d2a1a5c5c5931122f54bf634a869717162f6a8fac69d0d2a01fc03d82a110ed363e02886950d2e48cc11792971bad2f265578d8f25e23762557c64b0c7e1a5434b8aaf25fe2f246ee8181260206cc1d4833f05c2090430692fd15ed2f2634a8d28955f4c3434a8aaf1bbe2f241bc8d2897934c345578ddf17920b845c582db0c9618fc8fa8241067547d634a860d258a37aa5e4c69515e12e2e34a8b8b06ea0e1c62b4b8b8d2a2f241bc8b8a8ee30ed48fa877095f70b845784aaf83024c34325863f0d2a0cf498982e115f64c5455753138c9618fc19e930d0d2a4c4c5c58c57262b0e1c73953138c9618fc19e930d0d2a39cc1bc837517914c36325863f0d2a1a5c8bd8abb05c20b6c5ed93131bba060419e930ca5d74bac2ec53138d2e0ea40d98ddca6230dfc5bf530fa40a0c22986cb7f06fe39ca985c26f0e961fdc3a09269261316ec3054d8f9b1e3962983c6670aae1ad2982c2ef06114c0e748848f1d414c0634b92ff03660eb20bec3cd035205f20c0c1b103014bfe16782c125654bf62ff8e8c9b1f06cc0c0864b0c7e1a5434b82d325660b3c1d68d8f067d4bee179838706994be634a82cf25ef126c307480d901e203490447018e02202436e516d85de0d343b8880f0ff21a1269cd16d1a714bd634a92f3894e183a978c2d325664bbe16792ed8d2a4bae252860ea5d31a5430752e789360302972c2a90556389a6c7c2410c19363624692d49ad7036494e4d679b1e36346b381831ad536360c481851b19363e6c78dd1030e35b2971c0bd0c1d478617791e0a5834b046d781951b61498613580ab24c21d223a3c8070e8d4b8634a91ad1c914b7e0158086a5bb1fdc3a052db8e624b663fb86dea577014495d52d78d2a123c96ad1ad1c694b4e02780ab25020492968c0d70155478618491e106994b3e4078770a59b080c74452cb817a0eb2964c69523594b1e06980cf1a754b1634a8c550bfe315a961d2050d094b060cb819d1ba14afe27c8ce4a57b187c73e4bc58d2a2f242ff8bc4a57700b402a52b9a40e1a1295bc6970c9618fc0d6833f07594ad640486e8a5673a34958c6191cb14abe9218eb8a55b490c6c352ab801e1182363c07700a21b1a954c73f254f20243a4527fa4fe1d02952c05124d14a8e03d80df01291b1e10186c724d14a860ca81850156021c94fc6f3100e1b9a94ec07b007e0252609c6970d2a304a91cc49524714a6e37b80aa8e7b1cf493452998c3e38da94bc1fb050d49a61018230a487128c361523980f61a5492152238bfe343a744c22f0d8f1cfc363874904d5379634a848f1ac346b472f418180fa0602361c5050af500267468697059600240c983a9075a0cc472c86990d3a0f440c986c322ce48e46b046c38326187c6e2819d2472)) (q (ReplayFast.packedGroup 6 0x2de634a86970d5e0d1c60a43d7846606ac0db831d26be02ec34a8697019a033c06280d11ba237e47038df31ada37fc9a592391be237ec1a3853b17fd08ce18e823326be064c05d80b5009a1a5434b8daf1b6a372c03a8b7926b20f5c6db8287004a47d46e782b9175a158c06780c526b636e25d6c0bd0c7e19242dd85090851158e91f823087af08cc05e80bb0d2a4d741198db505620c746e5935916f24d7c6d78075032602ec02686952592370c29d8d0f0d5e36fc95b8db1019a498218ec233037206ec6df864b0c7e0d0c9808233037236d45bc935f1b5e01d40dd8dbf056e06bc6d880cd0c9618fc1a18193017a02ec026869507ae08c42dd85630c2636e46e791ad1b86123c05586f30dea201c40486e70e920c749998db68ac736fc34e869905a6158a5bcc0bb016a1a5434b81fb04060a1c6db43d7846606e40dd8dbf035e192c31f83430d3a1a641eb8563879a4bf21ebc1b904664d7c6d780751b6a06ec6df82b70e8a1f6c3a087f70e961bbc18e8db70723080c999431da6be06e46d78075035e36c406680bb2696374c6b442338c9618fc08c82331c5e0c741eb8373063e0d0c6c68d9f0ac6031470b837302324d7c0de8e8501ea0c7c15b80bb016a013434a869716f20d1c1c8822f03f607f414392651c1e49546b9439183261d143a087db0fee1c443be81250722155c2ae86cb03ca2eb22b1c31f1b1a03d403a82b7032601349b08e851c2a07f411787450e821f6c3fb86fb0e221df405581250ac60e429b0c193063e0adc6c68075017a02ec0268695035e4a5c3a287db0df602ac9b4923b8d2a123c9b24d9f846638bc18e83d7063e0464325863f06e60d0c6c6804d019e47d46cf8e1724763b3a70bc31f1c2e363291dc075056e1a5434b923b1c9e0d1c5bf523b832602f405d80b50d2a1a5c143802508d648c42478eb09b3f013415b831f019e47d46c680750326367c91d86af09224d8a6c7d3610155363615b935f032602f405d80b50d2a36346c787410fee1df41c886af0c1e37aa70ac0bb16f20d1c9328e45267a38525bcc69716f22dea1ebc3d71ce54d9e05d860ea58b0ae402680cf01561bdc3fb8741046216ec96251f5817a02ec97443d78176046411992b71bed0c76119811926be02ec9b383b3063a377c95b8dd0876706bc0dd8df8863b02ec08c823326ce4e3c1d78e2f017a1a549c891f5030201d40c980bd009a1a5418e8e9301a2122405586f30dea1bdc40388090fee1b6c3d18741046216ec8d68e910a76116c1e980050643108c2158058863b4e4c190831d030203d408c804d07ae08c43a287db25923a4424683b287af02f405d863f0d2a19242dd86131d4216f474e844b0a12109a1d9c0750326013437d86cf0156033c9c383b300221e1c1eb83d90fe3202c3f88632a72706040c9804d272608bc3a287db0e224cd40a58e96a72702f405d869523eb0ae48fa53919c5e08cc08c80bd01761a5434b92b7074a0c6c6cf82b926d1367e02681190326014c6cf538f9d324adc70353678232192c31f837326930d0c9804e17863e0adc08c8193009a014c0d78d9f9ab64cd438787eb0e864a5a6c6cde7035e37425bcc54d023218fc34b8649170615742848b789af71a5c9b3837506fe300a365c697170e31141c38bd28467363471786990d2e08cc18d83a50d3a06fc1e881bb028e03349af8193009a377474280f50d9638546ca86db100e1c2408f84f91d011b2e9af8ddd00ea051c0668193009a4cf46bd8e450d960ac4055848d259239e26cac04d269136366c68147019a4d7c0c9804d1b3e36549c1938f1bbe396c07a9335264e1c240c2880725be35f436d805724aa00bc70b538f8326367c6ca8147019a0adc9274d959b3e4d7c6c681471baa03d46ca9326a7130d1c1c74d9f9b1a367c717537ba5b21d5a706c0f500ea4dec0b84d9fa6be0c7c6ef8075019a04640c980af016a013496f8d9f1d264e24014802b005e00c46be8e171d1e025c92a847326aa3a441558487246136360a380cd02324d7c0c980af016a013434b83af1b1a0c6c1d28e0d063e377c03a92df1b3e3a4c9c48029005600bc0188d7d1c2e3a3c04b925508e64d5474882ab090e4e36917805ca7134d7c6ef80f5037e04640de8147019a064c026869b0d32015c36d88070e12047c27b85a70ae1367e96f935f1bbe03d40df8119037a051c0668193009a4e1c02b86db100e1c2408f84f70ae215f46cf5387815e02d4014802b006235f49c48e8e9b3f4d7c6ef80cd0326013402b86df0fee1cc46cf81d8830302ec05a86950d2e07ec1018180a5bf10ac9c38e9325be3a3c9c5c4351d2d4e1e21d8e96a5bf4d7c6ef80f500ea051c0668193017a02bc0269387023e1c2440386e70e5a367c0ec857d097a11d496f8d7c9b3f060c6cf538988ea025a9c3c0bd09ee4e161ed8420a70303349bec04d00b94dee38d87190fee2024386872f023e4de60ec929589ee15f42b84e0d875e1a5c6c6831b074a38c41ba837f26be375434b8a3d1b2b060c6ca4d8d828e03349af8193009a08cc6ea8075266a1c2438788070fd61b6c37c8d8d01564a547069349805e015294ac0cd015e02d40268055005200ac6b89255012a38ac14892e49ba700ac9c04d8d9b1a38f40dd8e3107624d247154233828e03349af819327064de46ec82331ba64cf49bd8dd68467) (q (ReplayFast.packedGroup 6 0x36b415982b51c423a826d6d3411c8e38848bd416f876606f49af818126824a3c0c9804d01561bd440487190e9236b470681bd076636b437b87f70e1a1bcc403872d037615340c9816f068e37546fc4dad8dee1fdc38686f3100e1cb40dd81812682391c6eb8df0876706f40dc83b323ea36b46eccdeb1c1536b60c09341247e02a40b4816b1bb24d7c9478193017a01340c28dad091e4b246e18d81028e495470d802f03fe09a43a587f70d921b7c386801100ae49941e9842b09ee108291fd2e1091e39521d9c1bd037606049a09363076636ce8bd9358876706f40dd81b926c64d7c0c09341251e064c026869501561bcc37a86f7100e20243fb86db0e5a1d243d1870d1c2e46b46d983b31bf6385422e4db382d205ac0dc81bb1bb24d7c0c09341251e064c02681851b66051c932933509ee0c6c2b8857d03ba051c9af818126824a3c026826f2602000c96f80569b6735a492a8db29c2f4d7c0c09341251e064c02680ab0dee1fdc38686f3100e1cb46ec8e4725c237c46db8e55247e495494341bda6be06049a0928f0326013434b935b26c2385c0de93631d1a0ad405586f30dee201c3fb872d0e1a4b1492b8dcb24ea381a92bd2c503024d049ad935f1c2e4d8c74682b526c24a3c0c986950a7646b46fd8dc3028e495a962c16b26be06049a0928f26c2064c026935b26c63a3415a92c501554d8e0c080bd0176388270bc1811c2e4d8605e80bb0d2a4ba49b593751ba1385e0c0934126b606dc9ae82b3068e4d7c70b52298d2a48a29aec6951d3246b429d8e90a6b74b8429d8e4ea6b3391c15a8ea09bab37540a3937924c949d60a381d724ea4cd2962c6f510121d249af818126824a3c13652b781561bcc40386db00b1383670681709b2f37c40c18d96a52f0d1c0bb8e0d801609a26d9cdb71c1a36ca932c04d028e047a706c1ff04d1375e9af81812682375c0c9804d1c1948fe0c093411be24d7c6eb8193009a35cc0c2922b1c9e38360dc8db7028e4cd4706837503ad48ae357853b150945ee15993709c4b051c7064ddfa5b21eaa6ecc181017a02ec6ef8dd91cb638840044dd99bbe02f405d86951bb237943078e6e9bb306049a08ddf1c860acc9af8dd9068e385e9478193009a385a710c69526e538561598347001e09ba6efc0bd01761a543078dde9bd7123c7124ddf83024d0400483d71c2a4d7c9478193009a1a546ef8e211bd6382c9a681ab035e373c76780f5245602ac37a88090e3205dc29d92289c4301349af81811c2a00249a083d71c42377a712c695247612447124e21a51e1a540be8e211be206bc72786af1a1e14ec9704e2183261a541a3917b0d5e3884136874910121bd4055923b1c4b06bc6e84e21891e385e05586f510121d241364ddfa6824a3c0c983b31bbe391c74c823301561bd440487490f464dbc29d8461001e09aa70ac181017a02ec34a860f001238541d88e729c2b060405e86950176183c00486990d3a06fc1e6934107ae4d7c34b8e171c2a4d345ed4e15a6be06049a0928f0326013470a4e17a6be06049a0928f032601347508e15a462315e34a860318ad37b60a393269bcf051c99a4dd59d3206e46df4daf8de602aa5d6c3b1068e2aca1ebd377055a391a0c0c0bd01761a54307818087230d1c5fd42338d2a12349b64181846606dc0c0831d863a0ae415d8e30863b390415b8ea083030f5c11981ab036e0c749af8193017602d402686950d2e06047208deb1c163a84767922b00ea02ac37988070db60e4472a8287040e38946ca81531d8d0e469af8deb00ea064c026922b01561bd44048749072106061eb8233036e0c749af8695030238f474c8de7175a393c1a38daf1ba7123c6e8d1ad1d6136be5d68e4f04064d7c6f38075032601346c6c0ab1adf1bd4404874904dd2eb69af8de700ea064c05e80bb016a013434a8697050e00940fd820708d63884758802f091e158c05585bb0de6201c6cf418187ae08cc0d581b70d3a1a646b783cd175a36bc6c681811bde38c471a8e2b0d5e374a0c0cdd10d321a740db81ab079a02ec05a86950d2e07ec0fe8181050e49943578df11c92374e1d8853b188937462488193009a01d405586f90fd61f6437b87f70e821a6434e81b703560f342b1822f063637543578dd11ba637ec29d8d7a9bab16ec2488193017a02ec05a86950d2e3a44723853b050e009421484f70bfe15aa6e8c6af1ba60ec46e88d7a9ba701d42488c45258a374629d8e5e9b5f1a6434e8233036e06ac1e6849126be064c05d80b50d2a1a5c6ea8ddf1ba237646eb86af07620a1c47681fb25892eb634c869d046606dc0d58d6f079a12449af819300ee2eb46ea8ddf1ba2376410183b1258935be6b7817c9b3f1b6c1904d6f89220f5c11981ab036e064c05d80b5009a1a5434b807501561bcc37b86f9100e1fdc3f586db0e821f645d68d8d1ade37bc6fc8dfb1be237b4357853b050e36542b58021252e04fc27b831b027135be24883d70326013403a80ab175a363437c87eb0fb21bcc40386db0dce08cc0db80bb1b3e1abc6b7853b1c924d2c6e98d809b3f01d405d8e472696374c6be4d6f87ae064c2b485811c9a02ec9a5933d150a07240c28d951add363605e80bb016a1a5434b845908d6009414392e0975b12441eb8193009a01d405586f510121d2411981b700ea2de4718818104d5) (ReplayFast.packedGroup 6 0x5bc9768ded1c42122c247923f24863aac03f89d11bd6459c96b831f1bf64e0c9b28e5e9c4337b415d819f17f201d40b7804d01561bdc3fb870d1c424d0492184a31b6e15ec07a84f7023e052c7265239a472392a710cded17f24d649b48bf9033e0aec03a804d01561bdc3fb870d1c4238ee0b7804d2486128c6da857b01ea13dc08f814b1c75388615d804d01561bdc3fb870d0de6201c3a9837302de192c31f8e21017e15ec27b92430686399498082d89ccb01349aa8e651b72052c0914e2180fe05bc34e869b0d321a5434b8283050e081c15284a30aee030471080db0b4d4da603f8bf902de4d9615e93638d361a642518577018203ac07385a6a6b30aec03a819f02de389c92184a326b236da9b0c4990af537b65fc92ed06e605bc325863f0d2a1a5c72a8eb300fe27447209361090e490c75e83431b9e459c98080f5063e382c5bf816b1bd94d8672a807f13a239041b9831d033e01d40b792430946373c9acc57b01ea0c7c27b92d2a6971bdc3fb87410de6201c36d8e5500fe27447208373063a05bc02686950d2e4dfc15e81fd1b2a0a1c117813f00420c6c18f81351b9d4bb634a84a725da4d1e166860ea5db05bc253819f25da4c3492181751c4e39346db814b26670c7c927530d855a0adc715530b894e15ec27b819f00ea490c0ba8e27258a36da976c4a725bf1a549a352c581ea0c7c96952bf892e0302943c2bd26952fe65fc8e84a4eb020424a80eb01812fe634a91ad17f148e630f8e42a2f700ac0444a9d8d2a2a725fcc53b22f64afc29d92751c922fe491c527597f245ec29d82bd1cbe1864759517b97f214ec759917b1c920ad49b581a100ea013493a80ab019a033c6fd8e5f24be2de4748527597f214ec759917b1c920ad40d0816f009a1a5c37b87f70e1a1d0491c8e91075a0c6c93a8e35250e00228bdcbf90a763acc9b581a100ea4b148bd8d9ea58b033c0628e5f2696360295fd2ff1d214a1e198925f0766379c6fd4c099d561a6c34c86970b4637ec2c18c089c3701d49994d9f809a1a5434b807f13a20a1c71a802503f6081c15c8e1b015600bc3798563100e16ec6cf5275809a48ca91ccb791d6545ee05c8bf90a763acc9b581a100ea05bc02686950d2e27441438e35004207ec10382b91c3602ac01786f30dee201c3fb86db0e820154117813f063604d41d683b3063e3a425fcc695235a2fe2750d2d90e952fe691c8bf900ea013434a917b09363a8415382cd059238f4727820326153a86750917ba4723ac403a804d0d2a3ae4068848725da02fc15382cd059e0b2471e8e991c9e080c0cf917aa4734bb429d8bf900ea1a548d69238a4af033c0628d76a4730b2416682a7017e01347248e3504061a54985517ba612158a710c69d0d2a1a5c03f8283050e03041038e209d43126c9744bf99d0a2fe49ae82cf0d2a14ec73c84a10c1d33a6167860e97f314ec0b680750d2a1a5c1a3935b00fe2744164828703f633a497b8bf89c43037c1524ce98d2e01fc34a82c9050e0094250846a97f3013434a8eab1c6a12940688489056e184c324c5bb0ac50606153860e82eb1a54164860e82df05f434a869702ea06b40d7816f030219246ea8e988c9305bc34a869717fe06040b78175035e06b40d5863f0d2a19241a38dbf0a124afc74b4181817602f40c092e902de05d40d781ad03564d047238db71c9e39543578bf919d213e47264bf982ea06bc0d5863f0c9214220b7c16f018a034405e92c902ea06bc0d681ab03024d0405d863f0d2e19249ae935b1c420d1c97481bd1d423ac435785091d5e13e45fc4ea182ea06bc0c0816f018a03449a0935b035a4d741a381ab1c42192c31f86950d2e14ec760814b134607849868bda9c430ecc6b492391b89117e7278d731c9614ec91c8e4882eb05bc0668df682df05f49af818126824a3c0c980bd017601340b78175035606b40d78dad26c202ac37a88090e321d243d18e210d2a46b47508e2501ea05dc1a3845e9d431a547238e4f1caa365e3578d0e82eb47d40ba81bb02de1a5434b8d971d4246b46ea93029d43365c05d80bd030205d40dd8dad037205bc9af9341251e064c026869501561bcc37a880710121b6c38c87490f4646b471280f502ee0d1c6fc8e9125be051c230800500ad38966df8dc31c2f38542304d97a3ea02ec05e818102ea06ec6d681b9268248fc70b417583024d040ba91f51d1a0ad47224175a3ea06049b0816f26be4d049478193009a02ac0ba81b726be06049a0928f0326013405586f510121e8c0b78695235a365c00680f508c2370a6cbcdf70d2a46b49af818126824a3c0c9804d01561bdc3fb870d0dea20243d186f3100e1b6c0b78dbd24ca051c27b8d9708c239e26cbc0bd009a0f4c00284210856015a0bac6f510121e8c38c928f03261a546cb817502e600347128347235a11847484e258df21fac3ec8e471be2393c72a86af0ad216047264d978d2a365c706cdd71bb346b422fc45f1d21375e34a86971bab0d1c5ff46fd8dfa02aa0b7d35f03024d049478193017a02ec026816f035a06bc9ae8dad26b64d846e5c0ab0dea20243a4834704d90ece6e5853b1b8506f6767853b245105be0c08193017a02ec34a81bd037606e41d98dad02de37548d68e2126060d1c6f58dd71bb137ae6e7848f1b85375e0268e249bab4d04710923e9b5b)))) (q (q (ReplayFast.packedGroup 6 0x367a70eceb91c9e03ac9584ded833e00240b786af124a15a42be8e1d01820af47258ded0856130a6f6c00900ea37b270ec0eb01ce4da46ff8da5830a48aa39ac19f00ea013405586f510121e8c3a480092696385c914421b833e19240048075009a1a5434b80b9017e129418e80ab0de6201c37386db0e6a125c75c8ebd0d5e300c1a38e4b26d24cf4143802b1c3a07ec6ca821b010a041c6d246499d823894324807502de0134251857b25be13dc18e938ca5cb20243d14e259c4a3b06242848b090e4b7c9144e25833e1924254800900ea05bc026869b0d321a54760857b0aee13dc96f831d01561bd437b88090fee1d243d1870d26fe38ec8d69243258a38942d3935901ce4ac603f82bd018111a604084689d83128c3244deda6da116a324c00900ea013434a8ec122e237b474c8e31034246b474892df063a02ac37986f5100e202436d87a308b60f4c007936d085619228b8c6950912121c6e84ded833e3b04004807502de013434b92df063a02ac37c87eb0fb237b471e8e410d5e300c4928569068e160c7138def057a039c0604ded8d2a46b403a819f009a02ac37a88090f46002434b8ded087645c4958834718064b9476352b18dea20243d1800900ea4ac49a55171885601d40cf804d07a6003c324c649084537b634a91ad0dea20243d1800900ea1a5c6f69171068e300c74692e588c24b928b8c695235a1be43f587d90dea20243d1819f001201d49a591710d5e15a42bf8e4d057a116c6cf5303809a02ac37988070db601640018562a5eb039c0f84ec1801201d40268695090a3b0474c81a1235a1294748831d01561bcc37a880710121b9c3a487a308b6001400792f504d6391a97ad287011235f2760c485001201d402686950d2e067c252831d01561bd440487a3235a385476092b1068e118460192e58d5e3ac2958c4a90d3645c4357845b19464b84943847e9d83013400484a5090a01d40cf831d0156385437c87eb0fb24bd4972843b08561bdc3fb874107a6003c76084f7084a16ec1184ec1833e12142b58ec09c2b1bd4404874900ea4d2c70a92b0a5eb1a5471e8d971c814b9634a91ad0dea20243d180091bda4ac46cb8485001201d48b852b18dea20243d18485001201d422d9228a2e31184758456b8d5e15aa6f6c6f3100e1b6c9b64bf99c4e4a1c6b8439189521a6434d85a300121a5c7678e0b2696160c1c8481d9afa4a1c723400982de2fe46f680090186033406780c501a24e9c9cb93990582497c03d8dff03031264060400997f24ac40c0881d05964bd4004481d83024ac49a093931bda1a5472d91ad27060f5c98193a883034ac40c08bf902de4e4c2bb8ded00a61a5c15f93a325ca0eb4198917101d6356c0b0939b104205ac40e52e5a7264ac415f92e902de2fe42bb8eb51bda4c0c9d852b1a5ca4ebc95853b58e5a07729d9c0f524c94ebe9d78bf902de4e4c2bd864b0c7e1a5c16083ad0a0a0cfa9d7d2e50bfa37b434a93af275746b498152e5a7263a346748bf91bda4e4c0b7857b0aee060496f857d09ee01d40298e311d26396c74b93a7248605d48b392e51b9206546df8e4701ea080c93287090e1e201c3f5872d0e9a07640b5826e83034e4c6f6818127063a3424593ab0012396c15793a8a7574e4c5fc816f0aee0604254869b0d320afc9d5939303024e0c746848b276336b49d4418189522fe40b7939303023a3424593af275a4aca9d7c31d27514eb62bb869b0d324eae92f85a6a7532fe40b793930af613dc6f68075009a4e369218dbf1d2e03d40ce814b250302ac940811e83034e4c34a81811bda4e4c34a8ce9271a46b42438e9099d31a54674538d97f205bc6f68075009a490c6df8e97033a052c21d938ca74f3a4c8b38df8a583059434b8195258237e49d2c33107594e8e8b3925f1d254e8634a846b810211aa9cfc6950d2e304a9c9cbf909324e4c73e4c13982617fc60a539397f2129c30b8e8c97d31a6c041847f0d2a1a5c5f44ded97f205bc325863f0d2a1a5c1b98ded0186033406780c501a24e5c9ca8347273201ec251939b2726459c6f7924306864e746d8539386e61534325863f0d2a1a5c9579373272638da9cec31f16fd4e6e15f80c0a733360c8b38d6ca72f37cc8b38e60a72b4da48b38df1250e35b29b4cd83250e392a9a3ce55250e362a6f6c695235a37b2999c69509164d1c9145275886212ba75ac0810d2a11ac1ee8469057e49d406080dd03f137b66f68347033e2fe403a816f009a4da4242857b0aee13dc2be8eb52486370c75780f50296047c384870d100e1fdc396871b02e24ccc9c18eb309163aac8b38dfb03ba06141d88d811cbe01ec15f9362a667370c15993331c693ad65fc8ded26d212141a382b3033e01d424784871d6a4e0c9bf870f0fd61d341364eb58d2a1a5c0b784850aee0dcc325863f1d6a4b7c9b78e4124864e4e18f834316fd3ad61b9854d02de1a74325863f0d321a5434b924306864c045ed83cd03d6459c4d1937302963ad29c8c3b117b54e3e02e9387a5b607729c1c695268d4dfe0b784a30af613dc026936f01ea047c0a58ec6a6f30afc9745375a6e2182a9b9d2af1b894dc60268648a6df490c6e752c5833e01d4962536d809a001402c53699bda0acc03a819f009a372a9b2c749068e0acc03a826c9c4312642538ebc9bdb1a548d6819f17f2) (q (ReplayFast.packedGroup 6 0x1a5c1d6831b07520ebc02686951c9601fc4e882871c6e07ec155926e87af3584361821b001201d402686951b5a116c9a083d701561bd440487a31c1a1c643618dad00ea01346b0821b08b64d041eb80ab0df21fac3ec86f70fee1c340048e551c8e392c946856b24fa112c2e684268ad7395400484f71bb215ac2b447198d8636b403a804d1ac2086c22d934107ae02ac37a88090e921c646f38e151bae3a4a70ac00900ea4a5a6f3d3411c96375e24d93829b8745a474747538012375a22dc6c31b5a01d40268dc3063a02ac37988070db6002434a845b1d2638c48d68e910ea645a47478031271601623a9c0ab0dea20243d185bb2556158a22dc6c31b5a01d40268dc3063a02ac37b87f70e1a002422d8e411c76389471e445b8d8636b403a804d1b860c746b080090d2a379c3a985bb244601d402680ab0de6201c36d922908b645a402c8ea9086a3b1a6f3c6951d7a488c3a9c0ab0de6201c3a98d9f063635ec16c4dc38d8636b410d80750d2a12946e193771c2a379c7184e1580ea013405586f510121d2438c8009252d370e2528dc302ea391a6e1c6c31b5a12946b082ad02ea4b847138075009a02ac37a88090f46129400486950c164aac9b84dad833e06549d38dea9ac3086c9598d610d86086c97c8e609ac31b0c10d8e61001201d40268e5b033e36b473782bb01561bd437b88090fee1d243d1870d1ac2370c9a08e171c85370e24b8e5b1cde067c0048e2b1c2a38947334dad8d86086c730849b00121a5434b81751b591b0e36184850916121c914933319d2122c243922922e21214004816f0c9618fc34a86970c1e0b2497091ad24863a4471a83431b8639361a3831f16f5358634a8d608d87086c36192b288b701d402680ab0dea20243d18009000a116a70ac16f0af6141427b8e649bef365c73346c3a5de1b0c6e2c4a527051b0e0b784a51b8a067c0ce86c29b8b37dc25280750d2a371471881750556379c7234dc580ea01346fb82ad01561bd440487a30e32129400486950c1637141a38177001a002c9b8845b25a9371625286950c16183c1648dc50b8e10f47294df7843601d434a8e5b033e12940ba93831c8638ac9868de784064dd26e2c0750d2a389c98493029b5b4d0c5ff43919cb649fc7374331a472395210dc00902de1a5410d82bf066212141c892e926d63a34247922b1d723aac75a8576872312142458487270648a2198c21b057e05bc1c88331033e4b0492f93a31bd50cc61c8821b057e4d04004807502de013434a86971b5a497c1d483ad075e0c6c1988de725d23a346fb82b501561bdc3fb870d245637126fbc16f1c9637c46db80eb028e03d4060932700f606146b94de780ea01347268ec1056a02ac37b87f70e1a125c6e2c04d1bfe379c6e24dad8722086c15f9341001201d40b7804d251a4ba46d680ab0dee1fdc386934d1c2a37dc9a5534d9d2603ac6e480c09bef1a5c6fb534b9caa391c72586af01d62494060528d8946393476087350ad249fe34b83470d5e300a760c4a5092e3af2726c4971c9537de1a38c03118a1abc06080eb1d7936ce253849b1d710e4610d82bf02de36cc1c8819f033a4b0492f86c39bd61b0c6df43918722086c0b782bf0d2e0eb4198831b24be36cc9a086951bee3b021c8cdb304360afc004807502de01346d680ab0dee1fdc38683911c2a3a646e493629c2b4d04004816f0d2a1a5c2b4857b1baa376627b804d0a0a36dc72680f50296047a2b4c6950d2e3754727439180ea01346d9821b057e36b405586f510121e8c00486951c2a37646d9821b057e4d04004816502de1a5c1c880e70182231449286af26990e4637c87eb0fb2153410d934100121a5c1c886af180615a41a385831be138566d99379043536ce10d82bf268205bc34b8db306e6497c1d692c106360cc42528e8d1bef01d40268e45056a02ac37b87f70e1a36f499a81471bed36ce6d984a31bd536ce10d9341094a36cc0048075009a1a5405586f510121e8c6ec821b268212946d98075009a02ac00486950d2e38547128dd50946393a712c6951b2d37ae0cf81a11d31086e10d80091c4a37ac160816f0d2a39f4915c0eb123e03026f5ce25043605bc25493ad1bd53b063078e8c9c4b4a3410d80b9058205bc9b18deb9bda12a492f869b0d32168c6f58e849bdb497c6fb4deb80121a546e9c58319fd367e93f80aa8c930ac4919421b8d2a086c324848525be4eaa324c64904363a4c03a816f009a367c74c93a70932065496f857b063a13dc05586f724861fdc6df870d2765367e324821b1d2603ac718800900ea05bc02681a11b3e4b7c18e80ab0dea20243a48dc901820af4723820304d5372634a891e9b3f192410d8735892e3a4a10dc649001205bc325863f0d2a067c10d84850e6a15dc96f857d235a490c1a18deb1af6367c96b831f1761367e0298ebd26fe3b1c8b387091b92382c40393b48e6b1a5439a936b1ba63b3a39ac48525bd086e0cf8075009a086c25192df063a02ac37b87f70e1a38ec10d86490946067c03a804d02de002496f831d01561bcc403872d0aee15f42bd84f70a9a014c325863f258a4dcc8b39243068636c46ad8d7b03b9086e0cf8075009a192410d92df063a02ac37c87eb0fb21bd440487a30de6201c36d80090d2a1a5c39a8dd50d2a46b40cf807502de38746f692e1057a) (ReplayFast.packedGroup 6 0x1c3c69a456984360c7434d81bd035e4a1c99e82670c9618fc3848343146201d40c986370c8e1a6447e847f04b2176434583b3178a15a43a9831f17d22fe22b4c3871ace2a721d9d1ab1da50c7610d81bd035e192c31f8709068628c418e80af076615a422688c5007e23c60ae806e918b192c31f83430d3a1a6434a8697118a0d1c98083cb17b5231634a8e271ae636dc6f8870f863e061451445698766191c31f86950d2e09642ec8569068e304c7208dcf063e1c3a2b4ce551c4e23c42de8e52837b192c31f8709068628c410d8193017602d432386950d2e15a499e9287050e00940de88c5119709642ec9164918b00246a18d371aca34e46ae831f118906f603a86470c7e23f412c85d9037915a646583470ad21c3a465ce551c4e36dc18f88ca93a300246b28d391aba34ec93f8d45250e369469a4709843606e40d5869d0d3227441e58708950314ec93f8d60946347d410d48f1835e01d40c98e4b1be2389c6db848701aa014418f8d9e8ea71a5c6d88d69030a28c239ac6990d36168c00486971a7235746ab8d3b0b062fea309c7050d950ece0048d45068e184a10dcddd1502086c03f82bd00120ecc6a78e8d01c6030412c8d830e690ece03a8a81043601fc15e9287267a192c31f819f26c62f8c5ff8753068623c412c81bd8d3611fc1d981bd178a0c7c71b861b1c7d06f6720831f037923c6323863f11e106f60de8b9a97ff002447e8d5497c703ac95f4753843601fc34b8695057a0a1c9b18021250e1a74325863f0d320cec09a81570796359c3a98be291fb00246b2848f1a86014447e4be38d2e28b450e8379143d2de607581809503086c2528695057a183a1d9c69b08fe1a5c1d98be319460e1c5cd48fd8012350c6ab8d3f1a6a0adc01a80cb0e334a7c044421b843605f40cf819d1bd6490c6df421b8e3205f410d8e730c9618fc1a188fd1c5e0c7c6de4569950215a493f8e8c950314ec1d9831f1c7923f61a3870f8d2a1a5c5bf461380121a5434b8d43273a34da10dc61302fa192c31f87190686086c0048d451c8e389c6db8e5500a203d418f88cb094615ec27b81250e1e1fac3a182531c1e07f411748f184b21762465ce4f26b623163578bb48c2705f40b782c30e321a6c34c8695118a129430985c711964d8c2bb857b00f6105c23f85a7037e2a049d38e9d1d2e10e447848cb82de0b0c34d88cb01c6030403d847f15024d7447e4a818d2a1a5c1a388cc9197192c31f834300121a5c6a18d371a9e34e472648c58586192c31f834300121a546a28e471c4e36dc071831f094a22cc06047199c8a05f46ad8c091b863914674817d1812490c6ad80e304361a5438c8df926ba3724060881d150206146be4719a48605f494788c511962de438c48cb868e490c07186950d2e123c4658bff119a14ec9b280c11c0e202437a80ab018e20746c348c5868e490c07186971c1606f446280c1103a28d40c28d8a9ac33b3c34d86991ac1370e8c8815701c6192c31f833b026a006c6d6c2df018135862d18d611d793026722869b0d32356c60484a3092e16748c14d838c363a72604cce9251e391492184971b063a447588eb3068e1abc6044d838d321a6c2d184850436360c74c8e3d1c0e3ae402880d51b95360e34a853b251a35846e98df89ac31a5c1a3927f17f6160c7054d5b80121a5434b8d4f068e2ffc9218d3899d3129496f481d81c60b6c94e421b84360acc1588e308437086c723475386361c263658e790e0b14ec74246f7a5d61832361c7eb0e09116e253938283af0ec40eb4391863e0492004c00902f9086e15b8e2682df126c96f400982de086c06180cf01a200241c892571cc201ec95983d7859e4b9a1c8c009043603346f640098436034406780cd00120f5c361845b272e0e44733445b82de002410d80cf018a034422d80c30d2a1bdc6be807b092e030416d8ae88def1d4c361c0090436033c06883d7019a1a5436193971cb637dc73746c38436031440e821b018a0334068939507ae4d1c0b780090d2a1b0c6cb8e1c8d87002410d80cf018a034424b845b8d2a1a5c7308e931baa4da21ebc21b019e002434e869907ae126c96f8e5b1ac205bc1eb849b25be086c061925700f6030416689d087af086c06880c5019e030c0b78e611b060b0c03d8233894a030210dc21b256608cc1eb848519d108ce00486950d2e116c6ea83d704661a549d5423387ae08cc1668695090a183a119c6f708b60f5c05380a9090a1b0c0b7804d00a636b41198e311d3215ec9d391670a0a13dc6df8d5b01ea4994384870f100e1fac36d874300aa49a401885bb1b8536ce92183429b5b002410d8d7b8d3a1a644e88d6187921b2a4e8c64b0c7e0cea3d1c1ef0b411bde22d83d7090a1b0c004816f0c9618fc34a86971d264e0c1a38e37235a3aac2469373255e0c7c1a18b7a8d9735ec365445b87ae086c004816f0d3a192c31f86990d2a116c9b5856b0dee3a34247923f00fe274438c9167079a48ec8d6924306863a441d886ca8e331a546e846f787ae1b0c34a8ebd091e46b4755456b9bca39ba22dc3d702ea391c970848d25da393a0bac48502e90f5e10d92b30d2a0f5c16786c308b64bdc6e28e3688b7358422d82a902de0f5c34b82cf075a0c6c3618075009a1a5491987450fb61bec05581a11b66183a22dcd610d860f5c16792f902de))) (q (ReplayFast.packedGroup 6 0x47216bc02308110b4603e81b516f105be9af816e82eb1a5437b416f9bba39cc0b781bf02ea4d0434e82d105ae07ec1288249053a39e418e845b0722459c95e8e8c872339ac737861b272d0c761a386970ad23a1216bc17526823912168c175049a07ea148c1ab018107ee0048d4c82df39cc34c869d02de0f340ba93410d2a1a5c0fd8e5f1bf623f472441fb8d321a740b783cd02ea4d040fd82d105ae039418e844d092e092414e84bf253a1a6c2408291048245a2198c12702010c769a08e431caa094493e42d782ea05bc34c869d079a07ec9a08249053a35ac34e8175268205bc34c83cd03f618dc31f82510d1a0b44198834705ae090414842d78d3611fc9cf83b285a305d4166816f0d321a741e686952706129c30682410c2507ee9a08009063a35220b7c175001207ec0b78175049a00246b28009268235141a3869d0d324e7c12083cb052105be0ba82bf0d2a4bcc0ba800902de07ee1268d4e82df05d4004816f049a35520b7c17502de09344e8416f82ea4d040b7824d001235141a3873482eb05d40be41db8086458a0bace7302ea06f40ed81fb22ce3a3495e8e5885231a5434b834726a107ee73c829103b605d416881fb1d090b46004864b0c7e3594767853b0d9646441a14291837a28a210dc0c9246107ee34a853b1b2d076e0ba81bd261a1a74325863f0d320f340fd821b1c6a397c6fd80510762034c0ed8eb10372231210dc1fb0d321a740de83cd0c9618fc10d81b906864c0497e421b837a117c3a941fb8d321a740de83cd02ea4c340cf807500121a6c0fd8d551c6a397c7598dfb00a20ec406988cb00fe076c758821b052215dc2d387090e661fac37c8c5701550a46242856a843737ec34a82911b01076e6fd8eb3033e01d434b936b0d5e02ac6228bdf0de605ac403872d03b6160475741fb8d321a740de83cd02ea4c3410d81fb08be0b441c88def1c1628c4540857b09ee0b5c37d4a818932187c6ff4a318c9618fc92188c586864bf237dd23b0df50e4603f930d033e01d4004869b0d320ec406983911c82350c96b88c50aee169c38487330fd61be4055804f248636d2462ce4109324a621c8c0d30762067c03a8391091e15ae02892308723014406983b100fe067c03a80090d361a646b2856b0aee15ec27b85a70e121cc43fb870d26de03d41c847098afa036401f81dd027e025c25a806e8ad701449168e2085a3153498682d1017e15ec27b856b1bde382c91d8d6d01921bee96292431b6115ae1d880d30df635c40c2856a8df715ac0c28d8b091e4b149568d688ad71a54525445f8d321a740de83cd02ea117c37d856b118a1c2471e48c581b200fc462819f00ea034c028930d091e02ac37988070e5a1c241d88a31089a01bc09f81dd0afa4572518c61f1d7123163848ece8df700246b28d3b1a7235741d886af1889117e34c869d079a117c2b5c7091c0d117e34a83b10e12361c148c185149507ee986819f1c5637cc2b580510e12399c22f84a30af613dc0fd92431b724d5407a9253024907ee03f86950d2e07ec0fe828505223842118c0510461117e6bb80c705a202fc2bd84f7258a490c6dc42d180fe1a7434a869724ce0a0a10dc6990d3a06f41e6817505a21bec10d831d08be01ec06c84a30181117e34c869d037a0f34462431d80121a5434b8d4511fa34ea10dc1bd02ea1a6434e83cd0436117c986831d150238f237dc64b0c7e1a5434b93431cde30545ed86af260236cc7334175837a1a7434a86970df601fc1648283050e081c152817501b608cc34a86fb05924b8a0bac6fb037a4c340cf8075146238d472f8dfb00a20ec40698175246128c60de86950df60b24971869d0d2a01fc164869705060a1c10382a5261a067c03a800902ea28c425380c101b22a746a44a318d321a741e6930d033e01d45188a9d01b208ca54ec0091a8634ec9638051076248c2518c0090d361a6434b8d491be6399c06c853b0182126c2d18e610b0630fc5fd83791a051bee34a86fb017a4d9a10dc6990d3a06f41e6845f04351bee37d8e78919739241a38e5f0d3a1a6434a8697079a4e446fd46fb837a1bec4658d7b22ce1c12514c69d0d320f223a6c17704d31c743f5874d04d123f61a39390919706f437d845f0d321a741e688cb068e192c31f86950d2e2f6c921934891971a6434e83cd0d2a1a5c7218df107622f6c325863f1b662e2a462c69d0d2a1a5c15088c50d2a390c6b98df1030a0ec4525470f8df202aa22fc6990d3a06f41e686950d2e1c3c22f83470ea635ec29d93911c0d1d4e3848e6688bf020c254845f1af51c3e34e869705421c3c1a38753119614ec5d68e0691971a5c55b47538d2e37cc6bb8e67030a14ec51a470f9c8635cc6f88e4f030a0ec429d8a428df738bc0de930d033e01d4028870f0ea60d1c1018e5904d21d3c3ed86fb1cfa121c9684753a61a390c72580d70ea523161a38aba8ea7121c985470f80a24c340cf870f068e080c3848eb9090e01d473380d71b191c3e72787098a7635ea2b4c53b156d0c76028819f00ea086c1a382031ade0c747308dff1d72034c9ab431d890e02ac06b80d51be5086e34c869b0b46390c6f88e4f1c960ec429d8583187d06f60be8e731cf228c410d80bb016a192c323863f0d2a1a5c3848343037a06bc18e9287050e00942b488cb00121a546a18d371a76) (q (ReplayFast.packedGroup 6 0x1954349471f8caa461238bc07f23651c2632a91868df703948ae46f581d245fa233c08108cd026603d8098862f196418b45f58d2a17d2143c07f050d0a0603f8280850701fc14146e980fe456a142c07f05090d7634b835c89df195c27745f98d2a17e204bc07b012d025603d8094813701ec04d44f58cae13d2278c65709e113ce32b84f28bef1a542fb45fb8d2a17ea2f9c6950be50c5632c83148633196418c43138cb20c4a346c6550d191a4632a869086c71a5c1b1435f8d2e0d7a1adc69706b51b7e03e914682f701f40bd417f80fa05fa0bac45902e915ae32c919a87270f8c8ca437d80123552190c0091a9102ae86d83930df61c5c05590be84db054c0ec40ab855a02ac1368ffd1e5a400c7fa807304061c7a136c19f04da01443848ef51e7a40cc067802b076206143be826fa6760152136c075055a41ec779902f1e760d1c0678185005615aa055c0ab20063cf483d8ef51f0e1d140c380cf00ea00b495d86dd10121ba404340ab83560ab403b80ab1ee23ff4775802d00a2080c067826b0e961d243fb88090dbe1d043aa874d24660b6409f837d026a008c3a740ab80ee06ac156819f068e09b4101826f0e961fdc0558135027e1d4a055c2ad00ee0d1c101826f0e92202437a874b0fee1d0436f8051033e008c07782691196033c0559269090a16ec47e802d064123f62dd84851e3a00ac19048cb9db6061c76a426d80ee3cec7c080f3030e09b431b81708e2f1c5c85f48c580ea03cc0c181708e2f1c5c85347cb8b0a10ec9c747a78b6a009a3bec15321691dee23a84be8e8b054485a47178e8a1c5c843474580ee0ab437d8393210e080c3a2813f0ea61fdc3a5826f068e40323a9c6df1dfa3e4c3a6c0cf25751d160d58135002a03e41b1874d035637843a2474f80a201dc3a587490fee202436f87410dea016493480ab085616ec24284228e8b036c03d809503de1d141b6829c8e9b036c03d8347012e02540f881ef0d7a15241b686ab0cb2195c31c8da10bf2256c58f474581b601ec04b809503e207bc14d86bd22b11bee37d90be8e7b06ac0ab81348df70e4c84386fb214d1a2e339868a8e6b0ecc3a546fb8df61c5a38fc26b0e9220243aa86ca8e3b1c740c281831e391c7679981871eed021603b834704de1d3c3ed86ef04d2000404246cb855a1b2a38bd00d0e13080c03b82ad068e1c24137470da07a060c7c947098e9220243aa82ad207a1b2e06986ca8df7080c03b82ad01c206ac0ab813501de1bec3848f2d019209ac3a488090eaa0b641d781ee8e13080c15682691e8e1c160c38f9284d301dc0cf834704d205c237dc0e12322460c94e86bd06da0f22379d2910e9115ae98f826c872715ac1c990da8c271d2c3fb87390df50e4e379900720fe428c7e58075033e0d1c07a8051056e080c18f826f0c261d2c3a4874f0fee20243ed870d0ef61c7c34d812527120e4c0b8813f075e071c2ae9037219a03840d781ee8df700d410e46f3a10e429c15686f31f660c7c10186f980ee014474446f3840601dc156834704de1d2c3fb874100a20ab40fd92328d37067c028831f266915ae2b590da80bb014402e84290db616ec403873c80bb015402e803108564e14888461380ea1d322b5c56b0c2641fc83d8ef31ffa3f141568077068e0134067819f01ea1a6c0bb81710df240bc0a383b10de6426c37d874b0e921fdc404870d0e5e499494a81dc8df70ab437b46f381ea01dc379826c8df3033c0268077055a020c0df86f70e961d243fb88090dbe1c3437a86f90156426c2428705023e13dc26791890a7a16543e59099212e203c21d872300ae00b40c846f98e92202437a874b0fee1c3437d46f780ee09b2379c74b0e921fdc404870d0dea1be408f469b868e01dc156869a8ab715742ad8d8f0725184e0fd86128d970ec416c4613856e0144309900300ee4b32309c2b700a201d4365819f056e1bcc851456b8ad61bdc309907f20f63bcc7fe8f3b055a01dc1a380cf04da1d3c3ed86ef22f51bee067804d055a02ac2ad8705023d184e18f86131f651bde2b586f70ad601d40cf86fb20fe41ec7798fc5055a0d1c026826d0e961fdc38693350e0b052c84c46fb833e01d402882b70df63bdc8518fcb1e860d1c10180f5018a00ac137874b0e921fdc40486c90e1a1d0437a8011024a08dc05583d309ee16ec24284288df70adc02880750d960adc0cf86f38de63f1a37cc55b015515ae84a90c9203242c47848f4f055601d410180cf005615ac13546f79ffa3cb48018051056e01cc96646f39dea033c927814b21691b2e1a39233255209b234dc26d0c6f4c8c38e461380ea0adc18f8fcb1dc63f1c79080cf068e080c015826f0ad71d3c3ed86ef0111117e15b8051033e4e2422f92328ad31a8435483c888bf1d043fb877c879f07ec5d88b87176a0de45bd83630c9e17e21e3c3cf0d460f1a0fdd08702fb0c7c7e9417582de0b0434b8175075a02f4323863f0d2a05f468781fb04b2183c2ec85691d1905f60be816f05821a5c0ba83ad03761c120bac16f0582192c31f8697067e06dc1d4817505c248f20bac1fb02de18fc325833f036e490c0be82c10c8e18fc34a825902ea1764746845f0a76343c2b4c5ff1a19117e71e8e4f1d960ac42de86c688b71e0c3d343cd900e1c5a1d9c7f70e7208721c8c0111c061d1218ec0f10282) (ReplayFast.packedGroup 6 0x445c7878f571b3e0d1c8c88299067207ec1af8b7e85bb0b747a38d6b1df9369603b8f4f1eb636861a3819f091636326cfcf0f1ad63d5a3fbc0c500561fda6cbc0c51b1f00ac02a4d8b8e8e1bda6c1c54b0d550f361a382b3079a1d1c6c1800b2659361e1df82c101ba0a5c1744d83868e067c0b84d8187560bf48d34b7f8bee2dfa1ccc399018135f616081bb16f135ee0dd8d609aef076439986cc8c1f183c3084d738b5e17e26b8c4d509d9028605090be87af06dc1eb4d6f863619226b6c1d9010e4ad439740a18142429a6b4c3df080d359e253878a9acb112c1314d61859e463a6aec4a30a0a109a6adc7030dd50286050900c9aaf4df46aacddf095d180696d81d88157128c21040a18142421c055819501a6080c03b82ab00a209ac36392a70b764d1424286010f1643ea514d2d90e064a2c51480569503034c0c4803315011fde3fb80549a9f0bbc1a54d4d810e0ece1d986ea9a93152c2774d45830e021a249c4c90925350e24b84209a7f0c243af8787076934ee2c281d89a73125c25e460f8c1e173c2fc4d378eee1edc29e4d35816202bc1d44d0f804a1012686d325023d340e94486fe99d31e8492d4c5789c2045a60ac14f21e91bbe2fc85b704551b3e1ed842881431b3c0509087019e080c1548f4704d64d3c37787d8982701540158f46978b080c9368747045e4cb418d834507451b3e367903c8c6f05c431b932c8d9f02840679087040601dc05581ad01b61b3c09f8bc498133e4c0a890f497ff082c1154b7ba4961922465d2d900b11b3e0d680cf04060aa43678bad16f609ac1d7874b25b24df406d80091cee43d45ff843b21e5184e08a8613022d1fce3a3826a8d9f419c06782a9156d184e98284cd09271b3c3ae40a1a10e0284249903d1812080c154861311951e2e16786108c2704fc0708613008201bc12b878b089a43ca3c5c62721f1184e10182a91e8e184c8334493a07a028484384931dfa035c06d80ab00f600fc3c58257027e01bc0d686c7089a1fca3c5c0db027e00fc03780d70f151fce89485bd0fe644aa249c0a10156124c8434bf99f263f4c0a290f4892706b406d813f17f1028624980a1181303247a340a1892640f40508efc97ff45bc0fa4bfb8b2a07d25c5c4970851028605581ad00f6030c84380a104ae2e2a5f4d0f90b7a203c87d40a184060aa4135874b25161b1c2dd80d70142014403b8be902ae3e4c7e990f320ce43d40798039023e13e436484f721ee0f4c24c842897d300fc06b80c300de1e2e12e845521e5124e84380ab0f1640f410182a90926232e135934f0dde3b544658be91db5184e309826a97f3080c03b8bc5978a07ba3f9c2cf0465124e10187f3075e0dcc8c882030fe60144154826b0e964a9c94584928fe701dc3f94be98066021a5c5cb8b21f11e2e3c5903c978b0ebc3f9478b8f163bf25d8c3db088e101a5d6c04501b60a6c04a4b9b804203e418a822a8e9f1924928874e8f1702ac8438203055209ac3a5873901b606b403d8f93171643e43c5825720cd2e2e313861d21e60f5c87d478b80720872249c2a900ee0edc7c98fd321ea1e2c079819d023e4d1427c86190c4a124a5bdc2a900ee0b643f9875700064b6402a426f832a060c016826e963f037c23a809895770f6c2034ab783fe00bc1358ea100a92a7601a81ff1503021c98e826a946301dc0ff87f28e6b07fc01c87349453045c286811e93a300d447ec1ff0e6b1cd413543e18f1e0eda1efc3e107be194a462c1a10f41203e16783aa901706b40f748098ed21d723fac1870fe9201e3e385868fdf0aac06480350fdd1ffe07484bc86830d0409b47f78dba1be695a8086868319ec19d40aba10e05bc055831b0682421c0b780ab06361be485347f581e609a237cc20305561be21a0d0c9200e428c159834704064cb43a592dd045d0ce619c86450681156e0d3855a8f9701343e547f385524a0a042c2b301091fbe0399292843701cc10d471980e61c622b1c0510ac51fb6331916c8fd7031c95047e989a246ea134c2b304d11f9606892748fc70adc96247dd80e64ce218ec19706391f6e0cb92648fb301cc8bd46c785621b1a02cc04d00b10156026805480b7013402d4057809a015a0b8c07502e108be028822e811301cc044426b80ee09aa0b9c07502e505de03a817688bb01e422e423780a208da11ac051046904960278124823f013c08f4121809e0482091c04f02450476027811c810f01cc043408b80e6022a230c07908c11a2e32a868a8fa31ffc3f947c98ffe1fa23dec7ff0f791e763ff879c8edb1ffc3b6472590161c92364c7f70d911f163fb87c48e731fdc39c47038fee1c0a3d0c8071b5d1b0640386c08f23201c3d0478f8f221e3a3bcc7910ef11d9e3c887668e571e4439547c78fca1f8a3dbc7e50fa11ebe3f287b68e531f9439444938fda124a3cfc7ed0f3d1b3e40786ce8f071e0c3ee47a98f061f223cdc7830f5d1e563c1879a8e771f6c39d477d8fd61f623aac7eb0f8d1cce3f587328d8b2024362475390121e5239bc8090e6d18ce3fa86328d9f1fbc31944938f52124a008c6cf00211b3636680108d931b2400846c58d8a0042360c6c1002109be066804d04dd0e3e1a3819f05660e3a324c0510c911d3e07a804f24e51d360ca88c48d1f19cc347474986ce476a3a2c36723b91d0603f91bc8d27))))) (q (q (q (ReplayFast.packedGroup 6 0xc76019804f018e1e9c18e92890dcd1e9e0c480868eff16bc2f9473d819200dc38c471da0323e7c0c38f4e8e2300fc04b45a5836248d22cfc5a50d42167a386c7090d2607d2319c163026902ae0d4921c81430f6c28280aa80bb429c02e8c09014218cc02e4705903a4642364c02f00b11a6e2db87a68b9f173c2e986528cdb02ec0f746339f26305481e42dd85820ba2050cefd201a028402e9087027e039c31982dd077e202a319c81d23222fe22cdc3e707ca194a2adc0770566498a1c7c07705660d1c6c641bd8a9211ea02ed0a7201a01740de80c51e8e01740de80a10ab6033481e80d121e6014c0d683bf058201ec06181ef03ea16642cd815f079e12c404d8299071d156e02e81bd01a20274051908721e63e4c079802d0ab6436a1e2c3c507861aaa2adc20300a20d1c996874b25b24b74364805b254a0f4c21585bb0693125c21141bd837a40320bec31f02f906f602e908701420d240de438f9cf239dc355434986923bf41c78f47018e40f21c7c3bf23223d1c38287111fa50d261a48efc870b1f443e7853c8693028c1a4807b05820e140db903d01aa2f8c8794385813a028c81e80d521e6094c8338fd3040603d47c98039070a1d2c13543858406014496e86c9254a0f4c2dd9164869306b41df820304d61d2c96e82590c924a9418d8be883f71dfc1c741bda10e028402e80a303f606f216ec55b21b507ee3868efd0e0a07ec8c8881d0ab63d3a0fdc20304d61d2c86d82dd1fa5017602e90a6810b492c117405da10e0284042805d201a0d240ca819305820ac410181fb070a3ccc01580550db649b43a38649265a0c6c1a283ac899b128c214438583f60d240c982c105620efc26641fb86920e140fd80dd00f606840ca82c10e7a415c25183ce870b06540c982c10562365436d8bc5077e40f21a4c349070913365e286db18250d2615883490db6080c3f943cf836e03021a4cd9524aa419a0fdcd8720cd017604290870142017480c81fb079e13341a486da899b363c79643cf810a0174050908703f60e1615882030d3609aa1a4c2b1040649b43a38649070a4cb20fdc2b124aa2adc7fc405d810a421c050805d01ba039c86d83cf0562080c1a3869b2659059e0dc813480bb021484380a103f6046402e819f0562080c03b80511f3e03cc01680550db61b7493687470d82491c32492a5265a16ac336834902ce045c26686330dae0c9202ed087010a0ac4101805d0d364cb41a38f4f0056015436e92b51a8a3e7a34dc2b100ee01443a592a725b24b749a2805526fa4a942428031005610ac2dd85751ea901760509087010a01740fd461385860ba202ec69b00ba41243098f9e8c6f47ac1da46138562080c03b805101e600b40c180550c6e1b6c36e834924da1b049238649254a16ac3368ab70c25017603d82b1040601dc02881ab1f3e03cc01680550db61e84360848507a60304161805d223a1414248911a8d370ac4101807700a20d1c996874b254e495496c92dd268a365402a937d254a1214018842b0b7615d4838455b84063d1c3fa8f9283f70ac4101855b1fba0d1c996874b25b2365402a8fbf005607ea2adc2b10ab6493c18f90da83f749547904085a10e028404281fb201909a62fc885883f707ec0718efc83f73bf413481fa879b4a2492d4269879a0ac4134871c879b0efc8c882b10e0a2a74388869a83f70f343f183cd1e8e06dc03d81fb032a068482b8d611afa416c829861b04b241620fdc1b705820ac4101805103f51f8e7a3873d05820ac4101807700a207ec05e81bb04d61b1c3a592a70b764a2c9a287e31fce12448ba8fe88fc703d408f90f709f243d239ec195033a3eea1e6c3cd077e4642388c1ad077e0b041588203033a03d431b834507460c6c3a743cd835a0b047e982b1040601440ce8f4703f701dc03d80c1090a4982042d0870562080c050808501c603740738eeb1e123bbc76a83cf068e061431b83cd00021b9c0434085810a40320bec051063a1c449208648810b421c10180a102fa07ec134873d010a3c2239ec2b10e3b2a7412990668d37094c7df426981061c720fdc2030e0a07ec78487f51db507ee86d82b104060d1c134932d01de1d2c96e81fb1ade1cf20fdc1fb0c9105f60be9087037b436c101826901e63e4a0bec0a1210e0ac4101807700a206f43f183cf02fa3c2476a834700f64cb43a592a725164d1434d84851dc603040dc8f110922183c789417d9e8e0f3c158820300ee014413592a7268a436c03d84850182080c158826b0e964b7401f809724aa05f423a82b120ce439c01e88fc82fb05f40dc90f7091243ca0bec17d0c9120761708d6a8fc706f484382b1040601dc02887e31e123b541a3819f00f64cb43a592a725164d1434d848505223b8a3f1d0870562080c03b805101421f8c7a78347033e4cb43a592a725164d1434d84851e4206ac0ab9191018220841e1835e8fc70ac41018d6b04d61d2c94582e12322436c34d8fd28ab7067c0ce8fdc837b421c05081bd1dfa207438e43cf833e065482442dda5161a6a0dec0a1058602ec158820300ee014416e81f516fe16540de8f091e263c441a3819f092236320dec0a1058602ec0fa8595037a0ac403b805123220ce440e8f4f1eb63d64790834703f60f3c248855b0fc52dfe05082c300ee2dfc6d2881d1e1236847894b7f8142) (ReplayFast.packedGroup 6 0x101a47cc30b11df1d9c402868691bf0db41d148b985da041c18548b58a8e3712459c38722a122b63fd875f260922ae05b80b501020eb40b748a789961392452cf631e2e06147b2466f8cde4762451c4c90a221392446c66f0236144408484fd238a139242cc4e510370c2c3b387b8874701ec03f82a0865301ec03f82a284d30e8c05b80b504d20ca41d6801b016a04f4755881b10b50e8e1948269119a006c05a813d016e0e8c42c885b00fa24840b5900a90b302e405b80b5015a020403f8eb30d7215dc0fa860f0bee223442c816b123d223603e901b203a3fcc2c0892a865323341948269119a228c35d888c914702d400d813d04d23acc43c836d00f601fc41e488d916a0e1c4a3487f90e614ac4344329865222e41bc88a284d301fc4668269017202dc040860f0bee22cc1c389448e3b24941c388aa84d309a438e887f0d5201ec03f883d105921fe05a80b7075a206a41ec2e10541206e03d807d1d311c7613488cd0e3a228c354807b00fe219415082a305a608641da87870ebe4c14111887e8e3b09a435488cd023201ec03f82f30cc61c7441e83250eda1e241da82d3054220b238ec8cd10361c72425ce97114d206e33182f302323b6a134c0b5119a02dc134884b0e3a0eb440d48518cc63b8a40dc0b5003604f44558dc5026a3b0403d881b1d2e07ac48188359f42061c7a8481b80f601f480d8f6f1e56240c0c481eb1fe51c76466884b1156198c1798119016e02d403d83a311be0dd475a83251d420d343b9876a84d302d400d813d1b8a233405b807d10a20e8c1348835114605ac45c8379201509a600d80b5026a04fc446826906530dd47674269823209a40b5866305e6020403d807100fe01f438e834d1ede400479587750eee00cc0c4876d0f6e3ad47f9832911b2206c8c882b109961494774853f11de031402b848d0ac248ba134c66305e6020403f8843107a132c1ba83250ed61fc42d48268911b198c17981191d5e20f41ba8ee290a302d400d813d1b8a233409a8119016e214435e81eb0b4e16842a683ad111a22b40b588a51da522b633182f310be0e1c90488a9a38e204a452c07b00fa05ac452890f070e229e7548ff2914b05ac26585250a7e1f4c3bc92fb11f212d447f488d906a22a40b58ed30a4a229c4524851816a006c09e8dc5119a046403d807d10a222344568e92911b006c08c80b5027a37144288eb9111a0dac18c822310e53ae633182f302d6046476a801b016a04f46e283871d5e14844874851906a214442185211dd60dcc75c4eeb8cc60bcc7714ed380f601f47698f72911b01f44288905111a05ac0888f6c9dc70c9434386d710093b6e0b58ed5869a471c3ba4dc38cb2370a769cff703123cba767c38711dd3b2e261847e9d8f154c29f4ec1870e249275ec02b00ae4cdc3ec48098cc60bcc18588090649240e4818521123522b645485211159229e25a88a69d7301fc03e901121520d1c86f4eb58cc60bcc1ba91ec8dab1b542724eb38ce64752466c0b9016e020403f860f0bee23326fcc36d1bf13ac635483d09d5f01ec03e8e929d5719cc8eb4ea99ede06247954ea18306061478d4e9d830e3cd274cd00b1e8a061c7c74e979e8a061481c4e939f2e40440c38f4a823b493408e4213842608543294e918f9a1f7c2c444c181d61302747c2b7034e4a6a746c14b0245026606e828d01313a2633286b29d0b039c0d680c09cf3039c739c1af018139be875843121f939ae7ca84311f21399e25284269ccb125c25f4e61857a0a2472fc2070501396e020806e901b20343fc4e599826451272ad3110a7d394e29d84609c9f10ec2188fe29c9b17541224e4b8d721aaa720c1ad1c8105c60ce80f502e1315e01d8c569c9301fc16380c09c8f033c02a4e4589c214ca380c43509c21c0402b4e4386aa0e92720c2c107551c0638081169c7f03f490e4e3d8d8a1b7271dc04f250138de07881871c6b06740b89353023d38c6101932c9c5701240134e2783fe4cb2172c2e506da024415046f385520b64379932c9c4b0aa40ff826a9c4306c407b813c9c3b128c2134de7893a379a70bc67523a9385606e80989c231d843c44e0f872a0bf41ad4e0d870e485a705c2c10759381e0df85889c07132428584e49bff16246fdc7c7102937e617083d09bef088c1894df38d761aaa6f8c54709e537be39287de9bdb0b1c1d54deb894e18426f3c3e30845102e2d385a107a235f41e54403880600642054de58d7247526f0c5530b11376617b91a68a8b15742a24dd789921ecc2714dd586f20d3a6e9c67b0679374626a84f09b9f155c28a85889b9701b40b14dc985da0dfc1924dc589aa13ba6e1c36b0d5536fe17a83169b7b0dac18a4db98eea1d845574db78cf604bc19e4db584f20d826d9c50f243136c61b9835c9b5f1f7c2c34da58cf604bc2844da18aa615026cfc06d08ad363e26591f30f9d363631883509b0f0b1c1d44d6f8fbe1f843d987fd09ca18ac3434d458c42163260ac3690d55304e53783b6981304440c74bfba59e1c8a5fcc2790be92fa613c835a978b0bbc1a84b7f85c20f2255bc07500e62a760e7818c91fb4cc43e788218ffa1a1a40ec4cb0a85202e03d80db01811fd602380968fc71fd40ce87e28feb1fd47d881a520391fd60d1819f034e3eda3f9c0e917f51f8e0d0819f1fc11b9e0d780e90301)) (q (ReplayFast.packedGroup 6 0x3c028e3c109262d36ce2648db2a0b341640b04df38caa37ca262c58d098a1a228e2c803100a1f1c3c7858d0c4a0eea406c80d0d0d46f61bc8c0ea37717642f28420a3671ebc40189029fc30b841524e038a1604440e78fe11c05468e25a859ca33704446d9c6611b654656287918e9eaf3d5c8a2518f85da04449039144a313185435951879f1e3e743578f98a30b1ff49894e898bfe3a228bfc1a9018145ee3b091dea2e30124152516f821604444aa4a598a3e148452c516d8a3e14846475163839226b28aec1cf0315456e10682c5050d456628f85210a1631f28a3c51f0a1626e2895c515138d44a617182a49c0b4ca43594e019c0215fc2c28e04a23b47e42724e019c02160c75f511b8a3e148459e51178a42148c4c648cb81a2232a706c6691c1944460638d6c8c6706e4319455b833e156a1c7c19f071d1f2e06887ca8b8319942e04e8f80a23a3a136c0cd04d92a061548a809ac301ec6b04fbb81e63eea87dc03501113ae60d08eb89263195c49850f98196021a87bc0eb1cc93a161608e84911b13244464e3581ea38d22a2c4cf0a8909be0a6826e9c370acc70d5003890e400a7fcc1b51ff1439e0da817a9f8b00cc7e248638a92218a767c1b71d9d39361668e4ca1c30dfc8f747f3835e1fca3ecc0c50fb1378e03a869500f246b46f1507f85ee41fa86dc6b91d6543360da86de8dd30b1437450c9808a08aa463c8c7217f01d403b8bc4a163129c851c2c90181426e2ee8684a1330bf419d50978216228a84ac5eb0e1141fe1b3835aa0f7101c7a38404a0e3492c02a50678ca20cfa82dc2f706ce0d7282cc1630275415e25381bb0aed3aa61018ea89817177460550538bba348241ac83520354126088897d0a4a26327e5c95312a214944ae4e9d9f963a747fb4d2f8a8e13ba335c66b0cc2199c69745df8bbe178c6915037967631b40888a56a067323c2ee8c8a9ac303646b0502fa4a2048a80ec1fd056e08ba388c0d90e214066065848b0e3140362d98026a017197490f86b0a00f0f6c6a1500387aa1182800c5c71da53ff601e842f07dd3fe624f85769c8f16d423285f28c1b00b47234205840a0912305c60b017e1832317c2790539170e2ff86b310261db43e483230c5e170a7fac04701293fce28885170a3a33427f4c04308a601ba7f3c1f1125607ba7f1c54b09e5138e26584e29fc31ecc3ef858c8db31b643584fdd8e7e08ba7e9c19701a638ea7e5c18903063cba7e3c3bb0b1a1f1c3c6473b8e760872300c197019a18027e2c189018e021a7dfc67b06853eee0198187022d3ede08b8fb38e061c6a6adc033018e356a300c1470c0201527d8c5651f5f1e0c3894f9f83fa08ba2e0c5ff0b813e1e2ff837f1d113e0633086869eef4cdc04445638406158a7b8c2b125493dbe40693129ecb00d438c4f638292065c0ee4f5b8cc63d6696191de91df23bc5574f578ff63d563af91de8fd701d43f54f518bfe1ac27a7c75f061d3d1e2a58dc49ab706246ad4f438cba1ac277bc1fd1ded3cf61bc920890f721ec3444f3b828216226adc0871ab6045a79ac7530db9219633a88649a7f0bb469f4f338ea60fb2790c5eb0d213c7678081491dc13c5e78b8f1b828e05347b34f179eea050c7dc4f138d6a201e40388149e230dfc8f78f0f876a3c263c788169dfb1d843f04ef78556158a77ac19d033e47b2779c64d0ca2085a777c36906b93bae0fe82b90461232e25788cb0f553ba601f80d900dd3b8e00c801f004a3b6e8a184f08f4b1e5c3d24ed5a32e108a769c4a508453b3e16593a49d9711cc760c3dd08cd3ae629d8176824b067407a81249d5f036c04a4ea9856208da750c0fb0a0204f274cd1530b393a5e07485a09a6f16bc316862b0efe17d422c82671a6e0d2a4a3c9470eed383e1b28e0e97172e2c6868957021629aa686c107022227325c5c987142a04245a549478f6e14fa0c6d1d10319251634b83650d5524c626a867b0ca524ae35e91a292432e2c22b491f8cf6142242cc62b0c5a216248dc1ad1c91240e32e868291ff154c29e42d7802a0b5a455c37f076d21e6040807f1ae521de2ff90e490df19c4432c6bb0d191c76269807b00fe0b84111829e8ae7088c18c44d390ce15cc35e84d323aa21dc040807f0c8217e2269c4d310f115ce26988790ae63aac437457389ee219405c80b7016a01f42b983ad1156404c87083870e3a05ac42f48ab9156246c2ab89249157153c2ae893090e702e4056808100f63b2a438c1eb02b921b60f583d090d712d42d3486980da0582431c08100f6007c00988fe905b17f435944d391562194269886d105a0bcc331807b00fa21a443986bd10d621c41b58863124204440f5887f9eea3db40c28f1890e321cc2a4890290d3020403f85210d0e1fec48f87f10b52207e2fc887689a7219413484d310e201f440f882d02d63ebc08d886f09aa4044298894710d121ee3fd875f155d134e416887102d6134c3fd877310f5134e438816b125625143e9914509a621cc43f851510de13544a3c4ed10d5134e09f8871075e01ec03e857d0d7a07ac0b085a100da1534434853f0a32134c7948ff11f5e031c0cb8d0d03b92516438816b0ef221ee97d887a9257152c435492190c6207c179886d0a52042c18587650f5e139448fc4cb10e1240e040807b003e004c355886b0cae23fe240847f096a) (q (ReplayFast.packedGroup 6 0xe1c5c6533fa1ba161481c4ce78aae339a8f6d1ed26954cf699f933d26ae33429d9c67b09ba0c04329511ba76a4ecc88d53bb97ea4c145a853b9825e0ce29dbcf010fee3d2a702c65106750d3e1bc8e05069d2eee5dd8ba4a76b3254670851f1a3d4ece292852119114e9691f93a50d654ec686f90c3076241029d7c375134d4d2e65d855d198d275e4eb89e10aba27628a3d14726954eb64f393ab8a9e277a9d4cbd1070e2e129d3c37f274b0de45c0539d9886154c625539986020cea8c2c1ad075133de456931299830de47444cb98cbe33da1ccd1851e850e5e1cb839898f732e463d85270a1a277a65cccc513aa146c6394c7b98fe14444e04ad5825e21a2562d39d2732149c2888c7c92d32b14292852912d12b16562853112d5271e2928531138d25b656a850f0a5225b256acad50a3a25aa637cc6f0a4a143c63d4c6f98de14646604c2d983214646164c75997214942878c74997332e428c8c68a74727f42938c94a73f19dc2ec539d9986274c28d8c70a73326fc28689dc95c72b74571851112e94e5e35c8e16a72b02c405783aaa7270f6c212539184c6396c12e51bf8aba46fa6e1c6bd1b854e3e9b88312a71b0dfc1da51bf899e46fa9c5c66709fa1ac29c4cf090d653956333855d099e39543585383816615ea9bfc4b7096203029bcc9e90a3a33aa9bbc5150a5e276a9bad2af201b145465e478181e61e022d8c6770ca616c480647bf87f213ca27ec7bf09f936c63fd87f90f9a452c6d8853e964f2c9c6b88b24901b19744064821a60e2084409537380da098247ec51511f94dc61108227004d4dbe33d920ea6434c84257536da39a47c29b5c5290a1e27629a7d34f0eb94c0626793010a7d4da6387877d0ac94d9e33384cf0aba395435a53658bca1a2a6ffcdff0d69275e2a9855713ad3846708830aa6034c0427e53638bd61a2a9aec54f0b114d6e2cd8428a6b314249a6c4a30aed4d2e9a58c670a2e26da63bd34d18ee14444dd514fa29e1a1a9abc52d18e123f633088fca6ab02f425e535189b6194a9a7d1cd0a7d4d36286852713b14d2e289852d138d4d262ab8f509bdb469c6f6835c9037042c40d534786e63a22968c52925a11b06360879307dd46de8db86869f7f04bc7df4ec789963b1a99fd33f26794d0e29085250a5226ea99fc5230a4e321a88dccd30a5631ca2e1c6690b852eee5dd851f172d2d9e176866306452cf688d8b3d16ce147c5a7511ba67e446c2958b36a67f2ce42928b4897432e842928b92a67b27b44df851f13a547762b89104a2b34cfc8ac91dd2679417e898905f0b0644da9a0d33306b509ee10b827b01814cfe9a19341267d4d0e65d8cd10a3231aa9a0c50f0a4a31da99fcc870a1a33b299eccc30a2631c25adc65d0cc6197c5e34b5396a62d8c2a78b5a96a7155c2a98b52a6770d741af807f26654ce603e807f06bd448629785150a5626e2827d04f0a3a14c463b504f937614644ec504ba09644842c2904ea09716042bf904aa66b413488f858322454cce1818305004d4cb624080df09854c9e08b924903b14c9632e88f89b5f153c6d7913aa3f347e429f53238aae14544038f429e1f3c3c359531f872a426298ec55d1e854c3e2ec930d894a1082985d23f06fe3c3a805c5570a2a402a437c5e710dd4c262f3871ea607155c90953018f7a1f3a97ec5e319194be60e78588a4b7154c92d52f786fe4c1a2d9c6790b66194a979c55d0aa633b28e8c1cf23a14bbe2ae8ceaa5db193c1ad52eba62a1a1a974c51919d54b8e33b86529def034c77b52e1809213ca6d8d20902ca36c2369c6d30d09240e8db8902a5bf0bf41b152d78216139296ac049080d4aa612092a8a5a3042c90c52cd8212263a6c0c17b1b020d7a963c5570d614b1633a833aa4030dcc90052c18a4a148452a52bf8cf20cfa4a8c10b12a14a060788fd2a12f4a048a2481b9036425a95ec5fd247d4aee0f585a0a5670bb418452af8a1e148467552ada54a3462955c36505fa0e541ae52a98cf24262952c5212543044490c529f808a025a94ec5212433216490c52998e561e3c0e7836906c20d6c0b28373153a0ee404182d305414a5e08888591e9d4a56132871105494a4e8fc84e6a523345c2858cf2a51f0f8440b4d8182f6360253ac50f14e94a3632e86651a454a1e1ad9283836605ea940c2ed261d49fe0418a9c982b1a5c60a527d8a321a0a93acaaf06160bb45be5273839e071c4f44fe186da3f82937c16b14ad3d3e7a78686a4d318641da5163a2c6291a933d265190a14c44f452658a5614bc4de5263817a0eaa92fc62b0d69496e2ab8ce2a4af1dd4410c65d1041494e1ba8e589b5f1f346d7524f86e60c8a921c65d248549360df83b69c971954725524ba67e1a1a921c10b262d48fe334837f0d6548f61bc93132392353a902caaf240a4c4a91dc4a105920a1c012846aa47317747a89185a30a204a919d1df245b478c359522b8bc61a0a910c5ff0bba4882914c33d244706c490fc0f702f54866343911d8ff61d7c3d9911ca42f03a42615207a61e1a228fac62307693d463328f50a3e70e8419e428984c60a241304c558bfe3152735ce6b1db147b62a98557197147ae088810b12bd451e2919146a3bb14542958c669e9f3d3c3fd51db899623fa8ecc4dd0ca5475e2a98f6ea3a30eec5378684a33713248cd4e6f9cde) (ReplayFast.packedGroup 6 0x44454954b78d4a195c009808108fe1022a57d4af296b1964a59cb572963044453b54af8cae32f2a56c52913b552ae32b8c6d082e3352a54c6a50d3e4eb625c81e90b4d275e4eb93ad13dd529e2d785f49be7152c6f954a583524bd2a51c65706760cfc0db93c5126204daa50c27506c1343e00b8d0e9b2b033c6ca549f81c207c29e0d3c1004d501e2539406a7cf06d49f3549d809a033c993c2a90e1d2f6e2a98f4289fb199c27e86b48f4b03c40cb932687df1aa4150438f87aa11743d283ee83a30d1c247838f17b607444d1549989aa3692452c38705e60d2a3acd4990eb22292a4dc521212d52660c488a49e4b06240c18f24a9170adc11a4e058c863812a3fc0c500b11bf60cc80d50df94bc624b84268ee344fc1ba87709e53090412e4f1f8a9613d278ecf0911553a5e74b859c9e373c7c7b981851ef1229679881831e511d660c38ff0876700d41d990fa86431ccc3ac408ba8fe522c0458f1b1e39077e97883208117031c45283af0afa077c39792b50115525e00f8404a92303d408f548b837e1af42a385a7288a1682109c213050118060158600914b522c452842b2921525615482d8a927125425f5491916a401aa47c445200d3d8e0158056914b22946974ed7815e02f425f48a5837e031ca3f8163116a06240c280830d7a0ebc2a3857d09b216848668ed71ee600ac0a980570dc21ccc7b181dd114a064c09b548d81f604f2a45c1bf0d7a5062a41c01529055226179834ca90f185436c5485837204eaa3fc1bf0d7a151ca3f80e50b4d3c9e03b80751e4d1bce0ff86f2a907008c202547f8a8e3714a3f548188ea1c42a3fc5470d7a06fc2d385a10932114425f83f91a8551f624c84bea8f71e5437854798cea3c8299ac5eb1dd12926544895903a629220fbc0e1035607da69dc0d51a75412e8259334a8ef49541468216a7b303dc9ec547581c207daa39cd1319aa14846915471893a0f8c214546f8922122c2c34327809e014419346038c061564358546d836e04eaa35c12f02c151a6024822aa8cf1ae434554658ce61a42a31c6231e21208628a8820a8c34efc18a51b38992143c8d984e4a8bf127c2334ad78ca21914284496f95ae25bc290896aa8bb2b74576852312e92b5e297852915ad516e4b68ae28fab15940b9926b0fa937ce34a8df2a8b3130c2318480a8af0e741e3545585c218baa29c2c70759514635485a2a89f01249e9544d8d721a32a25c53b1ff522a633488a923dd49de0d4807d01d249daa24c1f103de15241e246cd87aa00f4366525d835a497295bc04d256d4bce01680f3030603340b992f300ad511e0d284f9279d060607281bb03010b1603f82c50181511622280a0850703cc0ca8172842b0a0c14082150be5510e07b90e68e0300b4380544189c20fb2a1fc0df092a11bc04b943d8032119aa14d4290f0d50ee845831f21bd50e60678058a86f1e5c1f754358b5e2fe27aacf55102150ce8f18aaea8634384a17cf09250150b6312858ca85711642f954298ee6508aa13c16b2661509608891dea8470bbc1a654218a5e5022975c52125d5507e3278641067d38f671e80588dab1b543414be986d22fa2a0ecbf904f24bb280ec36f23fd0e460fe83912039468e2a491a2a4770504a0e45ef8bde48ea6b0c1bb1ac118be1b4862ea1f7032487d50f7889643da9ebc36727ad28a60a28a288eb7013c3ad4ef5832a3bd2824c109209150760cb93cea83710c40188056800701540018230a833151c2d35417838e474a6fbc36f1bed50560888aaea8270dbc3555411827a0bec18a540fa41a50368e18aae9827304c342540b85de502608388f8a3a7132c08484e523a64832a03c2c31cf138467089280a80b01b4097815ea8073e5c78081431fad50062a991ee8fdf430c8358f4b0fde422a9ffc07b010212029fecde7069211ea9fdc13127f34f2428453c1a76a4f029fbc127067d4fd60978da50ca2374a9f9c71b25160492987c67904824c3a9f8c64f0c820cf29a8c23b042d4bce93586dc977715342d0499186f226425c8cb911775339e9798ce71a012f2e5e58c58a45b0bf49b74cb98cf64d42335c66b197130b61bc922d2609306e616850f0a4a306a78bcf171e3a3bb29f7c62d0d69476633b91d8a7db01f403f91a6a7d7436487686af21e14f4e04093d2a7d315dc7fc93e783760d72553c37f06f22a9a9f2c37906994f8e9cf8392a7c34e7c21053df857a0b0c2fa53dd857a0a029aac0af26a94f6e1b99150a7b306c409b50f9806e43e29ebc2f706294f560d880f702694f4e1ee8026a7a302fc14053cf81e2047a9e6c39d26b14f2e1638286a7434e840b743e987d2119a5d0c33f067606dc09b4b91974214ac5c85383815e4e0a29cc7730fe214e41a6478185660d1c3c053c98946108a6e4c6691b912f2e60b837517954a061bc83b686830d0419c4fd3a1be44143579108972f03d47e94b9380f2123c9404b9197222e4c2908b96a74f19e49da865297bb4e9c5ee53c781e2065c71d512187b64efa319c63302b1413e890904ea78b0cfc9e1c0fb0ca54f0633d91d8a77f0be417d8026a76b0bfc9da4b1f808e2c7a564cac915da147c56e53bd837205829dac301004d12f624c84bca6af4d5c4db852f18d54d5e29485211375453e32e914ea24b42ec8928347204d1b6632e86d8a6970b341224bdd97ba)))) (q (q (ReplayFast.packedGroup 6 0x4872a8bc5af0bd94b1635d8865258a093c1e445638562158aa8ac2ed281113a6088920b09d1504e32c9412a5ff1a5c97f83a8aa270fec78f5511864a13e48f7550f837615e2a86c2790bf1542e350847b25461202a84c64f0c820cea4c8c489034e1e82390c991132e0dfc1c3899888c303c41c8c31f0721001624480cb0a7605cc390927b08b61bb42308005010d541e1b591feaa0b182c30884a10bf1540e231877eaa030f6c01354ff8a02194aa7ec02f00b21b6c3a38e24a9f7030400f842284670b0c11954f98b8e17b290dc3db24354b9e07592e68baf17543084429859a17541228429063613dc092422f863e08ba2e8c5d10bae194aa7bc487095d4b9e16192e6a9eb03340a98056a9e70ad413554f1803201baa77c0d1256d53b62528428a9d7039c14854e9890e4f0e1ea845ca75f09341e34e99859a3a6211bc203063e08dc9288124a6af03e49e153538b5e4e9a9a1c07705664a6a715c3e322bd0f7e1ef8e2aa67b06e409b456380ee158a8d4d1a9046936e66dc942282e304949a98170a437111c80051bda67a4d5c9a185310a56272a5eec95312aa14844ae4ac398722f7c62291d3149d21fe294852f199d1d663ac887e957b46f46284ab398660de45f84ab19786314c1ba8c1095532a9c5c4838717ad2a9e1bf837916f926ce4d98aa915660e1c56149b3954e2ac41ba8abc8a0713fc281921a932f26449d789b2840b081413249919322265a5e5cbdd179552fe8a28bc286c30da41b0545d986e29340888b3292df25bca2e4aa3897a27524ffd3b51ba525ae096815e92c304cc48f494992922584500810b13fd25860838109154525264b5894902222582966c147024547ae0d581368eb701dc3ad4ebd8e164a9c70d4a6d818a3af2204c0470cae0f742044a17808e52fa1b0c36103660d6a4c9c1e30b4125664ac8a6d0216285a4c8c991132512f68f592cd143511de06f847709790d4e34a865306a617e2a73cba717ea0dd461c54dfa6e20c5a971c1cf2419244626a92e2920b090413149019202143c29089109203240428a8904a393132428784e49273132c08484e4926b24e4a6f85dd12693c6e8a291c9227d3a7674e8f1a905320a42948908907b02dc05a83ad10793c7678e90e0a9cb020403d847ea9bf24f405c801f0bb6537ca328428a9c701ec03f86a305451d6e159875aa9c319c479054df8ce2176c34854dd86ca4fb238ecdd90e3924e643c8938a9b7183c2fb54d982863e3a708c2ef1c21535e33a8690a9ab01fc03e94d385fa0d82a68c08100fe17e2a67c18503b11a2e350868a907b01ec03f94cf09a60db441e54cf80fe01f4a674b7f86da2dfaa67c36506bd376603f807d06ce3762a5bcde7069211faa5ac369051a0b048d381b3018152be13c83690c5e0a8c06e809685e30de49c4928082070bc4081830aa9270de4a149280a8370b3c2fa5337a66e1f62961c0e11cb548d68c9847a9d3312941484e77835a374a6edd39b0bb1048607881209af3198c96192b2908711bc06f94928df709e470740298052195c32c8b8a84f73a6406040298052210c03094bf295e3a1c32a88430052019c030941b0bda095c12882591c2609ec73a865709c232f213dc0390b761a9431c863d1cea10b473d8e2d1cae107c20e86fb097e01440fe82ab299e4ffc118873f24824ad487d8d7908de39dc03c83d5002203bc07880f3004e36ec6ed827b2469506e73a88430cae1384636507183fa3aee15582309d6f4ad47e24a5598d6044452a40299a96210c014813f295e3adc32a8e871cea17b42dd94bf0b8e173402380491d1638b46bc8e131dd603148384eb79a96210c32b84e1086a31b2700c047176100a6a578657005200b401d8d5f17623542421c06d1086058a6fece011bfa16042c28eb6881311cc2044de988ea1fd26e6c4451bd13626122825a908736246e688429d47068c9e74d8980da10ac09f94af1b123a1c6a58e83089600b402d8e7b0dc215fc3aa85329b13138474384471ce9210e32b8cbd10861954675852119e5210e32b8d89108632f46e6c06d0a0a057a6e0c0d12835210e0368d890b2a210c2be842b027e13846a88ea3005a016c36d9289296a1414a688dc0908736242ca88430afa01b4215813f295e111c6af8ebb005a016c36d86e125121d5429994b70a0a3734a68d3cf014e232aa5bc0bf0c7218d4367823f0bb21824a684d898d4a1a7c2ce84450d4a1a7c2ce94af1b1213846f4c44b1d4d3626352869f0b3a15f4036842b027e52bc29987550dc2112c7538d5f0076016a421c1e3295e1a9434f8657296e534c2ce84b322a6112c405807d1d4e36246f484e1030e210aa69c1e3295218e42ca84a3101603040fc807f010217e465754b783c652a4a5b54d194ee19640888b6ca96f1a9434f844507b61674251880b296e0302a67c6a50d3e53360f1856f0b41532e352869f03c606ec2d054c984b2057aa63c66318252b2632a8657159145b666c916d1a2d531629294c4a97332148b68c6ca95f52bca5c54c58a56333aa61c043157552fe32b8abaa97352e4a6185e3297d530e32b86590a4a40daa60c529137952fe32b8c6c9d3315b474c54bd94e2042c50c54afa95e105ca5f94bd0caa348aa5ec659297a2dac0888a8ea97f1774a5c54738bba51caa5ec6572977177466a54b98caa195c32c8cd916de) (q (ReplayFast.packedGroup 6 0x70451d41c596c6505c4c741c1a416229a0b6c34d069605b40ff8d76806b490c01a8c43186e274c56088eb136205ac265893923a61ec43dc81c1038a4734967872b0ece150c29f94231812557c24683891ec900d6921865d2bae26ac41189a9133205ac265811109ca1ec43dc914b239a4b3c39587670a7e4554a11920d1812557c2b08389006a031c38c55d7820e23bc90c8bd0a487290c5208a4d1416490c4a754bd8d521a9c34e86a31d2e16840d48fe693a7274ca5e8109020e2d3a4e9c9d312ba04444c655d596224bec57f55d3820e2a8aae8c7612b994ca679e93292b39573e169829ea7df57341bc93e5a7de4f92ae6d45d155e2ccaae5cd87053d57261ba9488ab8f0de41ba8a2cab8b28fc28f8a44ab87073c94055c1851645d42fb55bf839e0bc292bd2572b3956f6353869d0ba20d0aaddcab319b556e6248958eaad755ac8fb540da81a559aadbc111135156d651e8bf5254a305a51bc1d3038e28daad9d5b31466042c4a655b38222041c4cd5573839e55cc2c555b197e2509451c55af981a313c9958d28ab5b361c8ad8338ab573e3c81c81411f9d56a63548dc4ab4f1974a1042b7856e0acc83c5433a8663cf2ad2c1832501568e9508a2eab430de440652ad948e04446194ab199b64ab454a4aa995522ac2acfca9116da345469392a519ad56761bc9422a4a32c6c5f88c0514724a946074f71a9120d2ca4892511ee148ce1c39232ab3703f40bf5599870e4c1aacbc38723dd2eae331865d175555be6738d10a99f0654a67555583a6555207bc30101ed4bce0ca92f2845f0adc11752cd832e4b32963c667258d244632b8910a92b0324a4a549d80ee5272323c6390c8d558e0759562aa6b1af4ab755238972548a2c7c5492a6911de2c78476ab2b03ac30947bf8a961efa7b1c0c51ec551fe015947e83ef055c0fb525d85824972a23c145288d0a0e0c182828cd719fc33555938d72468a793c0731e4d564606f8de8a7d3151c27a4a2981e228a29e2c49f27d146fe18093c4a37719c48dd4b9b8cce46fa3e5c1530f952b1600a8b9a8cd7197433549b993722b12435c54910d516ce17f85b2ab1f3ec49e750078726401c23f50a38be617e425290a2840b0814131558d81b61fd2a67c0c7299d52460ce9490866f07841e3432f804600941978135027202ec20e8244865f0cbc19b859aab17013c0d18bc8ab13011c1ee847308090f061de83c10d55419e32190668c8f190432786472741556635d95588e1b1c3482c5555a50229bcaaa4fc7839e3f1a789c5571e25561e3b68322ab0b155cac04f218ce63c82481c61712051b062d686c0a4430e1c9105315a62a3e02ac1c6cf08ad56060e78f1caaff0ffc278557d8bd61a4aabdc66706f24cac78486b4a91b523427755798bfe4542abbc241067130562a48c14aaeb19c48ea55738c4a0ee2ab8c3752912060c72c556f8a8e4aeaab6c1c7229255ae5379280aad305ac1bc9210aacf04440c555659a2205ac54f4d2d8bfe34b2ab1c49b0985558639f92b521f5451e61c8111149d277e662852913bd32ee2fc85f3138f0b2430849b9937214644e349b9937214742948c66937326dc28789b898ef451c63b8c6b1396146c65d526180ee498299fd33f21bd085e13f8216aabf0bbc186555da0f20d1c841555b85960912aacc36b2ab137be9068def26b95566189864523a9484e2a99212aaaf0e54a3dc2fd1b6d20b601b83ed28f6021a314c5a90c5220b42fa55558a5e47da456c8ad23ed554e40b86b4aaa314ac8fb554faa121762aa6c5151f01552e1bc9306a9835304636554985ce0f4236ac4c90cc21b52aa3c19703b155160a78c56a5e705349795449820e042c52053c381ce5122908d209169b20444e7c7730f9a48424c4c48f278519b6058866c92b325644e78109022226224e7c9cf020e2d3204dc0db0135251635e89448de7034c1d883470de53cd679a83f0aa8712542335249829e34ec9248c568e0303cc3804e53891a394a235c49d1bce140432985af08d5550628290d0aa7f02b405a81f4aa7b08ec9b753afa75e0ce290ac1e7242954ee11e839b27714e9e097867b048219dc8ab833f2772192c31e864f073a10749ac93a703d601840b054df8ca2135c26c94dea743166c212520f8cb24efc9d086528cef19dc120920f277204bc91686510c9618f432785091a6a128c0dd841d01824e9c16080612a56096a748c5531d2214faa9cc5f905461284765503399ce347a2efc5df206554de03685e904c954d631a863f12550a160128281050a0b24723553384f20da415140f7872a4aac07b833caa631a5435551e3a566478c91f51f382560bf48f94fe388023f8aa97c36b063154b63508482a99b1a8c35494ccaa5701040af5529a1c642b41a39014aa4f197468555259a6a0f3aa91c1e90b3d3fce084810b1425330e6618a67020e2d1a661c109021628424c5cff3198614a42978cba92b7256c4c54e738102127c7394cc39fe6330c6765521896a07e2661cff30a46330aa8fc1a902f554761b283caa80706a4a4f536b8bea2bc290ec6a9079544ae89589ed13a6142c4ee4f679ece546c33d8dd30a120bf418081b524393d9e7b3833d0cf251c27b3c2fd060205fa770d40326d63d9c0a88ee0a6d7052c0a28ed8a25744ac9b589caa2571484895551b8c86194419e551986ca) (ReplayFast.packedGroup 6 0x10a647c8111116a4ea2190d01121be04841c3816b188905de1b4836d155101761b48035299a48dc808805d21861a8c01a86a902ee1684190815702ca04fc14c83479d264eda190c34700ba00d435186a902ee264c74b8165027e15f427b918b0fc608dc19082db092e04fc2be84f7018224d4a6491371f563fb4896853b091a563a1a3c05d006a1a8c35481771326168474b813f0afa13dc1b4836d08d6462c11b925d0643434486584291f99017601a86a30d5205dc4c985a11d2e05942be836906da0c84235918b068e125c11b891b07520b2c02e446b825e0e921a3cfd709ee04fc0ce94910e261e0c1a39104885306842b24321806a1aa435181770b4204fc2be84f706da0c84a1f8293053610a40cf846b0a06159c28390b90aca3f222b3d0771f82159629d848d1f625242283c13f09ee07fc70d874b251652447eb4503a16a41cc7f281ff1d7a5242235c4f702ae43d4156819f1e020134067910500ea14ec24693688853448c88c90b3034214ec24685650fae1df4945949d29223c2c8c88fde86430c8486f43478a7612342b24321806a05dc0b2836906da4fd419091051d2614ec0908a3486430d1c19090f48723087c1128026864300d435181770d4e1a7428383210c9e0f9c8b991a308d50c8635186a913263a5c19043478d4600d4354817713263a5c8c58321a1ea08de351927907c645cc8d691a304e617d4304834882ef05dc7a580350b2a41040ca856d0ade153409f857d06d20db403d829901be0304153815d025e0e949d8954103f3034c16c832103b90486ae38121149d05de2ca80350afa05da0bec67b24e227fa0bbc13f208206140ca911100663e5a0b8c0b7075104861c38a1e806b22d401a85050241049666189c90222260a090c369006a15bc91b836f02e213dc1b686a90d4604841d28d350752361c160831b03de0a9c16785a71d3a50fc2fb812503a205dc0b58cc313c904967bc8f731ed23e347d68fa500ea065407a80d3091e4b4a090c369006a15bc91b856d06de07e40b884f706da1aa4353869d0d4604842d381bf1fce030c07080db01ce20d411b8f731ed23b7478c817d1f060c7c6518124846f07441bc8237020e56da11bcb2b12f6474c59441d18ace56cc4bc417d8d4e1a747b98f691f1a3e9c76e8f19033e013c156802b0f463e9480c87d91f5a1bac945850307c610a2090c369246e0dbc27b836d22ce3a7403d943f05260a6c14c959101be03041538121059a17dc0be8f791ee63e847b48fad1efa3e947c4804f03fe07420bec1770306413481a83470ace268a0bbcff71f6a4084804902902822e4a090c12102ee3fdc7da901b200a05f47ff417780ea060c0798fbd209a415481590512062013c1ea8039072104867bc8f731f423df47c486f31f1900d61b781f902e213dc1b4836d0d521a8ca5e859d0b420e2433680bd035606b401a817700ea04847ef8835009e03d4a48943f05260a6cac8919d223242cc837911303fe1b32090c36d06d207e4a5e86a30d5216742d0866d071202f40d581ad06de05c401a817723162b5c390831b0cf60d0c2eb81211f52061c7af943f0be6256a090c4f70d5e3eb47f7818701e204847b0870b287e0a4c935912f217a0d1c75c417795ae409480d86af0e4240a433d85d7068500d635486a30b420e240d681bf006a409480d8f730d5a1abc08381090ace0bc459440358d521a8c2d08389035606b40c9859d09ee05dc0b58cc31f420de45958eb3006905de2b38fa11ed208dc07a8bd302ee0dfc9f94567820e042458a42379f523da4357853b1f5a3e942f79173235a1194a1f8f89096a52dc15985bb0baa08dc7c141f982e215f427b836f06d20db4354869d0d461e740fc94bd0b3a16841c481bf032606ac0d68ad72316265c083915515863dcc7d08f691f52159c6018bf50a76229c90c8fa50f72305c8b991ad08ca50fc3b3867328ce564ca5b91df0b9a0d0c5c1456786ea05ac0928faf0acd265e4f389a702d6406c4cb89311eca27520fcc79d02e20dbc1b4836d0d521a8c2b7923703f2169c5218a4b1776279c0b58d7722d6574c7b9516b89aa37c26bbd5911d39328e38592b50fb12eee0e38107188a05ac7b94a4b83f24102521c1f906d21e740b8836d17be269c0e381071ef11e8e243871883f305c434e86a70d520dbc3ce856f1fce036c0fc8369182113a60c587270e461d848e691f883f316540df88b52ba6503c66684e907d607e4651479d82e20dbc1b4836d166a2d8c4c78b23038e474c45a8b5082e30dbc1b4836d02e2286c5048a0b0f3a436c50c479d8d521a8c5dd43899d2e1e8a0b8c3690d462a541c4854d02e20dcc3ce880d1d6628ea3cec389152a15343ce95a10d463acc549479d8d521a8c1c4856f06da0da40b88d3503de169c1d482cf1b0e35dc3ce84d51be245842fb8a4a82e30da41c486a30d520db454a8d77116a15bc91b84f7148614140b84a438f3a0de486f43898d461a7435386a906da0da41b78a951aee52f42ce8e970b4206fc7f381ab035a455427b817107121e765218a41289207021c4c4a92ad64a041bc8e1107121e247ef810b28ce1e740a185db0896110c5294171945e56cc7b48fa11ee60dfc0b8515589aa45ac6f84f65897a07026bbc94d12be436c4a7895d177755acad084e5837e2eea0b6c0d302d90e2654189d314e2))) (q (ReplayFast.packedGroup 6 0x7a42d380e528d515966db936f05960ea2145c3db2769082e1b68a4682fb22d40be419daa4e4ae20bed0db06da06740be86a90d46167461c8369185e0dbc5948a410416306461b8bd102d6178c14593a90fda2e12145c36d033a05f435186a9006a167474b820b183230dc46c853113525334097918b046e428c61a420b896a308a0cec03502fa1aa435185a10b3a0dbc1b4836d0d4e1a74145820b297a0e2405e81ab15ae462c0ce85650b7212d42eb45b98d5a05ac8248f6c8acb19cca33859b0896179c1a4419d933214a42938ac1033a2f32105d0db06da0da41b7803502fa0a2c35486a30b4206fc10586ad0aca2b04599945d241a1c9c3b094148acb14945e68b2508d305ac088940c841705f435486a30b42468c379812f02ae105c10542118c121dfa105c6a30d5216742d084b31d2e1bcc105917306d209a414882732b8217dc74c8d6484171a8c354859d09661a9c34e84690aca193432786410b36112c2dc820b042209822b2c6a30d52167425985648de71a8c354859d0966462c2ebc41722e6159665d8cae85171a8c86d8c430a4a30748d18c24833b112ca33417d806a0dbc1b4836d0d4615340be819d135630bc294852718864d8c60e419d8d4606745e88b29148226a40b5810721b630dc29884e9183206fc4358c22833b1a8c0ce894f149e149c9219363147d0676351819d05162664294852715820c369b18bcc8517132c0b5853f0f9e1edc3b0881505165734294941512f50a2ea0a897b0a4e2c949b28f511661067626584bd17be2cd40b5856482fb00d41b686a302fa3acc0ce8c3918b2149461084b5185506761b680350d463acc0be819d188630bc2928c1d096a30920cec30d0d463acc2a6836d0bae18c42658c37148205ac90883730de6150422c836d11b21a8c0ce8eb3186e0c342b7817d0a9a0a2c1a88779102e3d0c2fe8c350bee17cc3bf827307ce454c1a4428b88b215b41338c350bee0a2c30746f386de0db459486a31d6630dc186817d0a9a1f4c3db8779102a2f147a182670bfa30d4a5385f722d250fc8b995211bcd175e186836f0d463acc2a6836d0bae30dc5948a410cba0bbc0b5853f0f9e1f4c3db87d10ef220542d48bc51e86099c2fe85f51869175e3518eb30bae05f2356ca4d0a4a28fa2ebc03506da175c356852518a11ab61b68c1e8baf0db425a8c28861b1a8c759836d06d200d40be8ac117a214945e684b5179d06761b4854d06de0db40ce90db0619159e0b584cb0acb4d3c55743fd82d6132c2eb430d86d20dbc1b683fd148e15945c3830d170915961c38565186e156c61745658cd20e1c1868b2b0d6a04447aa43fd86de0da41b68a2f16ea2f442b2875d229605dc8f7430d899605ac29f87cf0fa61d8439587792baa2f14a1182ef0222302415989d1061906765c78a4f17be2cd46228c39228e132c0b5853f22f61f3a0bec54d06de0da41b686a90d46169c0df83fd0d460db40be80350d52169c0df836f033a436c2b345d7928e52222b3cac1149a2ccc6218c37171a05acab38bfb25f515965ba9425162106761b6865d0aca291c1b6836f0a9a05dc0ce456586de0da41b68a2f16ea2c445e882ed0a4a044495c8bcd082e17745ec419d833a2cac2adc16b2421067690488110ee6508c0ce816b185d0ff65278bdf166a31148a3838182d613a2190c09307fa5482145c5f90bee193c1668fbe833b044455792050eba452c30a8f4282fb1a8c1b6856f0d52169c0f4856d02fa202c0608e7308fe23520bec56f0d521a8c2d381e9025e057c05b806307c60f6c1f3805d88f6428c657403586de0da41b686a31d66017401a8ac1162222d4ad18bd080bb067401ac035299a1a8c354805d0b3a169c2b681e906420db41b49237025e057c0be828a852b546c165906682fb02dc09786a31d660c6c1b49237027e0db4354806300320f8c1ed840f083a0f9c851847b2b5a025c11e82db053e095c2ef909f204e3fb43a790ba80c704bc1b4836d02fa54ac031803f2792090c19c925d2b950a2e0f483a901824ee403f893504a244920bec0b7276a05f20cec035064204bc3518eb306360da4354805d0b4e16742a694cd246e04fc27b836f06da22d47cb846b033a0a542fe828b1fd6408c88f94911c6e0e043858f5d254e0a4c14d90b71c4e41d214ac46b052a1b64590838382222fca14ac6d914750a2e1b482cf05160a6414a8f270aca122c1c180f30ace3f7c7e48f230196061c41b855a8acf524471a8e370e1620d479f8f37254e0e047134383a0363ed47978383070203c40658e3a8acb3fbc7b08e3720510b3e312861721a9067692e83a91b0e0a9c16582cf033a408c804861f20510676079819d1fd642dc3a7909c833b06747e6861f1fdd067603a819d29221c2c9538565091638ec06b90811c6242922b2d0bd1c624282190c03500ba0da41b7836d21b60c82283cafd143a04445bb446b964628f40888bf488532c3c5168111174d0c8635194cd074a1aa42d381bf0b3a153491b832108d628bc5ba8b1115822f7c176866308522032235c46b17062e0432e86d90c32492a235cf1d1646305c51e82ed1cb2198c28388f8864306fc190846b06ea396480d94312ac911ae190846b176a28b40b590108a0f0444281c8b529cd11aead0837914562ecc0b5901a86430c845c78b8d143e2bfc32e880d05de) (q (ReplayFast.packedGroup 6 0x2a6a1ccc37505e615f40df85a10a9a438478888a91022034c0cb923b0ee64a2ca448731048607621c0c16d02fa0d341ba82f30d461aa41b4803500ba436c27b836f07320e04185875d0ebe452c3b492cf0f0e44fca4490bf2aca19a470893a521c237249958491056a05245cb438196e62d8450c816b25f61ddc3bc8729102e0e0427290e0873305b40be834d06ea0bcc35186a9006a436c27b836f0cc60e6421483e10a060f640df928105e21e243b68323082e16f45b543d98cc60dd417984f70b42153479e8567115205242ee83d88a7b1aa4351878710220edc2728f3c8a070dd450d8b6302d652243b9878723e910a63318375298e1a140df87fb0ff216843b9914b0a9a522479e8a1b02d62d8a1f0c4f7006a05f40b6834d07320dbc2f18b3a87b30bcc40888130ee61db41918f7106490e66331837505e6202418592b90eba1d7c3b492cf0f0e2d9c1db81490bba3dc21a6c36906da0174554834c87073dbc30a8382869b0db402e8369074a0d347c74383a8c60e621a6c36902fa436c0b6836f116a11ac1bf866907060d343599151102e1e3c311938c869b0dfc1a6854d1e2218747b7438396420e0c51d434d8d521a8c2d081bf02ef1854a63416d82fa0dbc02e836906da00d486d816d17021a8c3548b830cba05dc2d081bf069a0f648c4840e87b30da402e836d06de00d40be90db02da2a9c5c1434d902e2a9c1f0417782fa0dbc02e836906da00d486d816d17022e0c2a681771ede482414fc8170f1e47d20b6c6a30d5210a41bc834d0a9a0f640b6943314562ecc0b5829f2b3905b61bc83d90afa22d40b643d9960e281c2ad8b0c82db05b408885b9174a060c994416d85de0de45118833106228ac510865d1e7a14a426581050226204440988170fa21d7c3b987cd0f1e0c2429e928126560f640b6434d86f21a8c35485a1037e0d3445a85030b7228ac207865d0c2a0bc22dcc111173e15960b594928a0722d43518b0d160a149458091a316050d361bc8e11160e281c586816b241a1974391914b239a4b3c359834d1baa17f4318826716da150c22c85f688532ed45168b0f085205ac1778aaf0eba1d948e692cf0e520d340c581bf0b42153429f84cb0a0510a645a842887130bcc3af8773061652240b588b50bdd0a7e3bb87790f6e205c92f853e846f15bc4b0416998e6296c59f84691905018e03d829e80bb22d41c481690d463acc02e817d06de0db403182370a9a159494081bf0bad15961bc87870f0a1d7c3b9914b0d6e3cf435a93ef0bfa19941218a83152e34dc54d424382d61bda11bc05d02fa018c1bc8169299a1a8c7598389025e0dbc354859d1d2e16846d2918b037e136c24b82370aca090c37b816b2926225c85185b88def332c0888b608b7305aca498b6c8acb1aa4351812f23163a5c75994cd0aca216c8518a9a8acb1a8c354859d025e125c6d284db0b4206fc8c58e9706f25334121c65d280a0d24178840f0bfa24d406085db04864e7a207c3b714de4c4a031c6a302d23acc01a8063153e50143a7406386da0da40b494cd07120dbc91b812f00ba1aa42f7816b02ba16e40af81bf0dee15943278ad70ada1fcc20780c100c60f8c1ed90a308f656b438882db053e095c80a45ef999a04445b1438982d2175c1b6836902d253342b2838906de01742f781bf0dee1d2a3a7ca730a4a296a3a5c169025e193ca66856d03d20db41b480c10fe61aa40af8063081e0f8c1ed8f9b04b2428c23d82572b5a1c4414f46f790be243c4928469113917be0b485ef0bad1bce13395ce8bdf01740be83890d463acc2a6836f037e159a207c16903d253342b686a31d6624d40608063081e10742ef456786f238441db87870f0a1c948a5920907010e261b48169299a04bc1b68ad70ac90e065b0920d143105a602e817d006a0dbc1b686a90d460a6c45a83890bde05a42a6838112be29cc2948a9e87030e044f389d50ace263a1c0c1c7070214a4688846916e50e065a88381199917be1b784bd897a2a8c539810716a10e261b7817d00ba0a6c45a838913a617bc2a683792412205c3c7932b0c463dba356c16b024917be1b686a90d4605a21c4c05d02fa0dbc1b68035053622d435486a30bde15340b4c5a1071204cc0b445ef86f21bdc2f786f30a521ab450745ef96c228644c681c70bdd1bde1bc8aaf0eba1d7c8a587870d6e186499546f39296156c4c146ad86f2071c2f78b61285e48222f7c37902d64834391914b259e4f9214dc6a31d650a4e13394a680bb1a8c7598369119a0172147c64f0c9a072e0988100833f11ac187405d8d521a8c02e856f026616840b4cad71ced017645a86a30d520db402e803507120da491b817d06de1a9c34e86f303a23db43568ed9009a05a42d38f951fce034421d8d3501b6039c7c78f191f16067c156802b0f463e4c0e5828f1f0a1bdc3a592d900ae141477041cb9f160a7c2f7861f1f3905a6026807506d20dbc37981d10b2a3dd40e581c7030a266c4d2899f1e3214940b4943f05260a6cac88f931f0a3dec7c883d503fe00f471e46ad86de0da491b81d11eda1ab43a7803f1e3206147ba474f8d521a8c2d380e524891bce4a68a330a5228ea356c6a90d4e1a740708fe680bb0da41b686a9299a04bc2dc85650c9e2b5c2eb856d0fe603040af806307c60f6c02e45d7825e05722dcc6a90d46) (ReplayFast.packedGroup 6 0x150c13384591a3a35cc68d41d58bc605a20b6caaf0ece20140b641c5806a2a1c02e80ff02ee2abc3b3880502d205b629585e30d1105a63548dc500ba03fc0bb816d155e1d94394816903aa4b8c0e241d581fe01740b4929d14d5071694e8aaf0ebe1e1c53395c3199905b60b4805d01fe0db494e8c1f186635c41b68c2882d301740bb80ff006a0db46238a8719fa05ac557875d259e567468c410f9ae232ba02ec0ff006a0dbc1b4836d0d52043c02e8b1916222c5c0b48dc5162905a60e785211ade05b202ec03506de2d941b78b5f02d2043c01a836f06da03fc0b5805d039e0714ad48b290a42229c8e791f0838b073c0ea405da41a1c9c39587290f6a1f9c3c6812500ba2ca40e281d58aa62cd20e2c5890a562c9a02ed5c3076e0eec1ba805d0a9a071202ec05d29322c3a0e2c6250b1505a6087803506de0db407f836902d225e44c1898512f605ac8ae87290f1a570c4c7416986de0db401a836902d22c645888b17146e14bc0e287e102d907161b4803506de05a458c852f06da2c443fe86870406197c20b8b1c82d3043c01a836f06da03fc0b48b2d16ba071c90687290f1a4a045b44169821e0dbc1b680ff02d22cacaaa8b6282d30724297920d0e4e1cac3fe87e71a8a1a22092c521114d043e1b78a1481ff0494087836901fe00d433f836f2b5205a459e8177038a40440b58b5e81ff05fc07f802303a907160b4836f006a19fcad48b3d02ee0db45058a1304862842092d5a902d20dbc100820b038a0494508420b86de00d40b495a90402082c0bb836d165225fcaaa8b50838b0dbc01a81692b52080410581770cfe0db488b832512f6252c13581c4864b05a41b7867f006a56a4100820b222e05dc1b681091416090e1358a1a84172d247f9898484035014087405d96a20de402e855a821f05a4087836f140e56a45828b0706da00d457f8b09039e05dc0b5852109963a4458741d58cf6566c91b9223017a06ccade842282e7004ca4b416982d20db40b984df255905cead4836d186605a60b9810f0d5237140888ba302e605a43548dc5280a34320e1c379081d05ce0b986a91b8a05a408781c30a4214bc510940512a5070e01a86a91b8a05a40878a2514d250148b7417382ee0bbc01a81730386213454683790cba55acad091f70abe22b492b81950ff620143b985390f1e0d2c100932b0552034c93041c3806a05dc0b9826b152905ce1778847109229f454283792ad656848fb855924ae070c0ea87fb100a03cc192817282d305dc177820b048605a40888105152a0de4ab595a123ee156492b826b038607543fd880500ea05cc42383258ee61e3c93d834b264e4caa0b4c24304161aa46e2817702d2299c539826b8aa656820b4c24304161aa46e28177039e55ac666820b02ee090c0e7956b0d5237141b7816b04d6178c0b4426b839e0bbc34492070ff6201410c87250ee61e3c54e83510776020c37942438d5237140bb8035048609ac663816b14d109ae01a8111150d090e01a820b02ee495c12181111519090e0bb80350d523714105925719a5082e354820b1b8a05dc087867f006a2e44097826b14aa14946638a6902d60d341928242869b1aa46e2803502ee19fc1bc911a864b06fc0ae426b8cfe00d43548dc502ee14842958a5318d2073c0b594932235090ea1483b6841719fc01a86a9041637148de420b8416090c13583250d12178c52b432583a64712135c9570487082c0bb8107039e55ac4fb420b82ee00d410589e112aa05ac92b89ee841700d40838a8682ef1aa46e2817684070da41b780351632282458981cf0956178c262416d9bc22c8a087c16d021e137c0bbc369006a19fc1b7925082db1aa41b4810f02da3714519416d8d520db41b4836f021e05b433180351b8a2fbc5f681cf02ee1a14087836f06d2080c2a9846a84071aa41b6836906de043c0b686210b161f9c3c78623077505de087803506d20db41b786a902da2fbc0e788050f1e22ac235416d945e2c440888dc517a1043e1b7836d021e05b41058111165d05b608786a906da3714619410f85e6198c27b837502da451472c88510ff61fe491d87730ed21c2c087913e82db0dd41798663006a13dc1b786a91b8a05f43b9913f291205b4179866306ea05f43b99489227e19fc0a7818317ba080c19286d70eda20143c48176840706fc3af81192476056c385873700da2cf4959803903fe08720bec3750cc61e1c3fd8177876a188c342416d876e3ad43c4814529221db4385810f86464a9c158820304d501765a48553168d00d61b7836906da00d40be805d21b605b41a68381021e090c1ba86a90d4605dc0df85a10a9a0e0a0bbc66306ea05dc1784243821e2a5427b88b50486198c1ba83890bde1dac3c387fb02d62d9c1da868523c208b416985db04320972121c3750d521a8c1218a1b16c62d440b583fd291215343b985a10f0e4932121c3750afa14f43b99489048628521ccc4a108cd090e17986631dea05ac0c18cc305e23c74adc8eb4821f22d41ba86a30d520e9427b89d3299a48dc1218b7316c2286444a8b4f0cd2043c0b583fd09c24bec2a685610abe405c3bc87730b3a1684ac888170f0e06fc79593a50772032415787188487090c6708111153d090e4e9813f06ea0bcc33483992502524c78e87870f0a090c3b9914b150644fc29c82670c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9042ec85fd082e0bc45eb8c1117ee073c2ab87b085e3188431189251f8e073c28a868105e233d24a3c91b0cae1a5449a85db150e301468c85dd1a26407412084110cf216bc5b285d90bfa105c6758947188e25461708f29237e0e424a3c65d185a55b410c937313d1246e48d894712a2541c56c8a03254a2a924a8caeb128f246c33f89470bba407448782e10d2a24d42ed86790b5e09042088f29120a0e440368417237e162473f49478bb630146678d190bba1974689901d05c209045b28263064601b44f4491b926a176c48d8aeb074e19e42d782410bb2181c3048417128e188456c8a03154a2afc7018ade928f0bd419f95250675246e33f891b203a49442ee890f128e253e54a8a47082e0de44108a76921f243c66a49479236176c33c85af048217642fe84170c42188c49293751f8d249662993231875246e5438ccf0bba344c80e8b650222105c6d98cea8fe746ac6b885dd189a2a3c6828cef039e1fca487cb6b254a2a3a2d8c3692839136e26d85b091df07b4aa448d5859e43f2455c8ab11aa05f456385df11ee0d941708c61191a09e431794350b5e17e417282250c0e1194475c397268122ae0be88d511d62b1c59d88ab0ff61d7c5ca82ed06120864a2a8c8c91d73244455817d158e1fe48a58c8d04f223ac83f9347191523ae13c94350bfa4f6c83f48d582fa2e5464888d5183e236631186152615235660f837f22a217f42ff87a599163234a1a8ac6828305043d246d3a2a2186436947d1870e50042a9816b1699022e0c5808b031d156e0f583c6864714a43e8417d991e2f845ca8c910646295c0be8c81070e195c2ad8553190a2b1c646886d8a8e1a54495417d972a32445f08c1f118a4bec3b9817c85270a4c6a74323991e2f8446a83228ac71af44364323992219745ca8b3b206e48cc30a920485e70e1c179865d069a451492987fb0ff22014706819b0ee61da43c78491114a0c8c99580d30ac523562728ac6919b1524a0948c5a4de3202455c6852626198c5cc48a98c0e1824060489d8c0e12743bf489787261dfa3f9c5150fe506360c68542912b450c277485f991e4994642485b86d20d42171c62324950b6e16d82e301812146058917c909b06ac09d4847816602f40f748379062254241ac2e71b5920c6088810912f9206e9ec833c90130bdc6fb47f38a9e4c523f6c1c708d11f9e0238eae8fc709e4976950c84071a6c3294177840605da3f0d357026d1f6635e81eb07951f5e2a48dc28fa3042c47747cf8a524a823dcc65109e51ed6176881a8f63145498a47afa8763f5a360c5ab0d811e8e36c8617236d1e1613f91a68e8b54bc6de865109e213bc2a5874505f61e1432b944f09ca193c322864b0ca232bc3cec5f30bf20b24109478585f236f23c1c61b0c4e43523bed0d32262187c89c41bd837a1c423adc07d22fd0ee65a983b916b91d3e34f86a50b3903260648f4901ae3d02064c0c9019643023a5c6a30b411cde68485531a2d1c66830858522691bde01a82a48de7306c61e850d186d1b5e03980791e591ade0b593668c5702d46ec83a88c530da41ad45ef8cc22eaa2dcd14309e5162e65c93c08b13262c89543f189c200ec1f84573835a07d22b3c1a30eb5158607383bf05d1157e2d381af0b391286a8684a117f115660f480ec8a7b08ec12d45398b6e09dc2fa452fa27a17d2281d4d91df1139e1b48279054113961b78572898b068c18f902f045d11ae03f90b0885301d446243fd805e232a1f0c1b306ab0d5471f43d9815e02f426143b996d215745aa4389a5de34621c0c5530a9e31fa1a8c6571b050d368a2914d247d0d2e9e4918a86630cc482e857f20bd0cc62c0905e864b177c2f69106861b0b1ca0d42b3a2661874867429b8dd6022202ac02d019a053402a426b828a43f2121c0eb0985080e27b904f190e145c4df41cd9a5a34c20e2d28f1d1105de82789dd18fa14b4676416d8c8a193c2ec416988fe3fd423d40ff84ee16dc9a8405d86020cc201ac29b00ba2a4c01a805d05360714101836902d2301c35480ff1a0205ac08894150eba1d94967872902d905a614d805d1a120a6c02e836902d205ac6074169840605a408884df038a073c02e829b06d2559c39387230ec21ed48e681cd1d8e56d40bb955e839b50546004169838a073c02e829b06d256a46658bf302d60da402e829b038a2fcc0b48202838b080c02e803506d20db435486a3038a2f5461f8a45189605ac3478c31282a0444265875d0eca473439487af103a3024273845901060fac2408c26838b0db4620836d00ba31440e286a30d1e0db461941c5806a0db410183690d46071428f81cd0ce61a3418681d50bd657120eac16b08d250542c0936d0eb9073626f805d006a0dbc1b68ac1149a05ac0ea91f12ba21f3a0e2c20300ba0dbc1b681c505362b040b58a4c838b1a8c75984cb09be2b0452688eb28ba07144539423178a1ec43dc82b3239a1cac3b3853f2ace557c2a88555039a07fc930420b8392082a101c29b0405082e29191d284070dbc02e8b6e840306d491b41d5a73a31620e2c7750eee1ed439487b7114e559c2c091f082ef132c45391f1103a139c28f8551007a0e3a0b6d59d22ba347a0b4d49319c103fe6e28cd080bb05a402e817705de03fc01a8aaf0eba473496781c502da075490292b90c56197ca93816b178a) (ReplayFast.packedGroup 6 0x4bf45038caf1ae234543108615141d28660f58162942704448e44a1186da0b842b14a0f9a524c8c6784a0ba54a289a504c08b1745281e33f959e901f06cc40749f1804e0fdc2dc49e7a4b624924f2cbfd0a9e2fda138c369004600549a0933b04e205e4060485ba55e216a4f0ccdb0a5227da4efccdd0a5227ea4a8ccdd0a42346a43fc87f12a127461ff83f7277d23ae1b288ea92f725ec14e49c981b60a82455c67f115526ae685854f19e9269e32e86b2934b14642928cbc93473d5c5e1499f8a6214944e6490f824e243c124815e9333211c2cf499781660ba24c7c0fb067925fe26e897e931b0f142d1498b82560e8419c498586122d024c1c39d02560ce24c0ca7514d125fe33d93fa92fb29240e381cf13d525ee94f82a092f302cc05e81f48d7f1afca568cbc92c347049d9495b837e37fa4a8c9e90a4227324a7caa515b24a9457545e18bc23492492c38919f9085610a85f6918b375c408485ba01a333a406c39f07420302151c03505451d961ed930c8db3152c277854b2286100427a46818c9a13ba2b0cc790a1e31b227ec65d0aa646da266c4cd12fe14745a244cd8a1e14a44c0432393be143c28e89d485e3129c16180c085c70bf41ca922925550a7e20980c08117022c33f84cd053e177c17186810bba27c466a81090a523e5a171c29f011619fca0285de853f13342f1808b05e20a7c1918c91137a19741718c1f1042541c5f08b3b281622d4a6042e381160c8c17885e3053e26f426681c7116a178c648865d29820b8a266c5dd151e178c52b8323882e022a14fc935274d022e2ee808b1a4a17740458cef151e19fc2ef82f1053e0c8c4f8851d0ac23412191c9350bb607ac036816102560c8c8a98d9f0b3e133420686ce86470e6c16f855a853f19842ee8c4d053e27c428e81c705c50a7e2ee8c4d0cfe177c1788d050aba55a4605829f16d6466c66a83230c862492191c06d126a176c8f98323047a08ec8a98d9f06870ffc19fd1431a5d0c8e131909905a60dcc1da8f0924110a7e80e8aee831f07b417383c68117178c178829f067e29dc63c8cf510420d0c32e8bf72a0e276c5ab810706462abc65e87650e52338c0b5808b031e326c0419520874f0e54a8e433f853e0e9c41082410bb6541c19f86d9101a2d7c27e8b1a901b2084406851d13c6268427ec16b09f92036410885b06e623144068bfc918b198417794090d6e278a42dc8210482198433c957706760464175940913c626842ae816b26011b663308b7113ee304428e940a867f19e454a895714fe14742ae833f0db217f40b646bf8a3a143c4e643a7853e20842f182f1068632445f08c81118a13f21a1c1eb1b950a7e33c85e305e20a7c53b8c79187633d4120865d12a2276c0e383a716ae041c7088bf715be0d0c1b983b70c2a4e221a1c2fd0d7e0d0a14fc5e3053e324452b8c1f1902157427e956902ca2f8417e8ac71b6a323235fd3d91ddd13f630a8e54867f1574267833b067e0dcc08c84fc853f0bc44a7829f18a626b4620851d0ac31574a43429f85e2253c12086610cf2158428e89f713c6157442d89a1053e0bf41a193d91dde25c22b0cf81100a1e3c2b083730d7d15862b083b7152a071c4fb43a7848219e42ed82f5074e0cec19f8d35036e07bc1d4932f017e24148ff857b089a1a8ca284955860e2e2c90c494f8822090433c89350bb601b4487890504c20e444a782e92706548a4a7c679129d254620882410cf224d42ed806d120a0984487839102c645dc4a7c2c10586553a487c30127ed20362ae880c853f0dcc14f86b490b71574311957a8d7f090419c867906764e642ed89350822105c9da813700ca02ec057890504c20e4417446819ae246aa2b0d1f7100a1e3c8a7861d07690bc617885610d0217746898821074e1afa410c39525511afe2ee8d13188e2d94120867908222a1c17e833f0d7e27a40f981c7020e3dd235fc9350bb601b4093826107222baa2b0c2f10bba158480e83a715dd158617885dd0ac20e5470792a915de09e482945618bba1584487867f0bbe544c8d54561848219e417882fd0d2e19fc954833f07421afc2b088210b5e528c5c5885b1b3653fa42dc94f0fc1208634b8af12b3e216c6574561a5520dcc33c82fd04820cfc2f1812f0ac232444108c78929f16246d3456188224aa41cf867905fa090419f89350bb6049c036890504c20e442b08162874f15ac80e83670cb20bf434b89350cf2090419f8ac50b364e3a178c3a715220bc41d3905285e30e9c2f18c8d074e34544a783a7181a105c30a82f0929f0e9c2f18c8d074e176ca838d15181a253c5b689f305de569c694494f80da2bec4824947a37e2e8248dc6210c2a4c8a3f9c39d01811ec61138dbe874f1a5433f85db074e177c2ee82410cf216bc2ec85fd0d02178c5f08c9114ae19743f98c792b7e307c56385db083a24d480e82e116763ca49528225043e52ac9e046818bc632121d3c6810f620e9c2ed86790b5e09042ec85fd082e2bd456f87f38aae145436c47b195d61a0648d86570d2a24d42ed89470d0240742ee87f30f622a3a3f9c5dd0cfe24d42ed87f31a4a2dac60582e10cba0bbca1089f100da0994112821f2286249627691aa8fe7195c34a89350bb61ec633c85af048210444a846819236251c2ee8681151e253c51c46818cfe1fcc2ed86790b5e)) (q (ReplayFast.packedGroup 6 0x26fc159836b04424f5c18a86510c8a193c9df841d04860c4c3a08a9b0f164daa189c3c7066e460c9ac424382de094c020836b162a01bc91383c682eb140c7e7416f86d605d4325831302de4b240ba4223804625fa0bad5072a5e088ca97824306d626fc0ba831505f60be435e82b321b60dac9b8841d0bda2b5a0bac9bf0566090c1b5831511de0b7ca9782fb26e20df41df825527ae1af423e87d702e911f686d817d116a2a1420185490b4615bc705437d8d7a0dac1e581e503bf106406041759dae382a0b7c16f06fa077c123817484870acc755824287df21e426d4243aa0e1e0c3a2824307de379c1b58b250446088411385ed1576542c56b43ef8e8a090c520807f00f6376426983ef10e5090e3c1874506d6090c5938319062a495417d8a3d08fa0f8c9b84b27802601ec0408abb08f91e0e3a2871d0f051d16a83874496433f5486e831f21111d163a28eab05651d1625d874516424f5c0be84030bda2a12592c5ed04c92c8638e8a4185660dac18c8315044e290251eca3d2241050e7d581431e2900160798004963b0f6c8cf4b199f96149c2988a7089b71a542d791d909b6009a58bcec11975244634a85af12212b764b48add0a4e25d258ad2c306312c4e0ae8ee8961b3fac7278ee484633bac11882ab21a92bfe35084ee95f7397c2fc4ac3a5560e54546d3d90671299e2e4825a938712ac4e1470987261c224eec39316250ace3a282b2937f376426945d3864a05de0bb904f13b9106e2a3892a87b30e4c3ce42b386d60c641ec82b31cb6094c96183c7015e02c4a8393d707590ace1ec82231ad60acc51242c781021194a3042b386d6094c2b18ac322b2095c20d82c70976399c15942c786d6094c2b180670446088402089bf14ce101c1ee80230b6a11fc58b8569058e174a533c39308f926fe26180b90936391ca30441b86d6094c033822304420104a83871d28c20e4c2d7841b137e0cdc85149bf872e2c324cdc9b9064915ae845814b1f850f6651283d90726399c32385f287b30f642b5877f84ca173412d45d3a7ae0a022b5c56b15fe21bc4dc8a2507b20e4c38485d304c51c262e3877e8ba7092c2ea82b28ad728941b5856b14ce23bc732456b95fe541c1ec8a8d078e4f5c57d43d986d60c6457f870913720c9457f87092a0e1c7412a824705be0b9c51285af0ad60efc1ec81e511524f8c3bf43d9937207c41ec91a10352416c0be842107b639ba2b5ca2515fe1c24a83871d05be0b9c4cd836b0ad6299c35e8b15079646e42cf456b9e2e174c1ec856a8ba722ac4df456b937249541c9856b080639ba2b5c5af0d2a1dfc2fc847d0ba615ac73043d987b2558c93c877e8e1309543844b17a7a617e257fc36b15fe058a58aced717c52c4e73385fa962303449be4b0fa7262a1257fc1e115fd2c363a085f8961354142fa4b0785920a02582c5f50bee020434d4affa3fe2bfa54bca97207d2c0e063925895872b0c3844b0198de33e466f850d19252bfea08815e95fb0bec09e4a3394660f2a57dca9b07b248942614003819e0aac16c875725b24b740014181830216824cdc36b23fe266a121c49704852b5e131955b07912b0e12b9558958312642d04a85950a2b0421e842f1df52b06782843121dd2a9e6798d090aba34aa551ce5b063123be35e88ee93bb2a8c296851313b92a8e4f6851b19d91e0e2a5878309dd1df60fe95611d750ace159877c953f193c18a4a9b817e4b2a54bc43120752a3e5128b6c951b468490b4a85a2023bfc21b90e894fb29f461949db8a6214644ed4a838bd251c253ec50f187528feace95a5155d283629292a0845b2efc1168af090130e1c744422d8cc608b44048a0f147d08b65b682ed195e198c5078c4f257208b4548811119ad08b63318a0f0d0a1fe43b487fb0ee62db417692b91af2086433f854b2a2637145488a0d1a5e3c7c200822d02fa33c460685192ae108b6328836927da08b2506c663141e1a1440187c70ff2452c68a8a0d039e50b48e8458d8a421632539d58d02c5269666d850f19e915864d2856086eb0dd4ae48183298d28365068ceb0a5631e2506c519190a4bdc6484629965e291ca128c3284eb18649c6422da28619445398275045a493c3144837a27a096a418c831106e283253ac66d101529ce8a182751de529be8208a45948a49cc8b18c4694d310941f284f284e3006c1384a678d2a1f5a3f1c3690fc51b5e03a86d68f7f135c3df4a658cce544252dd5390be9118602884608fab01eca5a41a183421f52514c02d1451295633195148e030544380400583420012366c0790d99293e99c934094972e2c7cb4a45948e255c0e98a86932b26540838a26933b041c4f949819302148428a8a64933704e417d8dbc8a3b14742878529133914764cd851d17d5290e0489128948310749df4a3f8d0a1fe4402914b0f1e56bc30c8aa90d6634a24eac5250a6227520a1c1431fd918ae05b862a947b089c18c4a3b8ca21efc51d456b85ee19646b482270ad528ee7f193be8f070dac32884d909ae4e3a159c783056528de9bb9378941f28945074a3580da28ca14bc2971c2928ce82c81b702c128be113952e944b13945784a0f96da283c97e8a25145b151c27a83fb195d2896512905294571af498c4a25a5fa105c50fca1f1447335c2878cf0943f335c9508a90943b1af40f5886a941f) (q (ReplayFast.packedGroup 6 0xffc17b83430442114e56b8d2e86870be4179c2c9058e1a8c354805f011e0bdc1f7957d06de0d9c1a1841705e50fbe03581db07dd0f6678b89c48687017cabe808f0592114c1ec834288a721e41a1c9d10686088418b42f780be0b1c35182f70a5e0b241638367074a0dbc4d9896e85f3023c02f848308a60be2297c08f00be0b1c1b783fb1599023e047805f058e1a8c17bc5eb2301023e04782f70c160b241638367074a265a17bc2c706de017c17b852f159a1a8ca908bad10d514be04782f700be0b1c35486a30592120c17c845500da01ac1f7c55f03de169a047c2c706de2bc4163836f00be0bdc0478d6b15f5023e16386a910f2017c17b808f0bd20dbc1b3869d0592196420b83ef06220bcc6e5815f0b9e06ac1318ea10ba10bce35486a3136605d4a42813b035616820bac3a502ea0bca1f7c5af0bd2098437485d50be90bde16482c706ce0e941f78a4100be0b1c164836706de1aa417b852f1ad601b44d981f3074a18042d295ab0e4118060f9884b21be21fc7c790d909c229c2297c2c70d520fbc17b82c900be0d9c1d2836f0d3a196417c8311136614bc33e8aa31b9625e49ad452f87de0be4113822100be0b1c1b78367059214bc6e5815f2a7e2144094869b048514be16482c706ce0dbc35482f713660e944b7448389060c5a17cc2c706de0d9c16482f885ef0bdc2798221044e2b5a281c5b70a050fbe163836f15e2017c16382c906ce0e941b786a90cb213d42978221044e0c441f7863300da1802319c659058e0dbc1648367074a017c29782210622089c1f786a909ea21e42f48457092e18cc6e5815f10a203a41484633874a18062c48b328a5f16bc43c85e905920c5c29786510c8a019444e8411241d173e2d7869d1cc226ac9ef85f522f2056475085ce8b934f7c174452f88ae09944d593df17c50be618b864f05f2245a02fc2c706de017c5784419a77a416202fc05f058e0dbc1b38a3d004a1062241c2c706de0d9c164864f05f2090c05893df13fa14bc12e405f8592017c116848316520b1c1b78af887b308b44a142fba8fa168217bc7b9062d023ea6f84f280bf0b1c1b3836f0cb221e402f8221044e0c4410884db0725017e1ec82c9058e0d9c2418b290b5e21e41b786a90d3a1a8c32c83170ca2191417c82fb0f3a2cb417b84632b36017c030808f22c217240f181e90efd172631985a280bf16bc02f892d155216bc2be83a50b925624021825b13564f7c8bb8135109618022e4caa90b5e21e42dd83a5011e424c6b589250b91017e2d7887907d6023c6b5805f121624b6374892c92172aa41d285af124a242c2fa492582fa099c140866d10962c645238a9314723c6c513490b8c2653e412e45c98d8e42ba1ecc483058e0d9c1b788b507b20e4c10843d9858e21e4a6f8483116a0d9c2d7836f0d3a196418b864507b1120e163836f15e20b1c241822106de0d9c20c8311044e08841b3836f0cb20fbc2d7839312c9106651e84190b6a242a241ca25062e0be432782c70d522cb4439836f06ce0b2417b84830b92245e49282430bea4f7c48b45c9858e0dbc59686a910e60c5c17b848314760d9c32782f905921a8caba85c8890735ac021805f090517264d983a51662058c428828122f2259c2fa408f88c6012c04785c90eff03049ef877e89071aa4a2c8482966726cc86f4b31a37a437a281c5030d3510666f38a3d07ce106465d4b2d858e0dbc5664b2ba20e41140a48fd893fb184c9a5825c924b2c5449249f993f217fc4fe49258c262494166825a8c033be481c8fcf0c023d12594c6b92ae92c9e05f9262881b10442064285850a11f2592ccbb017e090a58ac0b101661842583c6690d66561c4094b05a97253148b64a9f91563252163d3d7058d299e6698cc51b5e33324bbc4a50c21259e5338264881b0f8c2068cba858f13941634319a9ce4ea41bc837f16ed0afe2f4806d2a6e0afc13042c7858e2bc2102c06d0bd65384a32820520b21c344bc80e92b050b1e56682c70631140e03f80b70a050b1e1138221058e2a7c4b2c5f9160e17ca4b1ccab18c90bce4fa945b12ca25dc4b3896324420bca1b5c36b1a552beea908acc9547162486f41c78392071c6254205817626ac10247218e420e940f98aa292df25bc86f4ad78c9a53448a14aa3948a40e254dc22d15f127b64f681cf13610afe15f82e8952f15247254a418c16265e1168bcb039a4392480c0bf132d0bde17b93bf050a240251ec4231da6379c05f8214945f27d493289e893bb2a5c77649bf8ce2109a4d7c5b5048526ae05d80af05d125fe4be89ae925b39342fa492585d236222e4c0bb017a0a0417485f504ca096c2e48610922f1ba412d490b884e4f444ee420b92e22ae456c8ae715d6082c50149018c9e11f49df486594222b323ebc1cd22190b262728af127ae0b221b5c5dd1a490b261b591ff05911c76480890b125a142c48b42c98e3a0dac18c84e5145e518416482c7159917ee24e85fa8f07105406047458bf22bc219bc571066d15bea68858a8a0716d458291970c21134e2f5886488fb11942fc437d81162bca164c5b50be617e41648afa866f0acc88242118b5e084457d41479e0a41140a38fd88627249492d89aa8567339c819956f0a9e33ea121c281161105be121816f06d623bc551856304a60c62121d50709ca05bca9782530082) (ReplayFast.packedGroup 6 0x90433c801507fe1ee45d0492d895624b2462c8c5258d2b5e17e8be889030e4c8038480869716d41a54acb8256078c0b040ff843e03fa482c5e912092b060c19330957b0bfca9e421785fa085a551c69526a5072e26e81ca94b7024c2dc467780c2296a11bc1e528ad05c6120812f277248b48ab823702e219da54dc2410cf20f1cabb939923d52a368d482d894f7004c00f840727fd29c605f842094b7024c200804a949b0ea4a8d406380fe018a520c02105fe08ec5d04a3d853a456c12d4a3ba8da438a297c5b70a5d0fbe1f785f2945f09e4273847d1d0a293a300cf050c023d32512ce470bea09fc01349fd82d63b1a4f6c36904f227544d8847d060a0e424eac36904f218bca99847d00f6024c9998a4f164e1f524e8d533131a024c99949c38d2a1524431892b0c7a18e4172483780da0b841b6829d2a6e20da42ccbdb10b223fa172c27917d212841728396936309e4a1a860905ed265e22c88fe838732cc4e1808b10ca30a45308997194a073c0e18be505fa26c456649c390ca30a45308997194a2e7465995810aa6327a4cbc05f168632cc4328c2914c2270c5ce808b262626d45f28997195d270e4e8837f1386326c64f855d26ce060c78e49d191b23d6a4e1c111116a325a4e0c6dd00b526d63fd88050ebe1dcc3c78a3e936700d41b849b1839e0da432e9313081e47443fd837305a61c9477782a502ca49fa4cbc2fd159a52bc6da8be9002a4a0a4c6cbe9240218ba485c2db0c5d219643285db13190d0e045834290cb32cc56682e110ca32bc317890a931b2b341b682e1252918ce0f586bd00da18ca4bed219141125be036896e90cb21944be8acc90cb219402f8b43122f245c4e2497d8af232ba4b7c0e5097d17862f08c9088fb16d423e496d8d7a26323cec6950f39118602f8bfe807300e42304965875e25f2379c42b0de524b63338f128663153419847d581ba1f52492c5250d39245e9688c96921f27cc9688cd692174c4c3fc914b0ff61f34652865d14c22f9464f8bdb0aa6509c2ff876f193632b420b8c6090db543425084668f9f268451c87cf17e115e632b886c8ab34f9c2bc44b986e617f42d84069897201a42ac489d8d7a4aea43cc67b026213749ac485f9582169a42cc5fd2855085e11d8216844319ec11047e792923e6a3d8c4d50cf604bc9ac477fa2b64f2c19d474b83d6175a3a2c3c702ae0ce20c5c18b159604445504721895613f234ec11110b24474341467d8d7a16841e381bb0af518ce51984190d521682315ce930fdd180699b8d9683f30ab41d881f88ba3058c0af81ab0279173e24d81688a5327546398529138115be28b93028abf0694ac742038d2a080a297c27714b5140e6f38ed30bed139636f92230a110e3e01d838e86c30d840bd4297808a0a5a208d1530b4d0eae9488cd886cf345c54981cf18a10b265458a710a1629ea105c4b52a85017e02f820b059247fa18bcf1712e1082e02f901d04162bca186c4a32b050bd6056806e85931a8c70b428f957a34aa121c23b047a090a076c06b01d90a16354874a849317d42fb85b508cd082e272820a844f270c4da4221951a0d72105c05f04160bd43d891ff062e1aa411084f509de193426c94df27a601fc3a2420b86ce017c17a8659041619e412092bf144a1a542d78653044e14044a342278592289434a82410cf219642d791bf05ea0cec9b7862b1b7e4dc4208856084172bc49eb865900be0d9c124896d05ea1a541d58221044e15bc326820b046e48dc147850284930eac110805f0f62092428194d126e20a145664249824e243c0af86410492090c1868338875736fc02f436780be0bd416483ab0cf2090495f8a2506760c540db85af0c560d9c69a8d87090722a42fa43aba7ae0eaa1f7c4a719750eae02f808b05921a243fc914b157e2ae457a8cc115dd0d0e2ee8bbc83a74e8c67041c7838e0d0c0e98a8a822b045442f43439362071c5264311a7aa37b40db835c85f316bc2fa86e90bb10bde1ad83ab05e70d6c0d991a6858f4e4c45a8aba848b02fc12242bf894e15ea102c52719bd05d63178af2822b14c4517408f93da257202fc2c9058e0d9c1d2836f060e017c215808f02ea04fc03682bf040a55f40b1815f0b4a0bcc116860b039a2f2c7868fa3203e00b4079805b0dba491c08a81870fce3d4a179c2c706ce017c0ba820500da057c0b181e30d520bcc15f808f06de1a8c17c8221044e2eb429782d7025212d48c6859d08c615ea102c2c700be05d403682bf0592023c1b3836f040a2a6c17b8221044e14bc0b1815f12f204a436742f785920b1c1b782bf00be05d410282f915350bce6e2816302be06aca4642bf80be05d4036808f058e0d9c35486a3057e0bcc0b1815f03c609a43c180bf082e11142bd859c85e71aa435193ac857f0b2416386a32aea0dbc54d82c7057e0c44110869d00be05d42f4806d0592023c1b783670cb20844a27816302be21448bc80fb0ba2098a15fc05f059205d4163806d06de0afca9b80b1015e45dc20b831715fa05620bac05f05920b1c1b383a505ee55f41798a4109060bcc16482c70d461aa402f808f05ee0fbcabe836f06ce0d0c1108227062226cc29782d7096a16742af948502e9157e35186a9096a16742af9237236114bea2785031649120e17982c9058e017c17b957d06ce0e94520808f00be)))) (q (q (ReplayFast.packedGroup 6 0xcdc32d910501161a0c4eb88030e2a05520c0c00309a6051c2c48f9701f609440b6c181220d051e00180fb00d6134c0a3854b023a094c1e241478cae019444a823b046a13ba08ed1af043503ee00184d301f619e41208821120a17a452082e105be0984140822b023a00543dc8ba10a9605b420a91730c1d03ee00184d301f604762c48a4a81f7047456180fb0006195c11a82e109a60ebc0a3839d077a0efc137897503f509be277854b0789051e269833904de06ac4e4814704aa13bc2a5886484df2bf4277411d81f6093c00184d3023a16248838f970303022c4e9411d81f6091c00184d3023a4aac1ca836510364f6432192ab294a0e9c78b86a109e60fec0e189f4823b03ec170811d077e3b3c18b411d81f60b843748247049e000c269811d028f15c44e4808b208a3c148858f9b029a275a08ec2df09a64684a7591752a364fc42fa818109da219207dc00309a610ac08e80fb0b123c0486183af1f2e00b4a1c937b050d03ee00184d3023a03ec1ca839d0cae08d42778147043508d63218946828f46840f8878b01d227242b88147218a43fc30f910c828f28dc4f3411d81f60e5400184d31d9e051c2c490c31fae04740d291052a1e126425388d484371a84758414781f6051c1ca8ecf073a0ebc0fdd23704dd0606305857105661f5a0a3c0fb06660cac32b91a126b503ee00184d301f6051c2c490df21863f5c0d1811d9fae3c0418d8ee11f2e1834078811c828f000c07d951b0ad213ba07dc4d308564f642b880fb0b12441486f90c31e0240447cb81a713ae0ee406782ad00ea00b408592b723da12342448a6681f715a41e381ab026e03ec27740f58636438c8568f9b0f024052001c0f5073a051c120821b00060b9c12c806f002a006409b941f261d000e10d80f503f61af4001839b07a21aa40c085a68437051c0fd86bd000637e407a839d073619e452083950e8247ec10d82e70bf62bc210dc6bd1bf219e4520824107a2096c10c822b219251a400a81372a323c5c83387591be225747e5894d12be22b44a54003828e090407a8395073a07ec8fd83af03da0efc9c880031dd24b0c0378fe9002a04dc05590671be226e4315400381ea07ec1df8147048216ec8fd83af0436419c6978ee113723c0486180032115086e1ca839d27b204dc07d8d2f137240447cb82350d5a07420a3c0f5073a07ec8fd831b05a2086c774814705ce09642ef806f208a3d3400a81371f360c747ec41478436051c19243c5838632c2192c5ed0bbe4e448638b1501ca443c30f91008437051c1ca839d0636086c41a85ed0bbe121484782611e0a41140288e61019a42b403b864905624b7494d8197032a3f649ec9014843717b413141478d7a37e41ca83af1d9e1ba40a38ee9049a09442ef8f4d208a42b454690c71fb20aa402781970435051e1ca86bd1bf23b3c2f685df028e25c2168c0f503f647ec0f683bf05a217b49c842d183f607b48fd82d100de010c9f4899a85a308ec07a81fb077e47ec19285ed137209942a38a9b044a225207ac1fb0d7a47ec18d8b7f078a0e9c1e383cb05be1aa42d385a116f20b440dc957706724ebc78b85ed0bbe1ba48228f05202a2a348718fd9215a033407a8566878b07ec0f283c50cf20904abb9399026d0f160fd81e5031e47ec1e2806f002a04dca8d8d2f13350f160fd81e523f62d3419285ed0bbe26e4743854707892d3635e8b7f0ad22d3419c8b4f84b604dc010801504552d3611d8a9b864a17b44dc826528d213d2546c485084d25d656281368fdf17b42ef90e3218e4e4488591011e0a0ab406786e9034e122402690ad00ee48c211ad08b075e0c6c1df90c3055608d496e8757050e3ba496187ee850f422c86182ab1e02033c16c41fba3f605dc1d7831b050e3ba47a581fb07360e741ca949f2082031c2e985bb0cf20904520908b12ea0b8486182ab151925d61d7831b050242a475492dd0eae52548618259220e022c4ba41fb82ee07ec1924287a3f605dc14383248e13022c8a842878cf209044108a4103f60e6c54d90a90e820a243848286953707ec1ce824121163c041d7831b0c924b7493687570db62a6c82080551f2d2a6e97a81f101b6430ca4a8f4a83f709048458679148220842dd83af0636437cabb8a9b29164f6417093dd0e8640440fd90a8969312f42ff895884df15c478b89d71e06410c809826f1f31242649a8915121224f48d98940968b198493e428f9a560a3c35b8c0e93932d1469543418d7a0f2c0f2834092b7154c4ad458ba76a009c2c5935f039525ee1b683bf139225ea453c55323d2229a526c6bb0d1d240e80585151205263e4c78de0852b0a54526498fa3ce229a329c98f0ca52d1e24f85a2968b345c6798a9313ea348c2b78dfb26912d0636f8d2e83970c040e54b3f8cea5132599c0451d5d27f60888d8f13f92cc62ab8b2d8b0e37ec7a84b25893a428a40dc2fd10360d7258ccc910aa63202502ca95140a2dc2576c5ff1a5128160888cda93cf279c1dc89d7152a041c54a8c111a32342c4fb8cf5039237ba0c8d1c3032117ee2d788a90bf60302076c09101d9173e05984630b9e08524d7c2fd072a0d94962497595da25d40e48a0488cf184410a8467004a26ba57ec6a90d4215a41e591a1106903fe17f80fe95f702cc23184b102d12be633a8655128f193432889468f73) (q (ReplayFast.packedGroup 6 0x1a5438b81330dde0fa423041338032119caa1821081eb026c0b4813311be05a404d839b01e904ce03d807d24ba1d6442a40c981360e6c0b48a11019203d605c808100fe183c10a40c983d6284404d839d07361af40b480c901ea086c10a81330b46129c6bd80670c1e184472f89668267085424d80c100ce2c54108896681eb0324508809b073a0e6c0b480f525ce085207ac09b073a20d406481eb14220e6c0b48215094e167a064c1eb0d7a032410d85a701360e74508839b26fe2b32064c1eb01360e741cd82e7106a49e424f859e81371af40b4818f16fe026c06487d903d6156c35482df01ea055409588350266085493c8b4682674b9c25385a281eb01f403f8081126a17e4a84824f2a52219a064c05f0d2a000c03f801b010202d409b93f10bf1026e0c780c9013604cc0f280f5067208f424e80c081eb04cc0f286bd0192026c07a83c9093a20d20c5c5ed031503d609981e50d7a2dfc07a80c90136017c45a90db031e1aa40e8822122c2459c1f1917304164ff4304822b12d2274c8c381d284573f4c25e8f9684431af435485050b39074673992790b39062e2ef8f9a82671af45bf80c90136063c34a83cb078e1a9c35482df02aa04cc93c80c1093e25b20aac16906724fc4abb824281eb04bc0f593af02c1032602f801d0d7a2dfc009822b21b622d443181c31279026e3a5867b0d7a2dfc0b4809b0ca218f4327879c813722d435e8b7f0cf6436c0c78169075e374c19d85a50266090411e86e9018215b407a83c70ad208542e7827b00d6026c3f785ed0bbe032472d815481eb090486d805f049e104c2ef8f9b2a52074407a41698d2a0bf41b2839529ba017c0b487d9000619ec171416985fa0ef441086fb25560e54110856902d20f141e1808b078e06a40df856900be17f458a81f11b6e19ac34287f922960f4434287fb0e4a059456983fb0316297c2ab8a5c87f71b7c27743d18d622b4a1e2c39504421bec2b48169135e2b420b4c3bd1042383c13e86fb02d20f0e1e885f282d301ac58a816884431bec4d78af304420d9417e94dd07864f9c25188348787022c95583952216093c1e1422185ce0ef417e94dd072a0f1412382212a12262c85143c58df64aac1ca83c50352529409f83fb0116488c0bd8339002a093c1268eaf0c010fee17e8395255652946db89af05650f1617383bd06ca2084707827d0df60e544d783cb0d420f442f9806b02d20f121e8c64105c50f164328ad08787488c19c43bd872a4aac9118f6684430e541b282fd04424c7a199c3331a910ee60f5821b14550e16267855d07090e9e291898e866f1d7c3d98336869350bcaa54341820e0724a074337861618c496b433586e62b5a199c4d90c9a3c7c2008a2485eb004c17a432f8f1e1d9c3bc8a3e86570da413c8d8085932604164432581b64a7a191c13f149225940e48c48863b13fc2e542d986922a12168cdb50c9e5432158c8172a950aae26486650aae142c96388130f7a13ea143c50b0aae1324963938b102220543d987c71e76228a140c39325e24e4c23d426f8b8e399a12ec4870fc908de0a88d96844f1e4480142139c3a109c97889988287050c0a281511dcd07ee35c88cc8303109c21280b329e105de2f685df00d63c148878f9b208a05344fc41478556084a032c2a51599012e025806502ee0cda032c67515f2475435084ef18ee292a025c0650482174ca6b804b0006094412081f30ba61954212832f1e2e051a025c2410ba6535c00181f3009631dc537404b8496094411d854b0302296c0254181847610048a18d4880cb019463b89491f2d05b630885f4828f15c425d822713ae43fa07dc5f700d7126c3084065959a09043df84248097012c2dc400380ca000c07d814702da07ec1cd839d22a606041df806b0182454c251859e83032b0c2698181075e0c6c4e98f7f1f163e5415580d705b21d5c96e8f9f0c4e3dec12b8f9a842755847cf406583f605b4561814701f61af400184d3075e2dfc032825912920ce49ec8e051b363e6c14093dd004216cc09b933d06d602f48ba918680cb019435e8b7f067208dc09b80210456113c12e41fb800603ec0a3816d03f60e741378835090a0ef41df82e10736454c561857d09a610ac109808b12923b647ca8f9b04aa0ff47bd4213890a10ac4e98d9b1efe3b647ca8f75046a084c142cf1713e9084e6cd93d9066a04dc5628f6d04263dec03a81951f0a00bc15894ee84df051c00180fb02da07ec5c5839b073a454c7ca86251f1507ee35e83af06722dfc9ec81fb04de2524140c31b1efe3e3c7b6845f1f0909be35e8b7f06722b0c9ee802105fe0d0499e83c3050907ee35e8b7f067208dc5a7416d828e03ec001823d02da0934128823722a62e2c7c58f950c4e3e6a0b6c4d302da0e547678ee113ea06060458b8b1f2e14741919205099905b60c0808b02da093c35f910683031af45bf84d313a62b8c7cb416d81161af45bf818f047a08dc2b480c102da070c12587e682db1af45bf8afb15e1051e07d814700050556863906d146242b20a3c5471a5e4fa432184d907fe29044f840fb8006134c0a385891f2e03ec0b6815505c209641be910682db134c2c485e902d9055600184d3028e16247cb80fb00a606040aa84d30b120dcc26989d3097a2d248a741559cfe0f1c19c9509037e04640d587e10ae2) (ReplayFast.packedGroup 6 0x422c015902d027e00040378f7f002a017c0a282111f8614c40d5813721b6274a057cf7f211600ac816814523063f0a056c29704c1003e007813f063a3dfc02f8ee90e22544c5c540899d0a098a007c00f1f86422c0a28f7e801f003c09f802b205a06ac09b801b1c5e04ec000805f000607ba007c02b205a06ac0079085027e00040448135002a3dfc84581511de21124037408981123dfc015902d035604fc0008e2d1c5e4bd40f790db116a541c4e9808b211e09549e181c2811341f40079085027e000418e8fe906ad010677880378876422a007c13f0002003c2158431085e3bc4847806f04b2006483e900101d1003e0078ef1015a3ce2007cf39006e0224009804120c63dfc057907d21f60ecc375800f286d02be01b802b205a029c057879707ea138484540af819600ac816813f0dd61eac87c84af030e15f4a018ffa811304fc000806f089e423c0448f3904a6418c01b80af0e721e5c7fe800f043902be01b80cb0535029e24584892122501c8464089829a423a015cf7f029e422a000c02b01ca3ce406c824301ca3ce406c8ef1009a037483e8001211a00ac816819b011242242c18489014e0d3406180af270207e436d86e121061ccc1aa81dd1ff60b5421440e59efe02248448001211a00ac816858309120d34061803303124c8404340ada66e51fa015c0af016202cc4058f3901c23bc4015834d01863ddca3f400180024e0a034d2f31ff50006044908909ee01a484280ad01ca3bc46e086db251214148458fc30002420c7518f7e81cb02b427b80892112030c06c80e11e7240b4282908b1f8616140cb80e51efd02b605680e1205a141484581491f8502b677885050ad501a627b8089211201a42459091243614148478fc301f23bc42b580ac81f3022484480e3029902b68478089211202cc05880ad01f240b473c814d8c4e41f207ccef101f21b6c94487db292203bc0c240f99de20d349c04069a11601a40a98ef1029a03e20a9c0a7015a010c1ed9333276a489a07cc0691de20ef407c902d069a00048ce86e12701000607c902d032e13dc053834d0112422406192cd0fb6524418d80011ff6390c1d783a681f313dc053834d016602bc058880b1e723d8c36d928901f23f0ca4883e11ff503e6053832d01f2059c0f3939480d302cc05880ad21060f0c79c8069205a038473c907d055a054c0d183bc82a73bc40158073069a030c95b4069a10606fc0a98ef101c60f1c84581531de2038c83e83b1055a06641e18f39069a0224844858500d205241de406980e62c0c47088d100d2208a0a9c19907863ce403984f7014e0d34044908901860134015908b0b0a054c1d394f50db61b8494487a10e660adc1bd94cf1d1a3fec7e183590b490f0e044908901b2037406d8ef120fa40b41d881990f96422a1d3c58502a64e1ca7a40a7874e029c778834d14da029c18ecef1211605360a88f7e814f03640708f39205a029c0c48f7e814f036479c808921120c74842908b01c240b42c280e320fa05341a680c321f21bb437887330f3612bc30f80a70c4e424469d908f0292113c13783bd8a0a3f0a18ec0e320fa05340449089016638b471783db0892108418e83578c4e423a0a6c089211242340a6857f211505361d383570dd64b640a6907d01ce038c1e18ef086af42341ab83bc878740b4015834d29ea422a1decef101c209d4816405580aa3dfa1d3cf3901ba41f40a6c0892112187c3139091029a423a1abc02b0112422424488cb069b0224844908b087610b421c8ef1210a423c0718323a4360bde83e80e98c3e4242072c189079a48ea044c0892122039477880e921160b8e21a843f210a486c84740e981d2039477880df14da3ce20c2d0e71ff505362e38b1481d3039477880e9029a40b2044d08b01ca037c79c80e9205a06148428ef1005610d4a7a86dd256a039477880df1e7200ac061808884f70d5c83c42759f8a3dfa0c2d48f088a02cc1ed919f01d641f415780e51de2037c79c802b00e603a4816908b02a606140508fc304ea123c8b0908684eb065c0619284830b039477880e9205a422c0a980eb20fa0abc02680df1e7201cc06180af211a1604248819b19d206142728ffa848740b4778814d829a3dfa11cc9cb039e254a115cdab1b521aaa110c05f169508560458f6e842320c44db8a53020e2cda080c8470cda1d6c1488100841f0c8c4bf420b8876232a0f6d057278a17da0f2c55302d6273a0e4c1c9074d064608388b9039206420e9ca6b174629545a541d1954a2db45978f81100a1e3c0c78b0b0116074430c915103430dcc1bc81a083a32a945b683b526560dcc0d0cad71635063e13a834c8317155c48d89028303155c40392c682ef00fc2c98299254504e6215818127261094978802302722c320aac239041e0bda099c05f16e103d607980c98a76068204dc05f02d21a5404d839b073a032407a800321b604cc92e88350ada107c45a8b8b0316454c2cf413380be032434a80f5000622d486d809b073a0e6c099836d11de030420f81548267017c34a80c901ea000c04d839d073604cc060841f01360e6c1ce80c901ea017c34a8003116a04cc06090db02ab2e2c209818a8267017c064869501ea000c04d839d07361af40b488ef03da1aa42d380b30cf6436c02f937f22a6039409981c304b609040bb41338d4e))) (q (ReplayFast.packedGroup 6 0x189c30d907d05e2424201fc0bb21123bc4068804d0002022484181a304c6029c958934320f100ae0208f39010e00fc022908d01063fec8458f7f001e000404b846f08e63c7c8449085085a15fc270809d0a6614dc27b84f90cfe00ac7e182c92306060c816409d8afe12242168f7f01e6003c3e187c10f8a491c94487ab18ae511c25781831f86035c816870520f9021e022908d00823ce422c80870156027a022c09d00823ce47bf908b08e64214270803b08de4224216804501063fec079800f015a315c383879507e902b67bf908b210a138478f8bf102d6332204ec49f287a027204fc0ad211102760208f390002025a022c345093e020c7fd80411e72422c7bf800f00023b2c842803b09c202748168e73008a46b204ec0f303063edc3a640459efe422c0208f39093e3b2c84284e100760d140418ffb01e6003c153827d20f2011408b8d8b0dfd01160208f390002011404b801928bd01167bf80831ff6060c81680411e720204232809d0c9e4ccc9ef803f008a096a04ec27d06c636d41608b331ad6096a04ac015060a36d404a408380823ce404080010106422404e908d093e06d406090e7246e005401180fd012a464c5f48d7b05820bda04ec09d00823ce422c8083211202ac8458f7f001e1c4423990851e3e13842168a5300da254a04ec0411e72116404190890156422c2bf84891efe1c44239908500761384216809d095e1eac3cb83f4813b020c844908b00823ce422c80ab0e2211cc842842d1efe00ec6b5857f09120594007809f013a035406b902d20fa0d3414692551f8641e483184f903fe157c3f4818c81573bc4068808681070104a1f8f388083422c7bf8033008240b40638189063a002c84680831ff6458484284e128863f0c0a0857d1ff1020e020902d063a42347bf81890016422c0fc81b901061c0c10840838e620872020c45901060b5484681af000239cc24f8ef1211602041f180411ff646b436f817b246e510c00a80fd04fa057c4758100808303147bf81870e02097402090848107422c7bf800f000238b41f1829b210a1384041844d22be459419684f71f8602ac7fd8fbb1a065242055d1ad0b5e02040d4927706ae120c13e80aa81070a6c24e808321163dfc71690890016061c7fd81a9069a3f0c1ac80cb211a45cca9085768197032c24484f904850d660bd83579bce0e4c0408021002a03f426d91ac86ab1bd4846434d8352487a196c15721163dfc0078001072601bc280804309e24214191c4e113990c767bf80332116003c063819b031216046b642d59de2031404340ad88de210c225844d1de2033c056907c810f422c8438f7f1de200b40078087211210ec2bf8489026b355402b40699efe06ac0d880692059021e8458ef1001e45cc237846d1e72421421a8a6c801b10fc845400b810e002c84482570269002e8318f7f001a002c84480cb00663532043cef1001e1fda006c00d1efe00cc007808700820b543ee8ef085ab0034043829b808611241c991731e8e2aea09ac135211d021e845800d2112032c7bf8033001e021c3758703022e0a6c77882d501f310e407c908e85ab00340078f7f00664224845908705363bc406580870de21e6c24384af0afe42341ed844927924c2452c429b88761f72006d089210a0034130c42d211500368449085001e3dfc84590f90dd61c0c06584e118ae0034416425d9efe00cc00787dc808345cc215839307ba11b423880411b8a0772121c0731efe003c00080f1034a38ec9e782a70e161d6c95a8fc5205908ce7bf923b1d6e1c2a108cf7f030603cc007908b18ae084210ec00124f212547bf871b0e9a087483e92b10582557210ec195001e034c0ec908b0afa07e42c091a5211907e67bf81f91de203343808211a2c242120fcc1bf02ba3f0c7bf80f3001e076c8428c570dfe4a24a4884f71c55075e06981d681d341f4074908883bb010c203402b80560f6c0ee80430892101a0eec02b03ba07e42018549090107e61ed8047080d07768448ef101a23dfc016800f0856111c02b908f0db61b84944873303ba07be49a80010c4e186c83e823321210776845857d1efe065c846859f288e06ac7e141979efe003c0dc81af036a3f0c8168ffb0306551a072cdc11bbe0972015cf7f210a4224845802b1f8603c4072902d0b3e065c251924903063fec0da857a81cb3dfc8429089211610b4270857d001e03940ee802b1f864214844908b085a3dfc270839318ce13e48468c5b0b2211ea0eec1f9210a422c7bf84e1001e2732015cf7f210a422c270800f1c5e07740d581ef2322055c412802a83df4214844908b085a3dfc270857d001e03967788dc101ca1b9422b879b04ba2a0c84341dd8b3e40b48429089211610b47bf84e103ba058c0f78a5303f3113c6cf41ef9efe060ca218ffa83bb3dfc00793d912a6060c7fd41858c8a37920b3c03129e904ee007842b08923bc4068813a82a710d4845414988e60522020c04121110536ac88f38829353dc843413b88e6421c2438d56826f13dc27c842109464232072c00f1b821b943cd86e10eaa14cc12e84f701c904d6129814c81f3096419140e58726421a06ec44d1de1030e1ea83ec815f125c90b400f801e0c72015c05f000604ea007c00f211204fc0ed802b205a02bc2cc84f5001e422422680c281b30fc47bf40c3815e) (q (ReplayFast.packedGroup 6 0x421401d8007001e10ac02b86e10eaa422c2c08e4480ab113402a8fc31efe021c0798ffb0362029c2d2408780aa3f0c043907d04a6418c05280a300664214003819b0056421c7bf800f0002027483c82b7056a07fc84190910d9a0f5cab1873300fa01ec2be8f2503b1027602a8fc3010e41f4153807f013a424415d9083036e2f8a04ec02b210e001c2468f7f25ce558c0d8857d1ff6060c064408780020ab415482af210641e4848807f07ad01560159087006642141ea8f7f000e123491d870b25ca00ac22e9086808b467437080548067027c7e18f7f013a48ec94587310066003c04380a32a8e15f4022842b04663ce423a84ba810f001c04f8fc3013a3dfc078802b210e12340cd8079001e021c71d40a780fa000415380c10936424415d82b504f6420a04fc0330056421c003848d1efe422c2c0809d244603d47fd409d89ee523a022d08b0066001c0cd800f0b0201140ec8087818e0532022c72f256a021c7bf8007033600cc2c0804529023bc2043cf7f1f8a3ce2022c02d29ea4b6c13640339efe06240a64007837e00ac8438f7f211a422c0038487091e42248488033008a3bc401694f50db64a240439085088a02841ed8fc3026e48ea043c1bf211a00ac8438007090e422424790910066422c7bf80451de200b4a7a86dd0ea613840614045837e42340159087000e121c844848f212200cc8458f7f089a011484284e1010606e42828d5d1a8609bc38f80231dc6423c638808b0279020e7bf908b09c206fc0078fc302ba03c47748d5b1e7100ce845800108560b8c7788045210a10cc847826f2002141400c88f0800f422c84681bf0066424400382e31de2021c844800b01063ce2043c0332122422c00382e31de210ac84681bf010e4214022c04503b5021e01990912116001c1718ef10856021c8468433211e029c1378f3909ee14141198fc2800f00cc848808721060664845908d0056421c03c8f7f0002001c778802d019a53d408086dd0dc20ab415b92b50e6641f42358275032e06d479c85851ff60a3484481830e022c7c8424007806642440439083211642340df802b210e3dfc000809f000e027415b846b036a06e47fd815d01e6060c05681db210a0f54aa283f10f2a1c1a056cf7f211a00cc8488001010e420c04f8007013a0adc23581b51ff6060c0798199211606fc844800b24923ce40659084800f422c84681bf1efe013c0038fc301a6002c79c80cb210a138405640d3809e3f0c282908b1efe51142268d43210a3b8c27088f2813f4234253908b037e3dfc0078e2d1c5e035406380d321123ce483e807b25ce06e40ae959102ee3ba484284c12a260c8a04ed08d00664244253808721060664845802b210e01e47bf8001268a2f2495a86d104ea3ce403d809d03063fec0da80c105861b2c83e409d833200ac84380790f421cb494d8797001e33a40eb8d3b0afa41f4844956308a2027c8424033810e420c0cc908b211a06fc015908700f23dfc15d809d210a035c79c8033018e002c08b81011de203640ed4101809a040208bcf7f01ae3ce40c480c7013a4214043908305760664845908d0056421c03c842b022e3bc4026929b145202847e141178856035c79c800b013a421484681bf0002010c03780d9a88a057206bc09d210a422c84681bf01b2045c778808301ad045e000843b1bd2422206cc08721060aec0cc908b0056421c03c8f7f01b23bc4026802d019a040691794f481b30274842908d037e032a06bd5912111032e22480a116250276043908305760664845802b210e01e47bf800f09c2025c778809d009e001c7e18d5b1e72029c056c02b210e0f547bf803b001e0fb43cc86c3022e060c055d2231ff5029e1f5908b085a10cc84480a7211d0276015908700f2422c043908303320aec04b8ef107d63dfc04e842d0866422484780a71e72031c75b9344814f10ac841908b211a06fc23b8ee904b213d40ae907d078e14146ae83b10bce1bca04ec02b210e01e484580872106066415d80971de23dfc27083eb211a027406a80c721123ce4226847709ea31b204fc02b210e0f5406c409d8056421c03c819905760f547bf84e100764a6c3cb83ec812f013421a80cd245e059a043d08b0056421c7bf8097210a00ec27083d5010e3bc421a8f3502cd021e7bf908b012e4214270908d001e000404390911ac235ec79c807d1ab603cc7fd40879efe025c842803b211a06ec00080870932392483c81bf056a02746be807d00f63fec3ac8f3910321faa04ec02b210e41e4842907d013a095c8318e250ea2116c4c4409da0fa18748474097a11a000404380971de2027484789351af635f4848861d20f9027622881bb00021264724907904ae0964831907d03fe3dfc0008a810ef63ce204bd08d0376000404384991c9241e4845802b210e01e47bf800f019a025c1719091291e511415a84f7278e3f0a04bc0cd1efe00b4043908b29ea1b7495a95910f4e3ce2043d08b211a00ac8438f7f001e0004844800b01aa161479c807b1af642440438ef1005a039421d94f5210a1b6c372861f008e1d1c3cd907d0292026414b907920c607fca794087a11a42240058f39000201ec6bd9091010e096430d908e810f002c79c908d2112000403d8d7b05ed020e845842b085a3ba4842804581420572005cf7f0312002a020c9350002) (ReplayFast.packedGroup 6 0x22653b8069150d021e5f881111471020e36a8b5680d3155c48140579406017c5528ad900aa044490c919b0a4a2b7c5638af50cba105c57785dd1eb25014555405580be01144c38b4b16e219745c5931716bd011618380690f9e01145c58056808b01a43e7890f0d2a015418389170cfe27844cf887f0d7e152427b8083008a24ac0149205011618840be84b51b45020e4f080690f9e0c1c1d7837900662e2c1d28f8e80d3243c02a8307122e01a44f0899f10fe20a44e1804500820c8463692d11379010613c847d06d24ccc5278373006627544d88219008101a6487805512aa336c32e91f7100a1e3c4e683071716074c7a7816905fa08644c6804480af3d5c4be887a80ab25c49688ad88067022c0194045965e30cc96889ac80832d6c0208d790d0a2ef43fc914b1d122f0a020c5dd0c460d0c69f8c4c807f033ca7e403b82d64bea01bc3790e1100ce3849313100a1e3c934402d888e4e4a015c5490385003e2918cea801b2deca3f400b86621c6482f400781620b0c6ed4001801e002c778800108563dfc016800d210a111484480d100ae1b943cd802b210e121c223908f2116001c81684af0afe42340d78040801b00042158f7f00163bc4016800f13823dfc84584e100163bc4015908707aa0004016842b1e6500060058ef1000242140a9800d001e00046e88f7f210a422c27089b70016057c094896b0056421c019908d07aa3bc401683ed0f261e44729817b1ff500ce0068001210a002c7788f7f001e141427f815f211613c42708435136d0036003902d0066422401b800d06a900de00090850016054c778400d9efe002c778802d001e016c0159087001a10840118001210a0f54003902d0db61e44729951f1ff500ce0159087000242140058ef1001e10c46e080e50db615f43c8857120060e04846400d800242140058ef10056421c00784970946422484684311b82039463c86db0a9e089a000c00b1de20f6c00084f7291e1084844848509464234845843b006d000601990890056421c006921b2122123c0058ef1211610ec000908d006f15fc0224001801600dc01d8007205a00040d7850502be07c201bc0332112002c778803718f100ee01990890056421c006921b2122123c2be800b1de200dc02240338002015479c84970056421c006921b2122123c7bf80331f86028484684c30afa02ac0798187019100ce00080551e72125c0159087001a486c848848f007600cc846403b80163bc40628f7f005a003c0d28243279e3fec38581870df100360058ef10002423c01d9089007e3f0c02a8f39001a3dfc078908f126a002c778800f1ec61b6c944811f1d460694841908d1afa098a02ac4751cc900fe8b4948f092e423c49a83db1efe002c778802d000e40b4015908700f2003c00081ab01420034148908d28ca0a9c246803f2106069c02a92e720fa033c9424055a106423484893e10d5e542454f403f892e423c49a800b000e0224816403ba11e001c816803b1f8606ac0f7403b801e002c778908f087a3dfc01680d100ae1b6c94492d9095224d4003902d00024f3ca4881a51ff64234251803f0eb5002e02a90892116002c84784390075002e005805500d100ee845800b08920f6c003902d0002010c03781571f8604dc63c803b116a0772034d21b04b203a201dc06900764232034c00b0892422c1ed8007205a0004021806f02ae3f0c09b8c7900be01548448f7f001e15fca238b3918be1c4c7a387a918d614d408892c08077001c81681af2699002e8458055211200ac8438f7f210a00ec1ea842d09c20fb4005879280ab113424b8007205a0154a47804315763d1c45a87fe80ab422c2268007205a3dfc007908509c201547e1815723063ba49f48f3912a6488c0c38ffa80ab422c842844d0056421c1ea8f7f09c200ec1f98f7f000e40b43c99289288e0d52022cf7f001e00b406881348067001c37a902c80171e44a744007806601548428045000e42242c1854d037e002c0268ef12116167c07c88f48017001c01990890b0603540159087091a066c03c8f7f001e002c94d8ce92516060c7fd80332112488c7e180690c2e4242005c03300163ce402a9085008e01140439091055e020c83e408787b641ec98640699efe0154842804500d1020e153803300163ce402a9085008e00047168e2f05760ad4841907901320a3423c83c105d101a691d84f70ec90156022803300163ce400390890b0600ac843848d03363dfc00783d501ca3bc4130805f00760fac06a84af0f561eb43cb873307da076408881bd1671011600380332112160c06a802b210e12347bf842b008a421401d83d5095e1eac3cb944121150116019800b1e72001c8448583000204ec3fa4033808a00ac8438033210a001c246819b00f23dfc84580971de201547fd80692446020a034c02b210e01e40199085000e12340cd8045012e037202ac0f3030614ecaa28fb3050501160199085000e00ac8438f7f00020a9c02a84f7008a3bc422684971a86109c00f80c12116020c771930909c206c47fd853b18ea332a022c2a7000e0114043842b1efe000424b844b2116423ca2389351f8601a406040878066014c04e40698056421c0d8944b00d10156051803300aa3bc4043809d9de2421400381bf1efe003c84581630b02138421a89bb27d226da043cf7f0066))))) (q (q (q (ReplayFast.packedGroup 6 0x137c502404f8226013c35d91d50c8a36f475991fb142a04244c381eb143221c45088e210209044e02781110216255c35d91811d6607ac50c82590436217c33e404f8d7647543228dbd009e044c35d8eb316ad044e02786bb1d6652c2082cd6b0eb1013e26486bb23aa19146de85ff009e2d9428582870aae4d244c3938b102a04643e38e0702b9013e0c486bb23aa196c088810502260bb454385ff0992142c2ab9349026e23149c58811009e1fc442986c0831347ec0c486bb23aa19146de8088831306248fd8ba283131aec8ea864323f635245ce408981122c2a0c3ccf3051e34220c1ccf10a32060c5118a2d1919060e67885151a2905fe058852b25d202c20becaaf180905dea5d8cd8819308e44d440a3a60a301204fc0a3013e062c69340a3813e341c0b587d126ce2efc1bc91fb189d027e0bb855702fa027c051817f1022565c0c140a3813e552c0bf8810813f03240be80a30bca19c40b180e90b5e0d142ab84f70afa15c40c3816b284e39543e685fd0fbe391c2fa91bb05f215bc34686190c2a1aec86b89ad051a093404f41878bca19c434686bb1881028e0be818702c603a427b80b10956144c0c085fd0145061e0bb855702fe2044acb954b030731348fd8bbc82ff05dc3e694271a0905f60bb818b1a4616bc34a85570cce13dc2be857102fa204435a959706e60d146848bc102d619e48098e8302fe566c329417d83161f34a138d0882ef058c2ff9349026e204405887cd284e0aaca898cc882cf508c0c18aae82c705dc0b1816702fa21bc656416382c605f60648c2882c7058c4378177831632c20b3d34910261ff40bb8cb1269220543e388170f1e155c84a8c2906f255ca0b1c17d02ce058a0beca63026e29420b3c55702d6509c72a87cd0bfe1f7c63184ab02cd05de333851512361a0a0b3c5130b0d058e6508c5d026f144c09b4135908e04d20a9c4ab1659012e33a867f28f2012c34c91d4829b2b049ae414981161a120a0c1d513f904ee6e286a10d1d04de2558b30826b06a453a411f8212072208bc5af069504562a48afa820315e44e140f98b6e085a07ac657083503ce21a816681e3178c5a240e98c0e540a072d4650e1903760fe823081b316d420640d788562b7206ac6a11b89034e3458dc48193073c1a440c381164c4a058c0b1183e032c5ca80d301962e5406180c917c1030e0618c9101962e5404580b1183e05bc59d90372409030e0658b950162307c64080c301aa034e8fd8c8e8187034c2a680b1183e293464784d501962e5464888f72472322c6468c611fc6030a069c0cb172a32440698c8f0cba022c34288030f8e0354a4c89bd116a321408a921314ad0356648865d01962e5404586850ff2452c63c931d0bfa17fc64688971915034e0658b95016247ec60f40cb81960c6c4558c8f0162307c5638c6106da37cc64640cb8162307c0b78b3b01aa034c5f08a57206e032c6dc40d599220e1c5f080d38162307c1b2869701aa0c6c4558c8f01a62c6464240d58162307c0b78b3b192219a452b80d518da50943ae8ac722963234acb91ef0d6212e45f040d58162307c18d88ab191e03545f08365191a37cc63040d594ae32441c3959710221dcca4480cb82d63202058c0b1190a032c5ca8a5719222c64ac040b1819622ac64780b10d2e2b1c1b480d3952e3182065c0d3019502c66488be106f202c406a8033191d03560589397019602c65f08b9502fa32445638c61191a1a5452b8c8102d61f440588c8518f200d454b40cb992232145638c61191a032c5f0837914ae570c3c381e51901032e1d78c9111ee0bf41b48ad704f236d41798c8106e60e7c065847d02ca323c9b3865518f20cac010801509b6140a069cac718c2323434a80d317c203241b48a97191d034e648837900664e5c64740c985fa0324065cc910116197434287f922960dcc8a88e890bfa1e92064cac717d23232063c7730525031632f909a8187195c26a841d154502c61c39366815b044466740ab8bc635e2053ce0d1341028e7238420801b0c6c8808f05220e3d3485680010876003204fc13f0c01026640692de812f22a4a1a408782d64be40e78a9d0aa215541db83bb06ee1cf2034c249164e16c2020c055013201040508069010e017c585921901130444513408780aa015c02080a1011601a450880871a32025c5b2869d0111021e02a805700822844050808719ea0c4c32e87a2810f015402b80410116028403486d5203a021c2ab8a04810f015c80e808b12062812034c0570082026402a8cbd1412336c5088069199d010602f809900822c2c5d180839752466c513404180ae027c0208c3319b600cc1b98ad71565010604f808b00be015c0208a0526261fec3d994b30a1e07445098a4700660dcc1bc8ad7010d010604f808b00be015c33f8909010629f42b0885b134a143c190931316ae29dc4da804117ed020e90c8082813f017c50f8b6c8133017c04c866301461a1c3fd88050ebe1e3c314818f013d029622c950c8147026453e80a3037e26941bf88d9081d028e2b0885b096a026453e859f0a9a26941bf83828143158450e885a8133026402b805500be284442d809f96e228147ab409980ae015402f8a1110b602645b2809d999e463c5434099831632f45ab92a514ed025e0b78a1d06da3454494952f1b7a08a4327840d28c1) (q (ReplayFast.packedGroup 6 0x2f2c3f18d268243212c8258a8a821f03dc6e884d5011a01ec45a811d000a05cc1ed840505b6043a002c0bd26aa3b04090812d27aa29140d587591eea40fc8218f311fe2001481e4121963a142208ec8b500f6023427b811d037206bc0da81bb0eb205745228f7520823cc47f890391f7205140908e36823b22d49a6407b916a1c4407b807b14e6374203dc71103e601ec52280b113ba037c69c407b80f6520c68780472a01043e01a91711ba103de20b80f7011e017c6b8808d19622d0c8d58b9d138a3d6c0838a6081ef374433984470d21023e6e884d52afe35c404683f7021e04746e2854701ee04c4047886912f24662098c1292446009c9e982d104d1023e20b810f07ee35c48c5808f22e6104c13986110be503de2db80f6823b371408e810f1ae202343508df92b1a06b41df897b09ce09cc1d6411d9b8a1a845bf40f784ee023a069c02726665282046c08d1e8e32ba046c00d011a193c26a8fe322e617cc6e880492436070c0698cb0811f17d41cc85f8811b003432794d1001a0bfc76d828b001b03dc04688b50d2a24c42da85b7122219ec01a84d50cae37446a48dc50d420474098800d0652070c01383ff03e612ec70b808f2a2e177c09a400d8d2a01241ef919700fe01ec49a83a3048e130412982550019047626a8d49116a023407b81f31ba21a54498811708920f6207bc695126204bca028116811b22d433d84d5011a04bc9e68db6811b1a5449885b5006a023407b811c811b374426a867b006a195c194808d01ee0ffc101408d9222088c046411d85c20e8c1c8408d8cf600d426a86570652080c1708fe1011a011c08e84f2826b258c82e40ed8cf604c422480f709ba142401180150826111407686570d3e1a9416b8137232611fc09c8eaf02b6169c09a41398d4a072c011919308fe06d400d8091018208041cf8270826f03b432b82d7026219ec222801b002a104c26e84170a12072c09b86a50c721a9c34f81b507de10247fc9237145e169a09bc0ed0262111c2248655280a25c41be81431b5104d60f9831681db04c426e81cb0cf614240da81370262137420b81cb26be258400a80210036008c2c5867b088e1114209844901ee14240da830105ae04e42308035280a08640b2805f067a0b6c1b981351e2e03b44c3880d23c2268209ac13503e646342f882a08273006c098841703964d7c4b0841328f250140da92370272022c4858317246e017c9af93c30c5e25247d58f6b1dbe052c4b84139836a48dc9af8285278605d207bc1cb0cf61374098850901ee080209bc8b510f1023e0e3808e82272e2c084cd9b1b3a1aaa082c209040e0d848da40cb880e011c15240ad894a271a027c05f009e47ec58590950d763acc056804f16ad02b609c80cb020a013c0898987026e2d94056810916d904e60278b708227425409f804f0d7621bc75991fb16ae02c408d851b0271013e84a804f10de1aec7599392815b1aec75991fb015a07ac20c404fa3f6013c5e191fb0d763acc8ea8105009e42540588ba9026e2edc5ce858f1555013e08281630bfe1aec84a91d50226013c32d86410c8a3acc0588137122a477c3ae8c9b22962b7c67882e50d6220244f24163a12a02c435d9095022621bc75984ab02c6144c97890fc82c71aec7598cf48227425443786bb1d66044c0b180b125e2399c7378f07086a43c20b1c11323f61aec43791d5020a0bb4027865b0c863acc2ff8119000216fc0b18c79191237c4639849323bd058e02786bb10de3acc9788e6a8233109421380250489044e35d91d50c86041402784f102323e742ff81131a51046635d91811d6609ba089c2ed009e0c2c3b1879f0162041435d91810bfe17f412c80530bb63acc0898c7b1a32042635d918104b204241dc80ad093225ba089c2cf088504164378d250d763acc4379181020a17ac6898aef19de02c45bf83730a2624b2082c6bb23aa190c0828df1230221bc75985eb2725041643786bb23aa044c656810510de1aec8ea8eb323f6163c57b8ae1155a04243da8972822732642c78ada821302b435d8eb323f607ac20c91d52302163c2a4811504b219f2082c05f10de2daa056c1eb0d76460475991fb0b421aa410d82591465013e02786bb23aa19146de886f16d602b4084804f10de326408880ad009e21bc53140ad8226042402786bb10de3acc08280ad143a15249788a2a820b21bc0278109023215f408241199532044466e40ad815a2a22082c1050d763acc2ab81190a16477208cc86f009e042466a41138212013c35d91d50c8a36f4437895882131aec8ea86431a92013c4378a630d764754321804f10de352465b86bb23aa190c2788d491a5e0414027864110de2b3c65a8b170942329c0b18be6820b013c35d91d50c8621bc7598105197e352464e41058d7647543228dbd1d6621bc0278b59022229e2027c6bb1d66041484a804f23aa190c43781191979041635d91810bd6013c8ea8643020a044c6a48ccf021202c2089c6bb1d6621bc8ea8643009e46042f58105022604669c984f08227333c62d8109826e336a082c6bb23aa19146de86431a5e04240828b8a82131aec8ea86431a5e013c3228dbd0b1e252435d91d50b1e190c6978eb323f607ac4388a191c4235ac3ac8a00820b1aec8c085eb03d62864033825904360bec1dc404f809e1aec8ea86451b7a) (ReplayFast.packedGroup 6 0x6ae31c86350c7a1a9c32a82c1057a4f7c16181a986760d6c5e581cd1d3d067e31c86350c7a0b040cf408583fa021436441a595da34820d1c4f700e5067e9ef819d867608b20cdccc1065e205a034c55300d106666bc8b9c832f2d946678bb7150e344c08885dd1eb50646ad88506831f0c0c3c2418d96b61a1c33f947283132d946a78c04830b0104566414b8432052a008c5ad0b561cec008417d838608643af8b43260a2f920bac219106d032e96a80ca82db267c93388b513b5058e0e182191686425c5ce415d941e070c10c8d79177d052e0a58aa08147028c5b24087829220143c788030f8e1fec3d9875f0e4a342c9dd815d16ca2cd45918a1b1132148404384e282bb4c140cf415b9dfa22e20a5d305156905260459313029605243308cf48297052c046808b26262bd20a5c1490cbe022c9898d250296022c344931302b6105c0b8852882b7022c34493130cfe105c88d414b8296022c34481490cbe4c4c33f911b082e25420a5c08b2626052432f86890e96277c20b85288217042c7ee400d801a3bda0a2c00d2b1500e60068038828700344c84139801a1bf209bc00d256d04760068e8e8217003436240f1801a1c3a069c00d25350046006801080e701cc73f40c5a94e348a061cb272a1d01e66958a931a2e1f446074077999229fc088819c80eb042c19b40738052366a038ccd90a4e02c2034cbe904f20dcc94c9552808f48dc05d80bd02d90036023800d0ff6052c02380c5115e00343fd86630d0a17744998069102224dc43a9435257a24fa034c93f001a1fec0238069262601d403b80c5008e19741a7800d0f0e18749954069801a1fec02380c5113e4c4c408923f0f0e18749c6400d80be21d40348937008e01cc10c807100f2034c061814905fa2434330800d1231034e039821910ea01e402381c3126e03141d789d480f31dcc0a1407380e61d7c0a2407380d21d7c02380c30292450444d407180f201d43e6881d09be21d40348937018a0ebc02381370272248c06189d480d3017c034807110c101a6039807100d21fe48a58725018a017c069811d16c9034e49b8279018a011c45a888911361984069837306fe2b5c43e407380be01c43b980c500ea01dc078407180e21dcc463407190ea031403488050f1e1d7c49b807104f201cc23e89d1126e0da42a580c504f201e403b821906120bac6da8be905e60dcc1da82d309ce1b7c2798473214d01ce02380730432070a039c75f0f9a0c24318807500f2150c48e4069920e1f34392807500f201cc40e805f00d2302442441378386011a078c8811baa226a062c047026e03c4062893281e3056c09b80f1008e24fc98985e3082e22aa078c04711ca056c09b8913229203c4aa68827115618cc493415b808e04dc0a5c0c3127d051645792b31121050e463889082731f343b9807500f201a40a190bf0271050e3e68773117e42fc0344139903a230a034c07500f201a209bc8e510ea24dc09b893e81a71acc74480d2826f214c3fd87cd0e4a01d403c807300be224460489070af2062449340d38bfa529c4994069910e2074445404790ea24ec03a807900e6011c034892310ba24bc069890d103a1f4c3958c0911360dbc0c2831481a724ec0238069125e1ae442e892300ea01e403985471b8a2464267818d037e056a034c047124e247449b8069008e24ec09c813700ea01e406988d3152e0da401a815d11b61ddc3db854481a724ec09b807500ee052c3e987b70e561de440a8dd502860da4069855d26ce4e5c8708144828724ec09c807500e62a5c0a188bd18121d24442414b80ea01e440e8545028600d4489414392761ae432a81392a622a5c2a388fa81a70da401a88c080d3215c023884f02861edc06980688287212403a8079103a151442088b5108901a64198047109e04dc41d893b02721ddc40a8163247e0da413c85fd152e01a2069c84902861edc069414380ea01e440e85451082023442240d3927604e43bb816306d22a5c41f4047826e01d403c80770afa011c41d885d109205d46d0855302961f4c419877902c60bf442b827917d207b48554047826e24ec038807500f201cc02f817d124623b444d8ab7039e1c9c3918729031a1d848e681430f1a131c26584cf0a820da448689190a9a19cc0468509116e488c0c892b3077620ac10c82d31ba204a415283db008e034a0bec05f00ea01e40be8ab70e4647340c4cda1123905f60ba813700e201d403c8073110623746d087d30e561de460490bf11ae22ec47488d3020b1b6478f8021020a14ba0bac6a306de0da401a817d02ea20e40b188450ef20ac20bac93b026e01d403b8ab70e46452c9678dd511824c1c97b817482fb24ec09b88831176236c85f8779102e4c1cacc81759c2e05120b1c13700ea01dc41c8dd51075057649d8139026e22ec46988e3217e07ec441415b8a8e50649f48d2f2b2245842d090cd0dad052e1bf807500f236849889400828b22841bc889e828701d403b92cf028623744918dd51185050e96791cd00ea01e403b8da10a8636344674139a6be378a09bc04f127504d613c87e305a2203c2fb413191fa44ec0b2845905a104861cd87f2823b2adc417410f82fa2d9203dc07f010202dc05c94da800b03dc6e8948309aa023403d88b5023a00140bd810f164e25e41ed9173092e101402481c30242))) (q (ReplayFast.packedGroup 6 0x195c0d192f1112e2c0200cc0b11cfe10b473a80250cae530a003c0250cae006473d8007016200fc21794c31ce900fe003865529f23a1a003c025000e113c7434007800e395c00c86271cf50066012801908aa01aa00cc019004a00fc73a804300e500fe74380b1086639fa018c42d016100be0448ba2804b0094014ce7b000e189472b40258052176c012802e805300a4012844b005f001c1324029805e00940038655006217b42dd80291a8e34f401f8d510b8e17346b18d4120e21df439f8d3325ca210c02c403f9a7a35640038d4701621a9435386550cae100c23a8a7b054a34cc02490fb096212dc06b86eb29964b74060907105963502014c0250162125c02d86550062001c2f685bb0b9a171c24b803f009a4e1450b84f7005202046cc404d8162195401885ed0b76171c2e6803f086a18e40568e3300fe41c4421926d0be61b6c02a403f800e398c7628e3901ba1df439f8d8525ca210c50b8ead13123a92018cd5f007e3b0a017c031004a125c017844b0162013469e805b9c3e10d470c938509ee071a026c031004a00bc22580b10b9a171c24b85bb0cae013402d84bf0806037c04280ad800e351c21a8e5c80b702c401885bb000e016c6a38e6d1c5210d47758e5d24da11d436d8d75046e366202dc0310b761a9402d848109ee00a4040408580fe10d46a0877d1a6502066c9877d1e3101fe719877d1afd016e0588843142e016c71984351a81016e31c85f30b7607f475d873f24da4b9436d80551aa2358c02cc9891aa5015632a86571b2a14c4102404d800e00c4012802f0896171c2e685bb1ab2398c74a8ec51c72013406782ad1dd61df496e92411b0a210c756848f023a034c0a28ebf0326371c2829360809302c432b94c5159100be00386550cae357c7348e231d363b0c067802f007e10ac6e6841700b21b8c36880490e3a097c365823f0baa382437380548093388c01780071cd2033c21580590dc21d5435286a70d3e15f425a822b09c205440e18536807f125c35286a70d3e02c402d938509ee00a41154031806200940248d5f1c46001c7348ec322d2016c02a80ad007e394202ac0071abe39a47118e9b1d923b44067802f055a069c24881368063009431c86550cae1264018807f010202d42fc857710c6070c4a1403180621b9c2ca80070d4e1a7c1e488508063001c0248e691abe009406791691d4e00c470480550dc61b44042405580b203cc02a4085800e39a43658e9a8093195422585ec806300c46a8803d1a7900960128e75009201ce32b84451575009601280071cae3a2c039861d1d0d01ce6a5844b019a02c2035c0071cae188c7434025800e006413182cd0baa01aa00cc655089653e2003c007034601cc00c80b101d6039c2529385010a354200cc1a301ce001c9868019094a0e4c16186a501c601bc084802512de1204146860e821339ec00381a301ce12949c280eb039202c2073c0e7000e19542ef80eb81d6096474340eb80e6352a073c073022618e431a85d90c72068c00383930be601cc1268d5f141e0562039c007016201cc066c4351cfd01ce00386a5034601cc2408a171ce901ce0038657080639d400380b100e643dc2188e7a80e7195c003840300e602c2042c4331ab101ce02a805b887e10d475340559d4a10dc7614031806200bc70c4025849a09640758055000e068c31c86350d4e350c1c9849725e2009400c85d900de0b0caca95630fb2183c1cb93dc80ab068c05c8007003e1082003c6a7000e24d402a81bd06510156003807f0c72020440f4007800e093c042805b00aa068c353869f01ce28cc02a805b01ce001c12a80cd010a10ac4c1807281cf01b402a40cd8bd2001a054c85b0755021600385e9049e02140cf81aa810b001c12a824f0bd20154036805b0856068c07381a302c201cc0db812b03a101ce0d1905900e60c6c6fa80011a96384c73f80cd010a00bc05482b91d164b9c6b38e7b1bfa082a073c6a50d3e168420c8acb082101ce31a863d0676416202dc10900aa04fc003842b034618d431e86a70caa195c03685e9049e09546a580011c2607f4017805b0db649b40738e71067608bc6dd8e211cfe01cc1ae83190a1e2f2a073c0e70c720b047428e41230a0b7418d84a11f3e182c15c8e8a821301540f581a30ae2072a02ac0070caa195c12c8d4b1cfe042402a89f482131a94353869f02a20422089c2591a95001e003811282b319546934007834601b40038159094602f405986390caa105424e84a52146061415981cd1d9906160c18a0f1d85056605e80b3017e12cc3c1830d0e9d001e0ac86390c6a18f40c294a9000e06c44d582dd0b924e6c0ce41b1830a01b4352869f05b6078c9de8992800f0614a5481590d3e195400382db03c606a64358cb0800f18e431a863d0d4e19544d582e905ba184c2e4939b2562001c0d441858caa06c416d8af30346195c0c241b1834618d431e8655036204ac743833d011606ec1598e82836305640d181b1035a074618981d08363056403681a3146a06c20e8c63d0d4e39c474193e7155106c6738863d0d4e05840d8835d15510566036815905be1a9405e81d122a628aa0e8c1a30946072e1898e8282b30b9c16f86a70d3e20d40f083cb079e05620e4c42f1ce9044e35286a70d3e195c32c8112838f00a46c841bd84aa3a1a0dacbe91551) (q (ReplayFast.packedGroup 6 0x8b433f8279009a2ea400284d5116a152c4ea847d25c22edc00a933300d1013600b8bc3045a14647c087fb0f9a04d4026845902ca151400a4059805202c402f8017144e2c2c5068ba28057005c014c0b100b200a4015805b12e2267c03987fb00ea2b6202dc02b016205b4015805900b6001c03b8547002a00ac014805923ee1fec3fc87bb010222d44a28adf1736157405340818ebe001c2a38945132a49d203bc029155602c402c802900560054933807700e6200c3e387f90ed2452c3fd87cd0cc60bb41938aeb15ea154c706855328022f6c27e8de1071a0e2ca3784ad027203c422d927b0e9a368429f84d108b901de03987fb0ebe268c5578f57002a2edc5be93250aa60d9431882eb1b6101ce8fb94be80772f0c5db818b175100ae058805900e600ac558865d298a01dc01d402b80e605bc014802b00b202c42a4889d0a9a02042928ad88103001c0408a05005e38344a28ab880e701cc35e81eb283254d404293612a6a06e443840859e8e00aa040cf57155501ce015854b1b8a00a405883130bde1dbc575402b959a00a602c816f016200a401581c30432058c29580ab176d016e5e18a9514aa27da015c16f00b200a401580b1298a00ec558865d05c2281c02d8569043600541b9895a80b700ac1b682e1074600a402c816f0162016c27382790122024c23e88eb019602fc074846301f611ea02dd4c506da00ec02d8bc31746022425588a70029016e84b8f57156247dc10c87fb053a1d7c3b98267114a064201dc09d176d00ae170802900b202c42a5802b176e34642f193131af234543fc82190c5e452c6e28c050626565a015c54b016200ac98d8014805702c4295805917862a5433182ed0d0e23e43fd88030f9a1f1c6e28cf5029a0052014c6bd06da01640b7802b141e00ec5e182ed0cc635e495c8219140a00a40e1403b8056283c35e836d00b205bc548815d00e618ec00a805b26263d6c3fd875f0ee600ec697819080b7001c02c802b1522057400a854912564d7c35e807316fa05ac6ee402b80b202c400385e30d7a0db4a98802b043215240cc405982de02c4585866300b248ac3fd87b300b62db40408a110af2261c50a8b4b12720052040cb0b0cc62dc45b280778ede01ae2a9801480b705bc55240598a6214ac4c38b6514222a92021c379008648f202ac5fd0bfe031200acae700b2005402a86b91a11015600a807700aa310402c8d09002a2ff402d8b291a09016e53f805f16be066c68540599a0e016c03580590292342c53f89b515ce01fc19a8bfc80ff1fe4402914b0f1e49a44d3407780e6327a035c055002e2eba02cc0551881005602a8c4100b6005467e8a7f1a16073c5fe83491c22044464f8ce31e8e332200accfd1a16005402c8a7f00aa31040e7837f038a4c246824015802a2eba02cc015175e342402a8016802b29fc02a8c4119fa2b9c683800729aa0da40e78d0b05fa015456b8db504f20dcc1cf83a11b02071436f801500462a8c682405580b201ac5728055013601ac5744073800e3052035c05500d601dc35e839516fd01ae03b80730a9a01540278d091a16022c02f8b5f17fa29fc03592050af254d44ce407780b233f2039c00700e61a5402c8cfd1256152464f407380aa013c6848d0b042a0dcc02c8cff0d7a2dfa035c04f1a120154045806b17f9016602a805905fa0e5495592231ba6015402c8169009e3424685818b19c901660278d091a16016402d804f1a1201540458bfd15ce0234035c2ef00ed016e02f8b5e80ab013c6848baf00aa2b9a02cc18b19c5015602f8b5f14fe015450785e30162016466492d1254a278c5088cfc80b3342c07b857919c6062c67e405586da017c5af82ed1a1601dc6bc82190386152c6e28ce3031633f435e80298c7634ba012c1c3043205243fc914b0ff61f343af802515ea2bac64f88590c62133c4c2402586d22b5c13c886d07420e7c0118d80802f005c0128c28802f017c18d8025148e015461d8b2f232a30cc473822d0db2314c00b86a300422f5c55486b718810086010827f06064a1c0c74017804a0c6c11688e7148e015461d8b2f232a30cc36c869506a2005c2fe802906d22afa014c0250636314c59782ed045a2f5c55480291165005e2db8021002e14e4512837080ab009452386631e8e30cc02f8b2f05da044447c92b90a4a1774058841718990096012805500b2070c10c85bb063619fc1b581990265016602a80250b76198c33f836b0d0a1fec02f805506362dc402c8a95004a16ec11686630ebe1dcc95991df043228144ea9513155230442f081671825016602a8af4804b015457a805b0636015411680591a4a24d402f89ed0049016e02a8cb280b3016418d822d1af208640e18f5b0cc61a143fd877300aa2a541ba8c1113aa2bd202cc13300ab198c1bf88d90da5013602683691555013632e822d17122aac13c8db506be193c1b98bf90bfa45443118f0e8093017c5854043a2a2481467b86050e6900fe2ee95788053178c05885dd0cba00a4626803f0d8e105c6a78c3b0eea1de43fe876d102e2994343403f96ce2c1c3b585fd018d00a62ee80290d8e2d9c583876d0c3a480a014cd4f0ee21de430e8817134d00965548b7118a62f0c60885dd0c461dc41da86c70f121db45b34019830e2a4a003c025000e11340144007803239ec0038e7f0caa) (ReplayFast.packedGroup 6 0x1ac0208a6080d705243fd87b300ba284c0208c9a808f005c02e805f140a2a545e18db3141a33d400d80b0807f00fc11681490ff6017c0238a06807f015c02f8a11140d00ae0388029007e01c40148cdb00ae0b845088ccf00d6004e00983c706e600aa038c071003601aa038c07100ae2844170805d0cfe2e8c04495370432425c20b80a880e300fc00b8ba2807f30cc66d803f15660bf4038403f8116336c02b805d0e1200fc66b80430bfa3354a1a8bf080e3336c02b837315662fa466b406b8082325a02ec05d00be2a9202ec05f142a0884099865d151e01ac170836d00ba017c2b18015238e261a02ec05f16ca017400a406b80be005c5978b0b0292068403f405d8cba14848fb87f92296180c3fd87cd0f661c8409291db071e138a01bd32b0c3200da02dc2d901610126a898028808f2a446578cd7151e15243d9875f141e50944929415142604449688bbf01623034678929313e612d434b82fd0cf6004c1f5859f00d248d201aca0f168632cc67b8c0c804f00d4a68864d004d00d68a180278f7e152c7f18d2f10e60214013812700ba059491b8bc50366099c9f880468057022c8eb8014803f01ec07c86d880372b54009c049025e004c0a487f92296006c17e8db706e6007c904854d231652640459151245a08f40f5817100be07a40f188050f1e06fc1db8c33005602c420982c516123152015c525148e1a74597401f8092004c00d82fd1b6e0dcc0f58149100a1e3c0df83b718a5006e0f5817103d2078c0978295123e128c00d93b9047a5014a7d401b825e07ac0f18295123e16442cb805f13664bfc02d4013809204bc33d801322ae09049dc81ad26b1004e0248071002625e400d82fd0056036c0708035011604fc9b7801d0496180200eca430385006e00988510cfe012402f806b0292200c3e387fb0ebe04bc33d81bf230a0cf41758015003608640518309010e501459e8de08037004c0248851230a04bca8d8071006a070c52181f5035e3692009c049157a01c4009822505c2070c04986f68027079c0248013025e006c01189ff0242104c111401b8092004c01381e103ce54ec0ef401380920074009801b003e501476a407180be01c203ccab116e101c6035894f140501ae024812f0cf6526426a81af26b1012602481eb002e2aac014804903d608b400b81bf00be2f0c20b865d16162e24047802f06864ae4207804d85d601c2024c0490052023ca898acc809300a421581bf027e017c03c8049111e2d2c5858b710a42198c34392eb10061f1c2c6841716d601b478080d1162200fc36d838b0285012602f80790092282c5d14049805201240268ab100be01e40358417011319fc01481771af205d456c406b8cba06fc03592ea80f300a45db8b65199e2a1c08894251eb61d9c4028417031901261d780171746289c5db92a5009101c61b981b480ab1434058401980aa0064628809d00e228445794055813a01e402a809680f301e46798d1700aa303c695809f152501e603c80911a4600646288089012a1ec46e280d503c20e7490e40959a561cdc0588d17160a054a048c01918a204bc68b809d00aa303c69580152aee0e743d88cd902822a4a044c079025e0064628893d2a762b5490a81e1053d01e602a8bc100f2005202ac0891a56005402a89f500be2dbc54980951a2e047c66c8af301ee02340588bc102b6024204ac05500be01c45b7405580be349c044801918a2555c5e080151a56029c04a873719b2132c68b8b6f05da34ac3348af304f2015435888110f9a1fc447f85a90149029e00c8c5106ca24f435e81eb08161524658408995e6349c02f8b6f19e60064628816917820bb455380890af22a4c66c888d142227d2044c01504f234ac3338d17011217f42fb845917f216a41c24089899e4b1c72a881102ca1f344cb82d08033027457980890032029c6938279152600541d78d2b1a2e1cdc1b3958109d22f040b294d2811334ac00a80891961029e6078015075e34ac0538a9306ce1592053cc0f075e029c69540ab8c6e19ba03ac16b002900661d78a93022233640558d17116a151c00a8075003102ae54981cf002a02ac607816b292634aa055ca930222336449e83691a4e0414658407193ea2a4c0388547002a02b46078af300eb01d462880ab196102b600a8107155e05ac3ae91cd116a33cc55391e480e327d400a8071181e2bcc6938cb102023144055c0891a5501c666c8a93020e11a43f681c1037e314403886bd0351025e60789f51a2e2a4c1a08014812b3d1c65840918a5a484a044cd27075e029c60783690a9224f413c805508fa02ac04482d3053a139c10c822501220e448f18a4f012a05e45e0839f101a05949bf809708c6395423d8cf301da0b1a055c37306fe2b5c5e0408984f224f41da8f0f0f0e18b43348667251a1d7c1848bc119e60224074821905fa2b5c3ea82a2814f0d1400a8a93030e31441bc88b519b205ac04e81111b71027602f8b6e811303a456b84e701222032006c1950019001e0038234810b001c5514081800e4e8203bc0070b8901d6003894480e7001c1a94069800e166a02dc0070d550166aa691cb026100aea6a880d28f500a6014802b009b005c5c4402b80562aac014805f00b202c400b8a2716162f0c0268b7d136a55448fb8bb70a3222d45d4404d802e2f0c32e88b1144e)))) (q (q (ReplayFast.packedGroup 6 0x25dc88182b91f3e1d0c8ce8033017a02e40fe80511bce43cc55d90e907aa00f40d2810b214603bc34d4033802600cc21394fb09ee04b40c981231fa901a66f380b7017602fc21183e72146182c0d2910280c74c24001401380064c240278063207e43f402f8033130e01a401380c91f2a004c8b740698006013c86d821280c7013c00181f3108e1ae486d89bf23a900ee019803f007500ce0318eff00663e52031c063207e43f40a78f9480c7000c0278063027e01a4a3a81f7035a0ce412894d680d3000c031831b027e55f459f92c31dd2094412c90691e9200040a390c080c7000c09f806921b621340318fd480d3013c09f81f280c709ac7ca405d80064c24013c027006a4e4c534405ba2d213ca00bd57d0005004602d80170022336c667804f186656145d1401199b6005c5d1804f0006017c98486930bb62d2c6198cd506fe3e1c2ff85c31022204c8f180510ebe1f248ef81030b820434008401780064e5c66d804f000630cc667805b28f2007c00b405b997a000c027805b18662e8c66d90db199e073c56c930919aa071466b837315ae56ea02dc04f000630cc65e8cdb06fe436c9848ccf19aa073c0e240598bd6000a02bd32d0975013e027800280a73f6c88684f9221101368848581221901264f589fb0aae33ba01fc03f275627ba01fc55d007d011e6778bb90aae2f1a022c06900ee4fe2021c5170a22333a020c60b01b253b2013c0030d42009c8c0403f8aa62762013c0030bd6009c27884d7006a00fa013c54b09d605cca418d0f004e5402015c02b195d00fe00185eb0bce1092013d57f09e2000c27786a123aa000c01a86712725005e00b80270c323f1a01dc57121fd00de05d91fc806b04ec001403382a243f2014c02921e500ae05e80b301722c92014d0ff0a76403a013c0170301009621880b0804310d4058401f895602c200ec4330161006e21d80b0803310fc05840178a2602c2009c51f016100261068008801b535c072400984760552003cb0f01610016490805a800700640038005002600240248003003e2bc2001c00500be2a9400980090092052440187c72a2602c42a58003000a0034575852b157e371400b831325f1003610c800d0c86004c004804902921fec3af830f116a152c0038005002e041c578897100f6045436c833323e609fc01082bf16821a8c74b8098802f0014501400d80263524004c0051599001e00280130036000c0a488050f1e001457a8abf006e2ae2002c05f000e0014004814902fa1fea004c003000e005c5ce4005801200742da8003000e0034009867f000a005c02f80250075007600a8003000e070c006800904f20da4009867f000a005c1128a4f10da0dcc2d78343194a01648eb8cf4801b002400381c3044a087c2298012801332bc003c01300920234003821f00121b6403e885529aa232403a90108013004ca8980b10a32245436c4007801a004c024814910021e7c04595130162152c00384f507d61102003c0130a960074a7280070092544c046805300120d4424082990a7a1b6200ec0130f7e0124a89808d1a85003600680130092544c04680b10a32060c0bf891501fe0cfa006c0130092544c046854b01261202003c013009200a41208699011a00340038d48801b0034009804900520904a71802708020fe49da808d0a9604fc36c8681257e096c07f922328ee060c1a3400d8026012401482410cf216eca71802708020fe49da86a3003a544c046854b00de0cec36c868114e24afc00080ff261e488c1e78157030609648088485208241ac00690c28053004c2a5951300920234140402780260124a89808d0a960e4c23d87bf1a85000e01380030d2e004c07a80270056004c02481c3044a087c01480f705c2000c1b283130ae244140c184e707460c948a1821b09dd00ae01382e10006004c0a4808d02d20e5440183c70f8e06fc6948d151b9e33c2013c003004e05a45784003802a000c019802b02921fec3af8013006a544c0588aeb26362bd201ac05f0296070a019c0030056026c578402b8006009e009801b80922b32001c0030026012402f81c3043200d400980030092017c00d802901ee15e451b81628037000c009883d00920b840e1821f044a225410d856903c2514c4bd400386da0b8402f81490ff61dcc0018a11005608640198027053a28f4133915b0e8a0dcc6a7801b0311009e07f8033005608640018a1102921fec3b980130386544c33b802700363012019c0031422004c046805f16ae04cc0c58b648057000c50881490ff61d7c009808d00be028c00d930516ae062c099401b802602345fb818b1821000e009808d00be006c34a807b0005006e009808d0116017c0c1801b043200ac464889319ee2502015c013011a017c740800280370db4170805f00c6000c31f864b053a29043bf401380ba0114015805700ba00fc00d8a11002600a441b82190066289ca4d8a86806700ac01f801b002600a402b88370432017c508805d254a4a5c0cb8ca5082e0282009c05f00ae284402e814902d21fec3af801302224a94087401380be015c508807905c22a1c0098040803700ac0238017007e017402f801b00522e24041802f0066105c1a140338cba015c02e93132572013403f401b807e00ac045804700ae0174020801b01622494523803300860dcc56b8a388083) (q (ReplayFast.packedGroup 5 0x3f4c2c18d18800f000c254800500c600c42138e1d0116167c008400380c601a400c8077011e1a64003801d000600c42138081017e02f400882fd0079000e0018063003201f4003801b00ce109c6f384a50c8e02e405e90a3034a442200ec07d00c6001c016401b805a006a001c007011e0064031805f000602e417a8022800f01f401a80071c02018c00c84a900ee1a8400380350806379c23f4007800a175c00c80770d4601f4254801b04b2095c03d952d00c9001600380270009006e00e803100363bea00ed0eb004a3c02002c007000a021a008c4a5094643b49f5857f1a3100160038085000e022c00e800500be00ac0af801104a200e47cb87af005d00e6003800500b200c424b80128057001402c806302ae01aa008c13f000e022c00e800500b2057c12b8251000200ac8758fd120ca436418f81fd098a0154008402b80f20014031802c804f023c043401d800a016402e4007800a01640318007004e485a003c007027e001402c80630026008c070815704ae0944000801d20d63f5c0fe842709ee01e4262804f21bd0076002806300b2004c00e802780f2109a00ec00500b200c4031802304a2000412b800702ae0184070804f004e2ec42118f9121b23f4483283d30071001e00380790039008e0118f01004a15d487540238062006c2ba8efa800f001402c8063084d0016038801d00fa018c03880930056001c006948f00460012003c0af000d00ae036809300c601bc01486410d42109c140802a812f16f40234091a1c6186c872406b80d601d40478091084a008e01185d0809f013c2b94095809e083a025c04f0185000e02580028013013c0044093a8ca000a048c04f0425023e9cb8002811b3c84001408b809e2c9a044c04f0621021e0278978810b013c4234083809e2aa203fc04f063101f6a6b800280f74cd40014079a1b6000a03bce17000501d6759800280e31a4c001406fa302000a035c6b9000501a633a800280a319cc0014045809e30ca01ec04f075100ee02783a48067013c62340298d22000a010c04f120100460088a20803b013c0f9400d801a000a00cd4790005004e00180132afa3c8400c803b002900660018013001b17ac790806d29c2560c05980bd0019004e0019309000643f40098e7d1bce007477f8021003243a48808575272602f42518673002a00a40bd84dd025203f4022401d809e00f4000801d20d200cc18d8051084e109405e8b27004604f459040519bce004c033806100d225dc88181a50be601ec34d8129022d007600190fd003a095ca32401da72643a412b801d220100f6001825128ca535c08c4033804e004c033806100d2) (ReplayFast.packedGroup 4 0xcc1bf8bb6801b001c046801e8017001c03c84a9000a018c006800b267e344a005c00700c60234001808b007601d435080510952379c211800b07ce0f940398cae801b001c04680510006018c006803b01161e2c6f3857508460f9c1f28073034a442401890f0801b001c0468063001a379c2ba842307ce32ec30581a5224e00c488a400d800e01e42548005094a128c82588771a31002e6f3857508f5001e0038017001600cc0028003000e0164254800d0036017c00b800b13d200445b28bb719d60bb431380aa802328ec595400b8006001c02c84a900360074008806f0d460014031800b2096022c3c58009000216f40269046801300ec004955a8023000c0038063002e0044025801b00b2024200ec01b000e016400b800309520034002806300420074025801101210086a36809520710076031800719de00740208052803b12a40068059002e0014031801d0c362caa00ec4a913d6186c005401b8006020c003801b06e60164014864500de1a8c001806306b644f422486cf04c60a24010401b802a001c02c84a900de1a84031947108f600a432080410be6005c0028571003600740058ca8803b15c430d9047221a16141c4401ba20e186c8844011806e37aa003c0632726000c254800500c6001c82084271c3a129404591050b3e))) (q (ReplayFast.packedGroup 3 0x1a8c00c8017011a018c86f808301120d6c89e89c70f5e000404b9108801b001c00b808d0ae1002e0038017011a15c4003808d002e002c007800d000a005401f90ed09c23e62007c4df0086003a006c007000611140094005800e00146e5400b800e0164014864300de1a8404680030026018c005805b1979002e00380590052191403786a30032005c04680030026002c667800d0022442c24c804b0ab201fc871401199b60114a318ba2801b155c66d400b800e0164014864315fe01ba003c0030026018c8b4800700ea1a84001801300f2018c24b8de700ad001e001801300c64bc2001c003000e01e4005800d1a32) (q (ReplayFast.packedGroup 1 0x164883800500de1a8c00c8017011a018c007878b28da00248848fd7000216f4677804702360122007c00b001a44140038059220e0014014864500de) (ReplayFast.packedGroup 0 0x18013092e002c0069105000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37904 : (runProg 6 (evenMask 217) (s37904,get4 s37904 0) p37904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h109 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s37904 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7334,(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R (R Z4927 u22 22) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1756,(R Z5564 u109 109),Z1756,Z1756⟩,⟨(R u56 Z2831 56),(R Z6334 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4259,(R Z7584 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R (R Z5032 u53 53) u78 78) u109 109),Z1070,Z1070⟩,⟨(R Z1975 u118 118),(R (R (R Z5681 u50 50) u109 109) u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3079,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z436 u74 74),Z4556,(R (R Z7761 u28 28) u92 92),(R Z436 u74 74)⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2230 99),(R Z5821 u109 109),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3413,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z651 u109 109),Z4790,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1562,Z5429,Z1562,Z1562⟩,⟨Z2461,Z6080,Z2461,Z2461⟩,⟨Z3611,(R Z7101 u74 74),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3996,(R Z7384 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z4956 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5597 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6392,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4319,(R Z7629 u108 108),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R (R Z5197 u22 22) u38 38),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5727 u38 38) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6600,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z517,(R Z4644 u109 109),Z7788,Z517⟩,⟨Z1361,Z5338,Z1361,Z1361⟩,⟨Z2254,(R (R (R Z5853 u50 50) u53 53) u114 114),Z2254,Z2254⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4820 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R Z2503 u108 108),(R Z6146 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3661,(R (R Z7141 u74 74) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4083 u78 78),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R Z4981 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1842 u35 35),(R (R (R Z5626 u50 50) u109 109) u114 114),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u121 Z2955 121),Z6448,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4387,(R (R Z7692 u28 28) u92 92),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1163 71),(R Z5245 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R Z5757 u53 53),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,(R Z6692 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z547,(R (R (R Z4692 u50 50) u114 114) u127 127),Z547,Z547⟩,⟨(R Z1392 u92 92),(R Z5364 u38 38),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5978,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R (R Z6982 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z759,(R Z4848 u127 127),Z759,Z759⟩,⟨Z1641,(R (R Z5497 u50 50) u114 114),Z1641,Z1641⟩,⟨(R Z2634 u35 35),Z6202,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3725,(R Z7211 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4191 u22 22),Z7486,(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1897 u53 53),(R (R (R Z5657 u38 38) u50 50) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4441,(R (R Z7738 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5280 u22 22),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,(R Z5788 u127 127),Z2151,Z2151⟩,⟨Z3355,(R (R Z6754 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4768 u22 22),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1498,(R Z5395 u109 109),Z1498,Z1498⟩,⟨Z2417,Z6024,Z2417,Z2417⟩,⟨Z3566,(R Z7033 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z790,(R Z4876 u109 109),Z790,Z790⟩,⟨(R u65 Z1695 65),(R (R Z5526 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6270,Z2674,Z2674⟩,⟨Z3760,Z7262,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7349 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4938 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R Z5571 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2864,Z6342,Z2864,Z2864⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4279,(R (R Z7592 u28 28) u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨Z1103,(R Z5037 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5692 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6564 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4568 u50 50) u114 114),(R (R (R Z7765 u28 28) u92 92) u108 108),Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5320,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R (R (R Z5826 u50 50) u109 109) u114 114),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3422,Z6850,Z3422,Z3422⟩⟩,⟨⟨Z663,Z4794,Z663,Z663⟩,⟨Z1568,(R (R Z5437 u50 50) u114 114),Z1568,Z1568⟩,⟨(R (R Z2477 u46 46) u64 64),Z6094,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3616,(R (R Z7114 u74 74) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4028 u50 50) u114 114),(R Z7394 u108 108),Z35⟩,⟨Z907,(R (R Z4962 u53 53) u78 78),Z907,Z907⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2939 57),Z6406,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4332,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5209 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5734 u38 38) u53 53),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6628,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z523,(R (R Z4652 u50 50) u114 114),Z7835,Z523⟩,⟨Z1367,Z5342,Z1367,Z1367⟩,⟨Z2258,(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),Z2258,Z2258⟩,⟨Z3456,(R (R Z6922 u28 28) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),Z4828,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1603 u127 127),(R (R Z5475 u50 50) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,(R Z6162 u74 74),Z2507,Z2507⟩,⟨Z3684,(R (R Z7167 u74 74) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4091 u78 78) u109 109),Z7455,(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4986 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1848 99),Z5633,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2959 121),Z6472,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4400 u50 50) u114 114),Z7699,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5256 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R (R Z5762 u50 50) u109 109) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z6702,Z3321,Z3321⟩⟩,⟨⟨Z553,(R (R Z4734 u22 22) u78 78),Z553,Z553⟩,⟨Z1464,Z5375,Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R (R Z6996 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z771,(R Z4860 u109 109),Z771,Z771⟩,⟨(R Z1654 u92 92),(R (R Z5505 u53 53) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2646,(R Z6220 u108 108),Z2646,Z2646⟩,⟨Z3732,(R Z7234 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z185,(R Z4208 u22 22),(R (R Z7526 u28 28) u92 92),Z185⟩,⟨(R Z1044 u22 22),(R Z5014 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1921 u109 109),(R Z5664 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z3031 57),Z6526,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4455 u53 53),(R (R Z7743 u28 28) u92 92),(R u71 Z369 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5288 u22 22) u53 53) u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5795 u109 109) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩,⟨⟨Z606,(R Z4772 u22 22),Z606,Z606⟩,⟨(R u126 Z1535 126),(R Z5402 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2425,Z6036,Z2425,Z2425⟩,⟨Z3572,(R (R Z7049 u74 74) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z802,(R (R Z4883 u50 50) u114 114),Z802,Z802⟩,⟨(R u65 Z1703 65),(R (R Z5538 u38 38) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2702 84),Z6286,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3787,Z7282,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R (R (R Z7358 u28 28) u92 92) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4944 u78 78) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1794 99),(R (R (R Z5576 u50 50) u114 114) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6360,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4291 u50 50) u114 114),(R (R Z7596 u28 28) u92 92),Z289⟩,⟨Z1108,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6580,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z459,Z4596,Z7770,Z459⟩,⟨Z1319,Z5327,Z1319,Z1319⟩,⟨Z2246,(R (R Z5837 u109 109) u127 127),Z2246,Z2246⟩,⟨Z3428,Z6871,Z3428,Z3428⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4799,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1578,Z5444,Z1578,Z1578⟩,⟨Z2484,(R Z6114 u74 74),Z2484,Z2484⟩,⟨Z3620,(R (R (R Z7129 u28 28) u74 74) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4061 u78 78),(R Z7419 u108 108),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z4968 u38 38) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4348 u50 50) u114 114),Z7654,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5221 u22 22) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R (R (R Z5741 u38 38) u50 50) u114 114),Z2058,Z2058⟩,⟨(R (R Z3232 u61 61) u64 64),Z6664,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R Z4672 u127 127),(R Z7844 u108 108),Z535⟩,⟨Z1384,Z5347,Z1384,Z1384⟩,⟨Z2262,(R (R Z5871 u53 53) u127 127),Z2262,Z2262⟩,⟨Z3471,(R (R Z6936 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),Z4836,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R (R Z5484 u53 53) u109 109),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6176,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7179,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4096 u78 78),(R Z7464 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z4991 u38 38) u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1857,(R (R Z5641 u50 50) u114 114),Z1857,Z1857⟩,⟨(R u121 Z2963 121),Z6486,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4421,(R Z7727 u108 108),(R u7 Z341 7)⟩,⟨Z1177,(R (R Z5266 u22 22) u38 38),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z5772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z6710,Z3326,Z3326⟩⟩,⟨⟨Z561,(R Z4739 u78 78),Z561,Z561⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5381 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2403,Z5998,Z2403,Z2403⟩,⟨Z3525,(R Z7005 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z775,(R Z4864 u53 53),Z775,Z775⟩,⟨(R Z1658 u92 92),Z5511,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u99 Z2655 99),Z6236,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3739,(R (R Z7249 u28 28) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4224 u22 22) u109 109),Z7540,Z194⟩,⟨Z1051,(R Z5019 u78 78),Z1051,Z1051⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨(R u121 Z3046 121),(R (R Z6534 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4472 u38 38),(R (R Z7747 u28 28) u92 92),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R (R Z5803 u50 50) u53 53) u114 114),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3380,(R (R Z6808 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z620,(R (R (R Z4778 u22 22) u50 50) u114 114),Z620,Z620⟩,⟨(R Z1547 u78 78),(R (R (R Z5407 u50 50) u114 114) u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6052,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3589,(R Z7062 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4889 u50 50) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1736 u50 50),(R (R Z5545 u50 50) u114 114),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2764,Z6304,Z2764,Z2764⟩,⟨Z3835,(R (R Z7297 u28 28) u92 92),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3898 u78 78),Z7364,(R u65 Z23 65)⟩,⟨Z864,(R Z4950 u78 78),Z864,Z864⟩,⟨(R u99 Z1802 99),Z5588,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6370,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z296,(R Z4309 u127 127),(R Z7619 u108 108),Z296⟩,⟨Z1116,(R (R Z5050 u78 78) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R Z5712 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),Z6592,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R Z4619 u127 127),(R Z7783 u108 108),Z493⟩,⟨(R (R Z1340 u74 74) u92 92),Z5333,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2250,(R (R (R Z5842 u50 50) u114 114) u127 127),Z2250,Z2250⟩,⟨Z3443,(R (R (R Z6891 u28 28) u74 74) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4813,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5453 u127 127),Z1582,Z1582⟩,⟨Z2495,(R Z6126 u74 74),Z2495,Z2495⟩,⟨Z3637,(R (R (R Z7134 u28 28) u74 74) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4067 u78 78),(R (R Z7444 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R (R (R Z4973 u50 50) u78 78) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1835,(R Z5616 u127 127),Z1835,Z1835⟩,⟨(R u121 Z2951 121),(R Z6434 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4368 u127 127),(R Z7682 u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z5753 u109 109),Z2074,Z2074⟩,⟨(R u126 Z3302 126),Z6680,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z4680 u50 50) u53 53) u114 114),(R Z7851 u108 108),(R Z543 u67 67)⟩,⟨(R Z1388 u92 92),Z5356,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2308,Z5968,Z2308,Z2308⟩,⟨Z3491,(R (R Z6961 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4840,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5489,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2556 u114 114),Z6192,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3715,(R (R Z7192 u28 28) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4108 u53 53) u78 78),Z7477,(R Z164 u20 20)⟩,⟨(R u84 Z1015 84),(R Z5000 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1871,(R Z5652 u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6496 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4432,(R (R Z7733 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5271 u22 22) u50 50) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2119 121),(R (R Z5777 u50 50) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R (R (R Z6738 u28 28) u74 74) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z4746 u78 78),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1490,Z5385,Z1490,Z1490⟩,⟨Z2409,(R Z6014 u108 108),Z2409,Z2409⟩,⟨Z3548,Z7024,Z3548,Z3548⟩⟩,⟨⟨Z780,Z4869,Z780,Z780⟩,⟨(R u1 Z1678 1),Z5516,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2661,Z6252,Z2661,Z2661⟩,⟨Z3754,(R (R Z7255 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4248 u22 22),(R (R Z7568 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z5024 u78 78),Z1058,Z1058⟩,⟨Z1968,(R (R Z5674 u50 50) u114 114),Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R (R Z6548 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4512 u127 127),(R (R Z7757 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R Z5308 u22 22) u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5812 u53 53),Z2196,Z2196⟩,⟨Z3386,(R (R Z6839 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z637,Z4785,Z637,Z637⟩,⟨Z1557,Z5422,Z1557,Z1557⟩,⟨(R Z2452 u127 127),(R (R Z6062 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3596,(R (R Z7078 u74 74) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z810 u78 78),Z4896,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1743,(R Z5558 u127 127),Z1743,Z1743⟩,⟨(R Z2770 u118 118),Z6316,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3858,Z7314,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z7337,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u114 114),(R (R Z5565 u109 109) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2833 56),(R Z6336 u108 108),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z247,Z4263,(R (R Z7588 u28 28) u92 92),Z247⟩,⟨Z1073,(R (R Z5034 u78 78) u109 109),Z1073,Z1073⟩,⟨(R Z1976 u118 118),(R (R Z5686 u109 109) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6558 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z446,(R Z4560 u109 109),(R (R Z7762 u28 28) u92 92),Z446⟩,⟨(R u121 Z1279 121),(R Z5316 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u99 Z2232 99),(R (R Z5822 u109 109) u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3415,(R (R Z6845 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z4791 u109 109),Z653,Z653⟩,⟨Z1563,(R Z5430 u127 127),Z1563,Z1563⟩,⟨Z2463,Z6084,Z2463,Z2463⟩,⟨Z3613,(R (R Z7103 u74 74) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3997,(R Z7388 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R Z4958 u78 78) u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5598 u38 38),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6394,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4320,Z7637,(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R Z5198 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5731 u38 38) u109 109) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3203 126),Z6610,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z518,(R (R Z4647 u109 109) u127 127),(R Z7791 u108 108),Z518⟩,⟨(R Z1363 u28 28),(R Z5339 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,(R (R Z5855 u50 50) u114 114),Z2255,Z2255⟩,⟨Z3451,(R Z6913 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z4822 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R (R Z5467 u50 50) u114 114),Z1600,Z1600⟩,⟨Z2504,(R Z6150 u74 74),Z2504,Z2504⟩,⟨Z3663,(R Z7144 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u78 78),(R (R Z7450 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z961,(R (R Z4983 u78 78) u109 109),Z961,Z961⟩,⟨(R Z1843 u35 35),(R Z5630 u109 109),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u121 Z2956 121),Z6452,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4391 u109 109),(R (R (R Z7693 u28 28) u92 92) u108 108),Z334⟩,⟨(R u71 Z1165 71),(R (R Z5246 u22 22) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z5759,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3318,(R Z6694 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4716 u53 53),Z548,Z548⟩,⟨Z1393,(R (R (R Z5367 u38 38) u50 50) u114 114),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z5980,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z6986,Z3503,Z3503⟩⟩,⟨⟨Z768,(R Z4852 u38 38),Z768,Z768⟩,⟨Z1646,(R (R (R Z5498 u50 50) u114 114) u127 127),Z1646,Z1646⟩,⟨Z2635,Z6212,Z2635,Z2635⟩,⟨Z3726,(R (R Z7217 u28 28) u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z182,(R Z4192 u22 22),(R (R Z7491 u28 28) u92 92),Z182⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5007 u38 38) u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1900,(R Z5658 u38 38),Z1900,Z1900⟩,⟨(R u57 Z3022 57),(R Z6518 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4443,(R (R Z7739 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5283 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5790 u50 50) u109 109) u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R Z4769 u22 22),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨Z1499,(R (R Z5396 u109 109) u127 127),Z1499,Z1499⟩,⟨Z2418,Z6026,Z2418,Z2418⟩,⟨Z3568,(R Z7037 u74 74),Z3568,Z3568⟩⟩,⟨⟨Z791,(R (R (R Z4877 u50 50) u109 109) u114 114),Z791,Z791⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5534 u38 38) u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u56 Z2683 56),Z6272,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3762,(R Z7268 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7353 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4939 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u114 114),(R (R Z5572 u50 50) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6348,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4283 u109 109),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1104,(R Z5040 u78 78),Z1104,Z1104⟩,⟨(R u7 Z1987 7),(R (R Z5693 u50 50) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u108 108),(R (R Z6566 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z456,Z4584,(R (R Z7766 u28 28) u92 92),Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5321 u50 50) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2243,(R (R (R (R Z5827 u50 50) u109 109) u114 114) u127 127),Z2243,Z2243⟩,⟨Z3424,(R Z6852 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4795 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1571,(R Z5439 u53 53),Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z6100,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3617,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4047 u127 127),(R Z7407 u108 108),(R u1 Z36 1)⟩,⟨(R Z915 u114 114),(R Z4964 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1818,(R (R Z5607 u38 38) u127 127),Z1818,Z1818⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4340 u109 109),(R (R Z7649 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R Z5736 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6656,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z525,(R Z4660 u53 53),Z7836,Z525⟩,⟨Z1378,(R Z5344 u109 109),Z1378,Z1378⟩,⟨Z2259,(R (R (R Z5862 u50 50) u114 114) u127 127),Z2259,Z2259⟩,⟨Z3458,Z6923,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R Z4830 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),(R Z5480 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2521 57),(R Z6164 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,(R (R Z7168 u74 74) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4092 u78 78) u109 109),Z7456,(R Z87 u74 74)⟩,⟨(R u84 Z1000 84),(R (R Z4987 u53 53) u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 Z1850 99),Z5636,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u121 Z2960 121),Z6476,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4405 u53 53),(R Z7719 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5258 u22 22) u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5766 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6704,Z3322,Z3322⟩⟩,⟨⟨Z555,(R Z4735 u78 78),Z555,Z555⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5376 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R (R Z5990 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z772,Z4861,Z772,Z772⟩,⟨(R Z1655 u92 92),(R Z5508 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u99 Z2647 99),Z6224,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3733,Z7242,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4212 u22 22) u38 38),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u84 Z186 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5015 u50 50) u78 78) u114 114),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1923 u109 109),Z5665,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3032 57),Z6528,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4461,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u71 Z370 71)⟩,⟨Z1235,(R (R (R Z5292 u22 22) u50 50) u114 114),Z1235,Z1235⟩,⟨Z2167,(R (R Z5796 u50 50) u114 114),Z2167,Z2167⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4774 u22 22),Z609,Z609⟩,⟨(R u126 Z1539 126),(R (R Z5403 u50 50) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2427,Z6040,Z2427,Z2427⟩,⟨Z3574,(R Z7051 u74 74),Z3574,Z3574⟩⟩,⟨⟨Z803,Z4884,Z803,Z803⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R u84 Z2712 84),Z6292,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3823,(R Z7283 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R Z7359 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4945 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1796 99),(R Z5577 u53 53),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2877 u127 127),(R (R Z6362 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z292,(R (R Z4292 u50 50) u114 114),Z7597,Z292⟩,⟨Z1110,(R (R (R Z5045 u50 50) u78 78) u114 114),Z1110,Z1110⟩,⟨(R Z1998 u35 35),(R Z5703 u53 53),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6584,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z460,(R (R Z4599 u50 50) u114 114),(R Z7772 u108 108),Z460⟩,⟨(R Z1336 u92 92),Z5328,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2247,(R (R Z5838 u50 50) u114 114),Z2247,Z2247⟩,⟨Z3430,Z6873,Z3430,Z3430⟩⟩,⟨⟨Z705,Z4800,Z705,Z705⟩,⟨Z1579,Z5447,Z1579,Z1579⟩,⟨Z2488,(R Z6118 u74 74),Z2488,Z2488⟩,⟨Z3632,(R (R (R Z7131 u28 28) u74 74) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4063 u78 78),Z7428,(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z4969 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1832,(R (R Z5611 u50 50) u114 114),Z1832,Z1832⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6418,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4356 u53 53),(R Z7656 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5222 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z2061,Z2061⟩,⟨(R (R Z3233 u61 61) u64 64),Z6672,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4675 u50 50) u114 114),(R Z7845 u108 108),Z538⟩,⟨Z1385,Z5350,Z1385,Z1385⟩,⟨Z2264,Z5954,Z2264,Z2264⟩,⟨Z3472,Z6940,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5486 u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7182,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4099 u50 50) u78 78) u114 114),Z7474,Z141⟩,⟨(R u84 Z1008 84),(R Z4992 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1860,(R (R (R Z5642 u50 50) u114 114) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2964 121),Z6488,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4427 u38 38),(R Z7728 u108 108),(R u7 Z342 7)⟩,⟨Z1182,(R (R (R Z5267 u22 22) u38 38) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z5773 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3333,Z6712,Z3333,Z3333⟩⟩,⟨⟨Z564,(R Z4741 u78 78),Z564,Z564⟩,⟨Z1484,(R Z5382 u109 109),Z1484,Z1484⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3545,Z7008,Z3545,Z3545⟩⟩,⟨⟨Z777,Z4866,Z777,Z777⟩,⟨Z1659,(R Z5513 u109 109),Z1659,Z1659⟩,⟨(R u99 Z2656 99),Z6240,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3741,(R (R Z7251 u28 28) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4228 u22 22),(R Z7553 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z5020 u78 78) u127 127),Z1053,Z1053⟩,⟨Z1957,(R Z5671 u127 127),Z1957,Z1957⟩,⟨(R u121 Z3047 121),(R (R Z6536 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4473,(R (R Z7754 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u74 74),(R (R Z5805 u50 50) u114 114),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z4779 u22 22),Z621,Z621⟩,⟨Z1553,(R Z5417 u127 127),Z1553,Z1553⟩,⟨(R Z2449 u109 109),Z6056,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3591,(R (R Z7064 u74 74) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4890 u50 50) u53 53) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1737 u38 38) u50 50),Z5549,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R Z2766 u118 118),Z6308,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3837,Z7298,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R Z7366 u108 108),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4951 u78 78) u127 127),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u99 Z1803 99),Z5589,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u56 Z2884 56),Z6380,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4311 u127 127),Z7620,(R Z297 u78 78)⟩,⟨Z1119,(R (R Z5052 u53 53) u78 78),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R (R (R Z5719 u38 38) u50 50) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),Z6594,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z503,(R Z4624 u109 109),Z7784,Z503⟩,⟨Z1341,(R (R Z5334 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2251,(R Z5846 u127 127),Z2251,Z2251⟩,⟨Z3445,(R Z6892 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),Z4816,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R (R Z5456 u38 38) u109 109),Z1584,Z1584⟩,⟨Z2500,(R (R (R Z6130 u28 28) u74 74) u92 92),Z2500,Z2500⟩,⟨Z3641,(R (R (R Z7135 u28 28) u74 74) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u78 78),(R (R Z7445 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z4977 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1836,(R (R Z5619 u50 50) u114 114),Z1836,Z1836⟩,⟨(R u121 Z2952 121),(R Z6436 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4371,(R Z7683 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z5231 u22 22) u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z5754,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3303 126),Z6682,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4687 u50 50) u114 114),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1389 u92 92),(R (R Z5357 u50 50) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z5972,Z2310,Z2310⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),Z4842,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6194 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3716,Z7196,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4116 u78 78),Z7478,(R Z165 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5001 u78 78) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1893 u38 38),(R Z5653 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4435,(R (R Z7735 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z5272 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2123 121),(R (R (R Z5778 u50 50) u114 114) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,(R Z6742 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4747 u53 53) u78 78),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1495,(R Z5389 u127 127),Z1495,Z1495⟩,⟨Z2412,(R Z6016 u108 108),Z2412,Z2412⟩,⟨Z3550,Z7026,Z3550,Z3550⟩⟩,⟨⟨Z782,(R (R Z4870 u50 50) u114 114),Z782,Z782⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5517 u53 53),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2666,(R (R Z6254 u28 28) u92 92),Z2666,Z2666⟩,⟨Z3756,(R (R Z7256 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4252 u22 22) u127 127),Z7572,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R Z5027 u78 78),Z1060,Z1060⟩,⟨(R Z1971 u118 118),(R Z5676 u53 53),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3060 121),(R (R Z6550 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4515 u38 38),(R (R Z7758 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5309 u22 22) u53 53) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u35 35),(R Z5816 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3388,(R (R Z6840 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4786,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1558,(R Z5423 u109 109),Z1558,Z1558⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6064 u28 28) u92 92),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3608,(R (R (R Z7085 u28 28) u74 74) u92 92),Z3608,Z3608⟩⟩,⟨⟨Z811,(R Z4897 u127 127),Z811,Z811⟩,⟨Z1749,(R Z5559 u109 109),Z1749,Z1749⟩,⟨Z2771,Z6328,Z2771,Z2771⟩,⟨Z3859,(R (R Z7322 u28 28) u92 92),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7339 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4935 u22 22) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),(R (R Z5566 u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2834 56),Z6338,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4271 u38 38),(R (R Z7589 u28 28) u92 92),(R Z268 u22 22)⟩,⟨Z1074,(R (R (R Z5035 u78 78) u109 109) u127 127),Z1074,Z1074⟩,⟨Z1977,(R (R Z5687 u50 50) u114 114),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6560 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z450,Z4564,(R (R (R Z7763 u28 28) u92 92) u108 108),Z450⟩,⟨(R u121 Z1280 121),Z5317,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2233 99),(R (R (R Z5823 u50 50) u109 109) u114 114),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3417,(R (R Z6846 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z654,Z4792,Z654,Z654⟩,⟨Z1565,Z5433,Z1565,Z1565⟩,⟨Z2472,(R Z6086 u108 108),Z2472,Z2472⟩,⟨Z3614,(R (R (R Z7108 u28 28) u74 74) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4012,(R Z7392 u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4959 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5600 u38 38) u109 109),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6400,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4324,(R Z7639 u108 108),(R u7 Z312 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5202 u22 22) u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3205 126),(R Z6614 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z519,(R (R Z4648 u109 109) u127 127),(R Z7792 u108 108),Z519⟩,⟨(R Z1364 u28 28),Z5340,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R (R (R Z5856 u50 50) u114 114) u127 127),Z2256,Z2256⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4824,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),Z5471,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2505 u108 108),(R Z6152 u74 74),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3665,(R (R Z7159 u74 74) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4087 u78 78),(R (R Z7451 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R Z969 u67 67),(R Z4984 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1845 99),(R (R Z5631 u109 109) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2957 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4392 u109 109),(R (R Z7694 u28 28) u92 92),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5248 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R Z5760 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,(R Z6698 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z550,(R (R Z4720 u53 53) u127 127),Z550,Z550⟩,⟨Z1447,Z5373,Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z5984,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,(R (R Z6992 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z769,(R (R (R Z4853 u38 38) u50 50) u114 114),Z769,Z769⟩,⟨Z1652,(R Z5499 u53 53),Z1652,Z1652⟩,⟨(R u99 Z2642 99),Z6216,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3727,Z7221,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4196 u22 22),(R (R Z7523 u28 28) u92 92),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5012 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1903,(R Z5661 u38 38),Z1903,Z1903⟩,⟨(R u57 Z3029 57),(R Z6520 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4447 u50 50) u114 114),(R (R Z7740 u28 28) u92 92),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z5285 u22 22) u109 109),Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5792 u53 53) u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,(R Z6760 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4770 u22 22),Z599,Z599⟩,⟨(R u126 Z1530 126),(R (R Z5397 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2423,Z6028,Z2423,Z2423⟩,⟨Z3569,(R Z7038 u74 74),Z3569,Z3569⟩⟩,⟨⟨Z794,(R (R Z4879 u53 53) u109 109),Z794,Z794⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2700,Z6276,Z2700,Z2700⟩,⟨Z3763,(R Z7279 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R (R Z7356 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4940 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1792 99),(R (R (R Z5573 u50 50) u53 53) u114 114),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6352,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z285,Z4288,(R (R Z7594 u28 28) u92 92),Z285⟩,⟨Z1105,(R (R Z5041 u78 78) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R (R Z5694 u50 50) u53 53) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u92 92),(R (R Z6568 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z457,(R Z4587 u127 127),(R (R Z7767 u28 28) u92 92),Z457⟩,⟨(R (R Z1312 u28 28) u58 58),Z5325,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2244,(R (R Z5828 u53 53) u109 109),Z2244,Z2244⟩,⟨Z3425,Z6855,Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4797,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1572,Z5441,Z1572,Z1572⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6108 u74 74),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3618,(R (R Z7124 u74 74) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4056 u22 22) u78 78),(R (R Z7413 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4965 u78 78) u127 127),Z917,Z917⟩,⟨Z1829,Z5608,Z1829,Z1829⟩,⟨(R u57 Z2941 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R (R Z7650 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5217 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,(R (R (R Z5738 u38 38) u50 50) u114 114),Z2048,Z2048⟩,⟨Z3230,(R Z6658 u108 108),Z3230,Z3230⟩⟩,⟨⟨Z526,Z4668,(R Z7838 u108 108),Z526⟩,⟨Z1379,Z5345,Z1379,Z1379⟩,⟨Z2260,(R Z5864 u53 53),Z2260,Z2260⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4832 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),(R Z5481 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2522 57),(R Z6168 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3692,(R (R Z7169 u74 74) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4093 u78 78),(R Z7457 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4989 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1851 99),(R (R Z5638 u50 50) u114 114),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2961 121),(R Z6480 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u53 53),Z7720,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R (R Z5767 u109 109) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z6706,Z3323,Z3323⟩⟩,⟨⟨Z557,(R Z4737 u78 78),Z557,Z557⟩,⟨(R (R Z1470 u30 30) u61 61),Z5377,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R (R Z5992 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3522,(R (R Z6999 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z773,(R (R Z4862 u50 50) u114 114),Z773,Z773⟩,⟨Z1656,Z5509,Z1656,Z1656⟩,⟨(R u99 Z2649 99),Z6226,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3735,(R Z7244 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4216 u22 22),(R (R Z7529 u28 28) u92 92),(R u84 Z187 84)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5016 u78 78),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1951,(R (R Z5666 u50 50) u114 114),Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z6530,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,(R Z4467 u127 127),(R (R Z7745 u28 28) u92 92),Z386⟩,⟨(R u57 Z1239 57),(R Z5296 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z5800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3376,(R (R Z6783 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z615,(R Z4775 u22 22),Z615,Z615⟩,⟨(R u126 Z1541 126),(R (R (R Z5404 u50 50) u53 53) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,Z6044,Z2432,Z2432⟩,⟨Z3575,(R (R (R Z7058 u28 28) u74 74) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z804,Z4887,Z804,Z804⟩,⟨(R Z1734 u38 38),(R Z5543 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6296,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3830,(R Z7288 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R Z7360 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1797 99),(R (R Z5583 u53 53) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z6364 u28 28) u92 92),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4305,Z7599,(R Z294 u78 78)⟩,⟨Z1113,(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z5707 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6586 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z461,(R (R Z4600 u50 50) u114 114),Z7775,Z461⟩,⟨(R (R Z1337 u74 74) u92 92),Z5330,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2248,(R (R (R Z5839 u50 50) u53 53) u114 114),Z2248,Z2248⟩,⟨Z3437,(R Z6879 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4807 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R (R Z5448 u50 50) u114 114),Z1580,Z1580⟩,⟨Z2489,(R Z6120 u74 74),Z2489,Z2489⟩,⟨Z3633,(R (R (R Z7132 u28 28) u74 74) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4064 u78 78),(R Z7430 u108 108),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z4971 u78 78) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,(R Z5613 u53 53),Z1833,Z1833⟩,⟨(R u121 Z2949 121),Z6428,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R Z7674 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5224 u22 22) u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R (R Z5743 u38 38) u53 53),Z2067,Z2067⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6676 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4676 u50 50) u114 114),Z7846,(R Z540 u67 67)⟩,⟨Z1386,(R Z5351 u127 127),Z1386,Z1386⟩,⟨Z2267,Z5956,Z2267,Z2267⟩,⟨Z3488,(R Z6942 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R Z4838 u38 38),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5487 u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6184,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3710,(R Z7184 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4100 u50 50) u78 78) u114 114),(R Z7475 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),(R Z4995 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1863,(R Z5643 u53 53),Z1863,Z1863⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6492,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4428 u38 38),(R Z7729 u108 108),(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),(R Z5268 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2112 121),(R (R Z5774 u50 50) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,Z6725,Z3337,Z3337⟩⟩,⟨⟨(R Z571 u28 28),(R Z4744 u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨Z2405,Z6008,Z2405,Z2405⟩,⟨Z3546,Z7010,Z3546,Z3546⟩⟩,⟨⟨Z778,(R Z4867 u127 127),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5514,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2658 99),Z6244,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3752,(R (R Z7252 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4231 u22 22) u50 50) u114 114),(R Z7557 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5022 u78 78),Z1054,Z1054⟩,⟨Z1963,(R Z5672 u109 109),Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R (R Z6538 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4485,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z5806 u50 50) u114 114) u127 127),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3384,Z6823,Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z4782 u22 22),Z623,Z623⟩,⟨Z1554,Z5418,Z1554,Z1554⟩,⟨(R (R Z2450 u109 109) u127 127),Z6058,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3593,(R (R (R Z7072 u28 28) u74 74) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4892 u50 50) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5550 u127 127),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2767 u118 118),(R (R Z6310 u28 28) u92 92),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3841,Z7301,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3976 u78 78),Z7367,(R u65 Z29 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4952 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1805 99),(R Z5590 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u56 Z2885 56),Z6384,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4312 u127 127),(R Z7623 u108 108),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5053 u53 53) u78 78) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5720 u38 38),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3199 126),Z6596,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z514,(R (R (R Z4627 u50 50) u109 109) u114 114),Z7786,Z514⟩,⟨Z1355,Z5335,Z1355,Z1355⟩,⟨Z2252,(R (R Z5849 u53 53) u127 127),Z2252,Z2252⟩,⟨Z3446,(R Z6895 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4817,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1585,Z1585⟩,⟨(R Z2501 u108 108),(R (R (R Z6132 u28 28) u74 74) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3654,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4072 u78 78),(R (R Z7447 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z4978 u78 78) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1837,Z5623,Z1837,Z1837⟩,⟨(R u121 Z2953 121),Z6440,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4379 u38 38),(R Z7684 u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5234 u22 22) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R (R Z5755 u50 50) u114 114),Z2078,Z2078⟩,⟨(R u126 Z3306 126),Z6688,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4688 u50 50) u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1390 u92 92),Z5361,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5974,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨Z754,(R (R Z4843 u50 50) u114 114),Z754,Z754⟩,⟨Z1634,(R (R Z5494 u50 50) u114 114),Z1634,Z1634⟩,⟨Z2620,(R (R Z6196 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3719,(R Z7198 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4119 u78 78) u127 127),Z7481,(R Z166 u20 20)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5003 u38 38) u78 78),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5655 u38 38) u109 109),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3019 57),Z6502,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4439 u109 109),(R (R Z7736 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1210,(R Z5275 u22 22),Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R Z5782 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R (R Z6744 u74 74) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R Z4749 u78 78),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨Z1496,(R Z5390 u109 109),Z1496,Z1496⟩,⟨Z2413,Z6020,Z2413,Z2413⟩,⟨Z3563,(R Z7027 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z783,Z4874,Z783,Z783⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),(R (R Z6256 u28 28) u92 92),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3757,Z7259,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4255,(R (R Z7578 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,(R (R Z5029 u78 78) u109 109),Z1064,Z1064⟩,⟨(R Z1973 u118 118),Z5678,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3069 u127 127),(R (R Z6552 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4524 u38 38) u109 109),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5313,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R (R (R Z5817 u50 50) u109 109) u114 114),Z2212,Z2212⟩,⟨Z3390,(R (R Z6842 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4787,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1559,(R (R Z5425 u50 50) u114 114),Z1559,Z1559⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3609,(R (R Z7091 u74 74) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R Z4903 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R (R (R Z5560 u50 50) u109 109) u114 114),Z1751,Z1751⟩,⟨Z2825,Z6330,Z2825,Z2825⟩,⟨Z3860,Z7326,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7347,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4937 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),Z5570,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2863,Z6340,Z2863,Z2863⟩⟩,⟨⟨(R Z269 u38 38),Z4275,(R (R Z7591 u28 28) u92 92),(R Z269 u38 38)⟩,⟨Z1075,(R (R (R Z5036 u50 50) u78 78) u114 114),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5691,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6562 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4567 u50 50) u114 114),(R (R (R Z7764 u28 28) u92 92) u108 108),Z452⟩,⟨Z1288,(R Z5319 u109 109),Z1288,Z1288⟩,⟨(R u99 Z2235 99),(R (R (R (R Z5824 u50 50) u53 53) u109 109) u114 114),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3420,(R (R Z6847 u28 28) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z657,(R (R Z4793 u50 50) u114 114),Z657,Z657⟩,⟨Z1566,(R Z5435 u109 109),Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z6092,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3615,(R Z7112 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4027 u50 50) u114 114),(R Z7393 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z904 84),(R (R (R Z4960 u50 50) u78 78) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5601 u38 38),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u56 Z2897 56),Z6404,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4328 u38 38),(R (R Z7646 u28 28) u92 92),(R u7 Z315 7)⟩,⟨Z1129,(R Z5208 u22 22),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5733 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z6622,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z522,(R (R Z4651 u50 50) u114 114),(R Z7793 u108 108),Z522⟩,⟨(R Z1365 u28 28),(R Z5341 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,(R (R (R Z5858 u50 50) u53 53) u114 114),Z2257,Z2257⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z4825 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),(R Z5472 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2506 u108 108),(R (R Z6154 u74 74) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3670,(R (R Z7163 u74 74) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4089 u78 78) u109 109),(R (R Z7452 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1847 99),(R (R Z5632 u50 50) u114 114),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z2958 121),Z6460,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4399 u50 50) u114 114),(R (R Z7695 u28 28) u92 92),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5761 u109 109),Z2083,Z2083⟩,⟨Z3320,(R Z6700 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z551,(R Z4732 u127 127),Z551,Z551⟩,⟨Z1461,(R Z5374 u109 109),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5986,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R (R Z6995 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z770,Z4859,Z770,Z770⟩,⟨(R Z1653 u92 92),(R Z5502 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u99 Z2645 99),(R Z6218 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3729,Z7232,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4200 u22 22),(R (R Z7525 u28 28) u92 92),(R u84 Z184 84)⟩,⟨Z1023,(R (R Z5013 u78 78) u109 109),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z5663,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3030 57),Z6524,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4448 u50 50) u114 114),(R (R Z7742 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R (R (R (R Z5286 u22 22) u50 50) u109 109) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5794 u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6762,Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z4771 u22 22),Z602,Z602⟩,⟨(R u126 Z1533 126),Z5401,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2424,(R Z6032 u74 74),Z2424,Z2424⟩,⟨Z3570,(R (R (R Z7043 u28 28) u74 74) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z801,(R (R Z4882 u109 109) u127 127),Z801,Z801⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5537 u38 38),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u84 Z2701 84),Z6284,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3764,Z7280,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R (R Z7357 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4942 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1793 99),(R (R Z5575 u50 50) u114 114),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6356,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z286,(R (R Z4289 u50 50) u114 114),(R (R Z7595 u28 28) u92 92),Z286⟩,⟨Z1107,(R (R (R Z5042 u50 50) u78 78) u114 114),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R Z5696 u50 50) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6572,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z458,(R Z4588 u127 127),(R (R Z7768 u28 28) u92 92),Z458⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R (R Z5834 u53 53) u109 109) u127 127),Z2245,Z2245⟩,⟨Z3427,Z6869,Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4798 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,(R Z5442 u127 127),Z1574,Z1574⟩,⟨Z2482,(R Z6112 u74 74),Z2482,Z2482⟩,⟨Z3619,(R (R (R Z7128 u28 28) u74 74) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u78 78),Z7417,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z4966 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,(R Z5609 u109 109),Z1830,Z1830⟩,⟨(R u57 Z2946 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4347 u50 50) u114 114),Z7652,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5218 u22 22) u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u38 38),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3231,(R Z6660 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z529,(R Z4671 u127 127),(R Z7839 u108 108),Z529⟩,⟨Z1381,(R (R Z5346 u50 50) u114 114),Z1381,Z1381⟩,⟨Z2261,(R Z5868 u127 127),Z2261,Z2261⟩,⟨Z3470,(R Z6928 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z4833,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R (R (R Z5482 u50 50) u109 109) u114 114),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6172,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3696,(R (R Z7178 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4095 u78 78),Z7458,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4990 u78 78) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1854 99),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4419 u127 127),(R Z7723 u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5263 u22 22) u38 38),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R Z5768 u50 50) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6708,Z3325,Z3325⟩⟩,⟨⟨Z559,(R Z4738 u78 78),Z559,Z559⟩,⟨(R (R Z1471 u30 30) u61 61),Z5380,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z5996,Z2402,Z2402⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨Z774,Z4863,Z774,Z774⟩,⟨(R Z1657 u92 92),(R Z5510 u38 38),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u99 Z2651 99),Z6232,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3737,(R (R Z7248 u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4220 u22 22),(R Z7535 u108 108),(R Z189 u67 67)⟩,⟨(R Z1049 u53 53),(R (R Z5017 u53 53) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,(R Z5668 u53 53),Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6532,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4468 u127 127),(R (R Z7746 u28 28) u92 92),Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5802 u50 50) u114 114),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3378,Z6787,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4777 u22 22),Z618,Z618⟩,⟨(R u126 Z1544 126),(R (R Z5406 u50 50) u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨Z3579,(R Z7059 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R Z805 u78 78),(R Z4888 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5544,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2761,Z6300,Z2761,Z2761⟩,⟨Z3833,(R Z7289 u108 108),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7362,(R u65 Z22 65)⟩,⟨Z859,(R Z4947 u78 78),Z859,Z859⟩,⟨(R u99 Z1799 99),(R Z5586 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6368,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4308,Z7618,(R Z295 u78 78)⟩,⟨Z1114,(R Z5049 u78 78),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z462,Z4616,Z7782,Z462⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5332 u109 109),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2249,(R (R Z5841 u50 50) u114 114),Z2249,Z2249⟩,⟨Z3441,(R Z6884 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z5452,Z1581,Z1581⟩,⟨Z2490,(R Z6124 u74 74),Z2490,Z2490⟩,⟨Z3635,(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4065 u78 78),Z7438,(R u1 Z42 1)⟩,⟨Z943,(R Z4972 u78 78),Z943,Z943⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R u121 Z2950 121),Z6432,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4367 u127 127),(R Z7678 u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5227 u22 22) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R (R Z5746 u38 38) u127 127),Z2071,Z2071⟩,⟨(R (R Z3235 u61 61) u64 64),Z6678,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R Z4679 u50 50) u53 53) u114 114),(R Z7849 u108 108),(R Z541 u67 67)⟩,⟨Z1387,Z5353,Z1387,Z1387⟩,⟨Z2268,Z5964,Z2268,Z2268⟩,⟨Z3489,(R Z6955 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5488 u50 50) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6188,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7185,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4107 u53 53) u78 78),Z7476,Z163⟩,⟨(R u84 Z1012 84),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1870 u108 108),(R (R Z5649 u53 53) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6494 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4431,Z7730,(R u7 Z344 7)⟩,⟨(R u56 Z1202 56),(R Z5270 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2117 121),(R (R (R Z5775 u50 50) u53 53) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z6732 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z577,(R (R (R Z4745 u50 50) u78 78) u114 114),Z577,Z577⟩,⟨Z1487,(R (R Z5384 u50 50) u114 114),Z1487,Z1487⟩,⟨Z2407,Z6012,Z2407,Z2407⟩,⟨Z3547,Z7022,Z3547,Z3547⟩⟩,⟨⟨Z779,(R Z4868 u109 109),Z779,Z779⟩,⟨(R u1 Z1677 1),(R (R Z5515 u50 50) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2659 99),Z6248,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3753,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4240 u22 22) u53 53),(R Z7561 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R (R Z5023 u50 50) u78 78) u114 114),Z1056,Z1056⟩,⟨Z1965,Z5673,Z1965,Z1965⟩,⟨(R u121 Z3058 121),(R (R Z6546 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4492 u50 50) u114 114),(R (R Z7756 u28 28) u92 92),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5303 u22 22) u53 53),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5810 u127 127),Z2189,Z2189⟩,⟨Z3385,Z6833,Z3385,Z3385⟩⟩,⟨⟨Z625,(R (R Z4783 u22 22) u127 127),Z625,Z625⟩,⟨Z1555,Z5421,Z1555,Z1555⟩,⟨(R (R Z2451 u109 109) u127 127),Z6060,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3595,(R Z7076 u74 74),Z3595,Z3595⟩⟩,⟨⟨Z809,(R (R (R Z4893 u50 50) u114 114) u127 127),Z809,Z809⟩,⟨Z1740,(R (R Z5553 u50 50) u114 114),Z1740,Z1740⟩,⟨(R Z2769 u118 118),(R (R Z6312 u28 28) u92 92),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3854,(R Z7303 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3984 u22 22),Z7369,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z4953 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1808 99),(R (R Z5592 u50 50) u114 114),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u56 Z2888 56),(R Z6386 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z303 7),Z4315,(R Z7628 u108 108),(R u7 Z303 7)⟩,⟨(R Z1125 u118 118),(R (R Z5056 u78 78) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5726 u38 38) u50 50) u109 109) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z6598,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z515,(R (R Z4636 u53 53) u109 109),(R Z7787 u108 108),Z515⟩,⟨Z1358,(R Z5336 u53 53),Z1358,Z1358⟩,⟨Z2253,(R Z5852 u127 127),Z2253,Z2253⟩,⟨Z3447,(R (R Z6897 u74 74) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z4818 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R Z5465 u109 109),Z1590,Z1590⟩,⟨(R Z2502 u108 108),(R Z6136 u74 74),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3656,(R Z7139 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4079 u38 38) u78 78),(R (R Z7448 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z4979 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1838,(R Z5625 u109 109),Z1838,Z1838⟩,⟨(R u121 Z2954 121),Z6444,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4383,(R (R Z7691 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z5756,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6690 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R (R (R Z4691 u50 50) u114 114) u127 127),Z546,Z546⟩,⟨(R Z1391 u92 92),(R Z5362 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5976,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z6978 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z758,Z4847,Z758,Z758⟩,⟨Z1640,(R (R (R Z5495 u50 50) u53 53) u114 114),Z1640,Z1640⟩,⟨Z2626,Z6200,Z2626,Z2626⟩,⟨Z3722,Z7209,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4120 u78 78) u127 127),(R Z7484 u108 108),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R (R Z5005 u38 38) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5656 u38 38),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z3020 57),Z6512,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4440 u109 109),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R Z5784 u53 53),Z2136,Z2136⟩,⟨Z3353,(R Z6746 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R Z4750 u78 78) u127 127),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1497,(R (R (R Z5391 u50 50) u109 109) u114 114),Z1497,Z1497⟩,⟨Z2415,Z6022,Z2415,Z2415⟩,⟨Z3564,(R Z7031 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z784,(R Z4875 u127 127),Z784,Z784⟩,⟨(R u65 Z1694 65),(R Z5520 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),Z6260,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3759,(R Z7261 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4256,Z7582,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R (R (R Z5030 u50 50) u78 78) u109 109) u114 114),Z1067,Z1067⟩,⟨(R Z1974 u118 118),(R Z5679 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R (R (R Z6554 u28 28) u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4552 u38 38) u127 127),(R (R Z7760 u28 28) u92 92),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5314,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2226 99),(R (R Z5819 u53 53) u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3412,(R (R Z6843 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4789,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1560,(R Z5427 u53 53),Z1560,Z1560⟩,⟨Z2459,Z6070,Z2459,Z2459⟩,⟨Z3610,(R (R (R Z7097 u28 28) u74 74) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4921 u22 22) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R (R Z5562 u53 53) u109 109),Z1753,Z1753⟩,⟨(R u56 Z2830 56),Z6332,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3861,(R Z7328 u108 108),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37904 ok37904)
